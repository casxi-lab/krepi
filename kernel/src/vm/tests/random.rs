//! A property test of the operations, of `acknowledge` and of `revoke_step`: calls of four
//! processes, which fixed seeds draw, against a model of the regions, the pages, the
//! frames with their bytes and the usages that is written from the contract.
//!
//! Feature: krepi.kernel.private-memory
//!
//! The model has no cursor and no link. A call puts all of its plans in a list, as the
//! contract fixes them in the checks, and each acknowledgement takes one of them off. The
//! other processes go on with their calls while a plan waits.

use super::rig::*;
use super::*;
use Call::*;
use Error::*;
use Kind::{UserReadOnly as RO, UserReadWrite as RW};
use Outcome::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::iter::{from_fn, once};
use std::{fmt::Debug, format, ops::Range, string::String};

/// The runs, each with a seed of its own, and the turns of a run.
const SEEDS: u64 = 16;
const TURNS: usize = 1_100;

/// The VM window.
const WINDOW: Range<u64> = 0x40_4000_0000..0x40_8000_0000;

/// The place in a run, which it prints when a check fails there.
struct Place(String);

impl Drop for Place {
    fn drop(&mut self) {
        if std::thread::panicking() {
            std::println!("{}", self.0);
        }
    }
}

/// A generator of fixed seeds: SplitMix64.
struct Draw(u64);

impl Draw {
    /// The next value, below `bound`.
    fn below(&mut self, bound: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let value = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (value ^ (value >> 31)) % bound
    }

    /// Whether a case that comes once in `cases` comes now.
    fn one_in(&mut self, cases: u64) -> bool {
        self.below(cases) == 0
    }

    /// One of the items.
    fn of<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }
}

/// A process of the model.
#[derive(Default)]
struct Process {
    /// Its state in the terms of the contract.
    state: Seen,
    /// The numbers of the rows of the regions, in address order.
    rows: Vec<usize>,
    /// The 2 MiB slots with a table, which a map takes and a commit has counted.
    tabled: BTreeSet<usize>,
    /// The operation in progress, its plans from the one in flight on, and whether that
    /// one has been executed.
    operation: Option<Call>,
    plans: VecDeque<Outcome>,
    executed: bool,
    /// Whether the process has ended, up to the completion of its revocation.
    ended: bool,
}

/// The result of a call.
type Given = Result<Outcome, Error>;

/// The model.
struct Model {
    processes: Vec<Process>,
    /// The free frames from the next one that is taken.
    free: VecDeque<u32>,
    /// The byte that fills each frame.
    bytes: Vec<u8>,
    rows: usize,
    /// The limit of the committed pages of each process, and the cap.
    limits: [u64; 2],
}

/// The error of a check that is broken.
fn refuse(broken: bool, error: Error) -> Result<(), Error> {
    if broken { Err(error) } else { Ok(()) }
}

/// The checks of the form of the arguments, and the addresses that they name.
fn form(call: Call) -> Result<Range<u64>, Error> {
    let (address, pages, most) = match call {
        Reserve(0, pages) => (WINDOW.start, pages, u64::MAX),
        Reserve(address, pages) => (address, pages, u64::MAX),
        Commit(address, pages) | Decommit(address, pages) => (address, pages, 512),
        Mprotect(address, pages, _) => (address, pages, 512),
        Release(address) => (address, 1, 1),
        Acknowledge | Revoke => return Ok(0..0),
    };
    refuse(address % PAGE != 0, Alignment)?;
    refuse(pages == 0 || pages > most, Length)?;
    let end = address as u128 + pages as u128 * PAGE as u128;
    refuse(address < WINDOW.start || end > WINDOW.end as u128, Window)?;
    let unknown = matches!(call, Mprotect(.., 0 | 2 | 4 | 6 | 8..));
    refuse(unknown, Protection)?;
    Ok(address..end as u64)
}

/// The number of the 2 MiB slot of the address.
fn slot_of(address: u64) -> usize {
    ((address - WINDOW.start) / 0x20_0000) as usize
}

impl Process {
    /// The place of the region that holds the address.
    fn region(&self, address: u64) -> Option<usize> {
        let mut regions = self.state.regions.iter();
        regions.position(|region| (region.0..region.0 + region.1 * PAGE).contains(&address))
    }

    /// The start of a new region: the address or, for 0, the lowest one of the window from
    /// which `bytes` bytes meet no region.
    fn start(&self, address: u64, bytes: u64) -> Result<u64, Error> {
        let regions = &self.state.regions;
        let apart = |start: &u64| {
            let range = *start..start + bytes;
            let meets = regions.iter().any(|region| range.contains(&region.0));
            !meets && self.region(*start).is_none() && range.end <= WINDOW.end
        };
        if address != 0 {
            return Some(address).filter(apart).ok_or(Overlap);
        }
        let ends = regions.iter().map(|region| region.0 + region.1 * PAGE);
        let starts = once(WINDOW.start).chain(ends);
        starts.filter(apart).min().ok_or(WindowFull)
    }

    /// The plan that is next, or the end of the step. That of a release is the end of the
    /// region when each of its pages has been examined or none of them holds a frame.
    fn step(&mut self) -> Outcome {
        self.executed = false;
        self.state.busy = !self.plans.is_empty();
        if let Some(plan) = self.plans.front() {
            if let Map(address, ..) = plan {
                // The first table of the window needs one above it.
                let new = self.tabled.insert(slot_of(*address));
                self.state.tables += new as usize + (new && self.tabled.len() == 1) as usize;
            }
            return *plan;
        }
        match self.operation {
            Some(Release(address)) => {
                let region = self.region(address).expect("a region");
                let (_, pages, count, progress) = self.state.regions[region];
                if count > 0 && progress < Some(pages) {
                    return Again;
                }
                self.state.regions.remove(region);
                self.rows.remove(region);
                Done
            }
            Some(Revoke) => Again,
            _ => Done,
        }
    }
}

impl Model {
    /// The result of the call for the process of the slot, by a reference with the error
    /// `stale` if any, at a fault-injection point when `armed`.
    fn call(&mut self, slot: usize, call: Call, stale: Option<Error>, armed: bool) -> Given {
        let process = &mut self.processes[slot];
        let range = form(call)?;
        stale.map_or(Ok(()), Err)?;
        let region = process.region(range.start);
        let found = region.map(|region| process.state.regions[region]);
        let starts = found.is_some_and(|found| found.0 == range.start);
        match call {
            Release(_) => refuse(!starts, NoRegion)?,
            Commit(..) | Decommit(..) | Mprotect(..) => {
                let (start, pages, _, progress) = found.ok_or(NoRegion)?;
                refuse(range.end > start + pages * PAGE, RegionBounds)?;
                refuse(matches!(call, Mprotect(.., 4..)), ExecuteDenied)?;
                refuse(progress.is_some(), Pending)?;
            }
            _ => {}
        }
        refuse(process.state.busy != (call == Acknowledge), InvalidState)?;
        let fault = refuse(armed, InjectedFault);
        let pages = (range.end - range.start) / PAGE;
        let mapped = process.state.pages.iter().copied();
        let inside: Vec<_> = mapped.filter(|page| range.contains(&page.0)).collect();
        let whole = inside.len() as u64 == pages;
        let back = |page: (u64, u32, Kind)| [Unmap(page.0), Zero(page.1)];
        let plans = match call {
            Reserve(address, _) => {
                let start = process.start(address, pages * PAGE)?;
                let row = (0..self.rows).find(|row| !process.rows.contains(row));
                let row = row.ok_or(RegionTableFull)?;
                fault?;
                let regions = &mut process.state.regions;
                let place = regions.iter().filter(|region| region.0 < start).count();
                regions.insert(place, (start, pages, 0, None));
                process.rows.insert(place, row);
                return Ok(Start(start));
            }
            Commit(..) => {
                refuse(!inside.is_empty(), AlreadyCommitted)?;
                let usage = process.state.usage[0] + pages;
                refuse(usage > self.limits[0], QuotaExceeded)?;
                refuse(usage > self.limits[1], CommitLimit)?;
                let mut slots = BTreeSet::from_iter(process.state.slots.iter().copied());
                slots.extend(range.clone().step_by(4096).map(slot_of));
                // The root table, one for each new slot and, with the first, one above them.
                let old = process.state.slots.len();
                let used = 1 + process.state.tables + slots.len() - old + (old == 0) as usize;
                refuse(used > 32, OutOfTables)?;
                refuse(pages > self.free.len() as u64, OutOfPages)?;
                fault?;
                process.state.slots = slots.into_iter().collect();
                process.state.usage[0] = usage;
                process.state.regions[region.expect("a region")].2 += pages;
                let frames: Vec<u32> = self.free.drain(..pages as usize).collect();
                let chain = &mut process.state.chain;
                chain.splice(0..0, frames.iter().rev().copied());
                let pages = range.step_by(4096).zip(frames);
                pages.map(|(page, frame)| Map(page, frame, RW)).collect()
            }
            Decommit(..) => {
                refuse(!whole, NotCommitted)?;
                fault?;
                inside.into_iter().flat_map(back).collect()
            }
            Mprotect(_, _, protection) => {
                refuse(!whole, NotCommitted)?;
                let kind = if protection == 3 { RW } else { RO };
                let changed = inside.into_iter().filter(|page| page.2 != kind);
                let plans = changed.flat_map(|page| [Unmap(page.0), Map(page.0, page.1, kind)]);
                let plans: VecDeque<Outcome> = plans.collect();
                // Without a page to change there is no write phase.
                fault.or_else(|error| refuse(!plans.is_empty(), error))?;
                plans
            }
            Release(address) => {
                fault?;
                let (_, pages, _, progress) = &mut process.state.regions[region.expect("a region")];
                let examined = progress.unwrap_or(0);
                let end = (*pages).min(examined + 64);
                *progress = Some(end);
                let step = address + examined * PAGE..address + end * PAGE;
                let mapped = process.state.pages.iter().copied();
                let inside = mapped.filter(|page| step.contains(&page.0));
                inside.flat_map(back).collect()
            }
            Acknowledge => {
                if let Some(Zero(frame)) = process.plans.pop_front() {
                    self.free.push_front(frame);
                    let state = &mut process.state;
                    state.usage[state.loaded.contains(&frame) as usize] -= 1;
                    state.chain.retain(|held| *held != frame);
                    state.loaded.retain(|held| *held != frame);
                    // A revocation leaves the regions as they are.
                    if let Some(Decommit(address, _) | Release(address)) = process.operation {
                        let region = process.region(address).expect("a region");
                        process.state.regions[region].2 -= 1;
                    }
                }
                return Ok(process.step());
            }
            Revoke if process.state.chain.is_empty() => {
                *process = Process::default();
                return Ok(Done);
            }
            Revoke => {
                let step = process.state.chain.iter().take(64);
                step.map(|frame| Zero(*frame)).collect()
            }
        };
        (process.plans, process.operation) = (plans, Some(call));
        Ok(process.step())
    }

    /// The execution of the plan in flight of the process.
    fn execute(&mut self, slot: usize) {
        let process = &mut self.processes[slot];
        let pages = &mut process.state.pages;
        match process.plans[0] {
            Map(address, frame, kind) => {
                pages.push((address, frame, kind));
                pages.sort_unstable_by_key(|page| page.0);
            }
            Unmap(address) => pages.retain(|page| page.0 != address),
            Zero(frame) => self.bytes[frame as usize] = 0,
            plan => panic!("{plan:?}"),
        }
        process.executed = true;
    }
}

/// A call of an operation, with arguments that are valid more often than not. `left` holds
/// the pages that the limit, the cap and the pool leave to the process, and the least.
fn operation(draw: &mut Draw, state: &Seen, left: [u64; 4]) -> Call {
    let operation = match (state.regions.is_empty(), state.pages.is_empty()) {
        (true, _) if !draw.one_in(4) => 0,
        (_, true) if !draw.one_in(4) => draw.of(&[4, 4, 5]),
        _ => draw.below(16),
    };
    // Next to the start of the window, to the first limit between two slots and to the end.
    let place = at(draw.of(&[0, 0, 0, 500, 500, 262_120]) + draw.below(24));
    let other = [(place, 8, 0, None)];
    let known = operation >= 3 && !state.regions.is_empty() && !draw.one_in(10);
    let (start, length, ..) = draw.of(if known { &state.regions[..] } else { &other });
    let mut page = start + draw.below(length.min(130)) * PAGE * draw.below(2);
    if (8..13).contains(&operation) && !state.pages.is_empty() && !draw.one_in(4) {
        page = draw.of(&state.pages).0;
    }
    let most = draw.of(&[4, 20, 100]);
    let mut pages = 1 + draw.below(most);
    if !draw.one_in(4) {
        // In the region, and all of them committed or none.
        let is = |page: u64| state.pages.iter().any(|mapped| mapped.0 == page);
        let alike = |next: &u64| is(*next) == is(page);
        let range = (page..start + length * PAGE).step_by(4096);
        pages = range.take(pages as usize).take_while(alike).count().max(1) as u64;
    }
    match draw.below(60) {
        0..3 => page += 1 + draw.below(PAGE - 1),
        3..5 => page = draw.of(&[0x1000, 0x40_3fff_f000, WINDOW.end, u64::MAX << 12]),
        5..11 => pages = draw.of(&[0, 0, 512, 513, 262_145, 1 << 52, u64::MAX]),
        _ => {}
    }
    let large = 60 + draw.below(80);
    let lengths = [pages, pages, large, large, large, 262_144];
    match operation {
        0..3 => Reserve(draw.of(&[0, page]), draw.of(&lengths)),
        3 => Commit(page, draw.of(&left) + draw.below(2)),
        4 => Commit(start, length.min(left[3]).max(1)),
        5..8 => Commit(page, pages),
        8..10 => Decommit(page, pages),
        10..13 if draw.one_in(6) => {
            Mprotect(page, pages, draw.of(&[0, 2, 4, 5, 6, 7, 8, 9, 1 << 63]))
        }
        10..13 => Mprotect(page, pages, draw.of(&[1, 3])),
        13 | 14 => Release(page),
        _ => Release(start),
    }
}

/// Compares the state of the fixture with that of the model, and checks on the fixture
/// alone what the contract says of every state.
fn compare(rig: &Rig, model: &Model) {
    let (mut holders, mut mapped) = (rig.stack(), BTreeSet::new());
    assert_eq!(model.free, holders, "the free stack");
    let zero = |frame: &u32| rig.frames[*frame as usize] == [0; 4096];
    assert!(holders.iter().all(zero), "a free frame is not zero");
    let mut frames = rig.frames.iter().zip(&model.bytes);
    let same = frames.all(|(frame, byte)| *frame == [*byte; 4096]);
    assert!(same, "the bytes of the frames");
    for (slot, process) in model.processes.iter().enumerate() {
        let seen = rig.seen(slot);
        assert_eq!(seen, process.state, "{slot}: the state");
        assert_eq!(rig.rows(slot), process.rows, "{slot}: the rows");
        let (mut end, mut rest) = (WINDOW.start, seen.pages.iter().peekable());
        for (start, pages, count, _) in &seen.regions {
            assert!(end <= *start, "{slot}: a region meets another");
            end = start + pages * PAGE;
            let inside = from_fn(|| rest.next_if(|page| (*start..end).contains(&page.0)));
            let committed = inside.count() as u64;
            // The reset at the end of the process unmaps the pages and lowers no count.
            let settled = seen.busy || process.ended || committed == *count;
            assert!(settled, "{slot}: a page or a frame without the other");
        }
        let within = end <= WINDOW.end && rest.next().is_none();
        assert!(within, "{slot}: a region or a page out of its range");
        let own = BTreeSet::from_iter(&seen.chain);
        let mut frames = seen.pages.iter().map(|page| page.1);
        let single = frames.all(|frame| own.contains(&frame) && mapped.insert(frame));
        assert!(single, "{slot}: a frame of another holder or mapping");
        let loaded = seen.loaded.len() as u64;
        let usage = [seen.chain.len() as u64 - loaded, loaded];
        assert_eq!(seen.usage, usage, "{slot}: the usages");
        holders.extend(seen.chain);
    }
    holders.sort_unstable();
    let each = holders.into_iter().eq(0..rig.frames.len() as u32);
    assert!(each, "a frame without its one holder");
}

/// The first word of the text of a value.
fn name(value: impl Debug) -> String {
    let text = format!("{value:?}");
    String::from(text.split('(').next().unwrap_or_default())
}

/// Every call gives the result of the model, so the plans in the order of the contract,
/// and leaves the state of the model. The fixture stops at a map of another kind than
/// `UserReadWrite` and `UserReadOnly`.
#[test]
fn random_calls_of_four_processes_give_what_the_model_gives() {
    let mut counts: BTreeMap<String, u32> = BTreeMap::new();
    let mut count = |name: String| *counts.entry(name).or_default() += 1;
    for seed in 1..=SEEDS {
        let mut draw = Draw(seed);
        let [frames, most] = [60 + draw.below(240), 10 + draw.below(110)];
        let [limit, cap] = [most + draw.below(8), most + draw.below(8)];
        let rows = 2 + draw.below(5) as usize;
        let mut rig = Rig::new(frames as u32, rows, cap as u32, limit);
        // The items of the largest write set.
        rig.room = 5;
        let mut model = Model {
            processes: (0..PROCESSES).map(|_| Process::default()).collect(),
            free: (0..frames as u32).collect(),
            bytes: std::vec![0; frames as usize],
            rows,
            limits: [limit, cap],
        };
        for turn in 0.. {
            // After the turns only the plans that are left go on.
            let mut processes = model.processes.iter();
            let slot = match processes.position(|process| process.state.busy) {
                _ if turn < TURNS => draw.below(PROCESSES as u64) as usize,
                Some(slot) => slot,
                None => break,
            };
            let mut place = Place(format!("seed {seed}, turn {turn}, process {slot}"));
            let held = &model.processes[slot];
            let (busy, ended) = (held.state.busy, held.ended);
            if busy && !held.executed && !draw.one_in(12) {
                rig.execute(slot);
                model.execute(slot);
            }
            let process = &mut model.processes[slot];
            let state = &mut process.state;
            match if busy || ended { 100 } else { draw.below(100) } {
                // The process ends, also between two steps of a release.
                event if event < 2 || event < 20 && state.chain.len() > 64 => {
                    rig.reset(slot);
                    state.pages.clear();
                    state.tables = 0;
                    process.ended = true;
                    continue;
                }
                2..5 if state.usage[1] < 4 && !model.free.is_empty() => {
                    rig.load(slot);
                    let frame = model.free.pop_front().expect("a free frame");
                    state.chain.insert(0, frame);
                    state.loaded.insert(0, frame);
                    state.usage[1] += 1;
                    continue;
                }
                // Other mappings of the process take the tables but for 3 at most.
                5 | 6 if state.tables < 31 => {
                    let more = (31 - state.tables).saturating_sub(draw.below(4) as usize);
                    rig.spaces[slot].used += more;
                    state.tables += more;
                    continue;
                }
                // The process writes to its frames, but to the pages that are read-only.
                7..15 => {
                    let byte = 1 + draw.below(255) as u8;
                    let pages = state.pages.iter().filter(|page| page.2 == RW);
                    for frame in pages.map(|page| &page.1).chain(&state.loaded) {
                        model.bytes[*frame as usize] = byte;
                        rig.frames[*frame as usize] = [byte; 4096];
                    }
                    continue;
                }
                _ => {}
            }
            let [limit, cap] = model.limits.map(|most| most - state.usage[0]);
            let free = model.free.len() as u64;
            let left = [limit, cap, free, limit.min(cap).min(free)];
            let other = [Acknowledge, Revoke][(busy || ended && !draw.one_in(6)) as usize];
            let call = match (busy && process.executed, ended) {
                (true, _) if !draw.one_in(12) => Acknowledge,
                (_, false) if !draw.one_in(30) => operation(&mut draw, state, left),
                _ => other,
            };
            let live = rig.processes[slot];
            let cases = [10, 60][(call == Acknowledge) as usize];
            let stale = draw.one_in(cases).then(|| draw.of(&refused(live)));
            let (reference, stale) = stale.map_or((live, None), |stale| (stale.0, Some(stale.1)));
            let armed = draw.one_in(6);
            place.0 += &format!(": {call:x?} for {reference:?}, armed: {armed}");
            let expected = model.call(slot, call, stale, armed);
            let given = rig.enter(reference, call, armed);
            assert_eq!(given, expected);
            compare(&rig, &model);
            let process = &model.processes[slot];
            let entry = match (call, given, process.operation) {
                (Acknowledge, Ok(_), Some(operation)) => format!("+{}", name(operation)),
                _ => name(call),
            };
            let rest = given == Ok(Again) && !process.state.chain.is_empty();
            let rest = if rest { ", frames left" } else { "" };
            count(format!("{entry} {}{rest}", given.map_or_else(name, name)));
            for (other, process) in model.processes.iter().enumerate() {
                if given.is_ok() && other != slot && process.state.busy {
                    count(format!("beside a plan, executed: {}", process.executed));
                }
            }
        }
    }
    // The errors of the contract by each entry, the fault-injection point of the operations,
    // the plans and the ends that a call and that an acknowledgement gives, and two more.
    assert_eq!(counts.len(), 57 + 5 + 10 + 15 + 2, "{counts:#?}");
    assert!(counts.values().all(|count| *count >= 5), "{counts:#?}");
}
