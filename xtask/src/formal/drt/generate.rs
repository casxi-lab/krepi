//! The generator of the differential random tests of the object table: from
//! the empty world, sequences of requests that the contract mostly accepts,
//! with a share of calls that it refuses with an error, as
//! `docs/formal-verification.md` (Generator) describes.
//!
//! The driver of the specification is the oracle: after each request the
//! generator reads the handles of the result and the canonical text of the
//! world, the slots with their states and generations, the keys of the
//! buffer and the free records, and chooses the next request from them. It
//! models no entry itself. Its numbers come from [`SplitMix64`] seeded by the
//! seed of the sequence, and nothing else, so a seed gives the same requests
//! whenever the driver answers them alike.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::wire::{Answer, Request, Response};

/// The request of the line of the host side without its first word that
/// `format!` makes of the arguments.
macro_rules! op {
    ($($format:tt)*) => {
        Request::new(format!($($format)*))
    };
}

/// The share of the steps of a random sequence, in percent, at which the
/// generator makes a call that the contract refuses.
pub const ILLEGAL: u64 = 10;

/// The most steps of a random sequence after its `seq`.
pub const STEPS: u64 = 64;

/// One sequence in `FILL`, by its seed, fills the buffer: `ObjectTable::new`,
/// [`W`] distinct keys and one more, the `W + 2` steps that `WriteSetFull`
/// needs.
pub const FILL: u64 = 32;

/// The keys that a buffer holds, `WRITE_SET_CAPACITY` of the core.
pub const W: usize = 64;

/// The sizes of the eight allocations and of a page that the requests give,
/// a copy of the constants of `kernel/src/objects.rs` by their names, which a
/// test holds equal to them.
pub const SIZES: [(&str, u64); 9] = [
    ("PROCESS_SLOT_BYTES", 224),
    ("THREAD_SLOT_BYTES", 56),
    ("ENDPOINT_SLOT_BYTES", 56),
    ("NOTIFICATION_SLOT_BYTES", 56),
    ("DEVICE_GRANT_SLOT_BYTES", 56),
    ("CAPABILITY_ENTRY_BYTES", 736),
    ("REGION_ROW_BYTES", 64),
    ("WRITE_SET_BYTES", 48_648),
    ("PAGE_SIZE", 0x1000),
];

/// The owner identities of the eight allocations, as [`SIZES`].
pub const OWNERS: [(&str, u64); 8] = [
    ("OWNER_PROCESSES", 0x4f42_4a45_4354_0001),
    ("OWNER_THREADS", 0x4f42_4a45_4354_0002),
    ("OWNER_ENDPOINTS", 0x4f42_4a45_4354_0003),
    ("OWNER_NOTIFICATIONS", 0x4f42_4a45_4354_0004),
    ("OWNER_DEVICE_GRANTS", 0x4f42_4a45_4354_0005),
    ("OWNER_CAPABILITY_TABLES", 0x4f42_4a45_4354_0006),
    ("OWNER_REGION_TABLES", 0x4f42_4a45_4354_0007),
    ("OWNER_WRITE_SETS", 0x4f42_4a45_4354_0008),
];

/// The pool names in the order of the pool numbers.
const POOLS: [&str; 6] = [
    "process",
    "thread",
    "endpoint",
    "notification",
    "device_directory",
    "device_grant",
];

/// The kinds that are not those of a pool.
const OTHER_KINDS: [&str; 2] = ["reply", "vm_region"];

/// The quota items in the order of a record.
const ITEMS: [&str; 7] = [
    "child_processes",
    "endpoints",
    "notifications",
    "capability_slots",
    "committed_pages",
    "loaded_pages",
    "page_table_pages",
];

/// The positions of the five split items in a record.
const SPLIT: [usize; 5] = [0, 1, 2, 4, 5];

/// The pools that the boot carves, by position, and the positions of their
/// capacities and control reserves in the capacities.
const CARVED: [(usize, usize, usize); 5] =
    [(0, 0, 7), (1, 1, 8), (2, 2, 9), (3, 3, 10), (5, 4, 11)];

/// SplitMix64: a 64-bit state that advances by a fixed odd constant, each
/// output a mix of the state. Written here so that a seed keeps its stream.
#[derive(Debug, Clone)]
pub struct SplitMix64(u64);

impl SplitMix64 {
    pub fn new(seed: u64) -> SplitMix64 {
        SplitMix64(seed)
    }

    /// The next output.
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below `n`, or 0 when `n` is 0.
    pub fn below(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.next() % n }
    }

    /// A number from `low` below `low + n`, or once in eight one near 2^64.
    fn huge(&mut self, low: u64, n: u64) -> u64 {
        let (value, k) = (low + self.below(n), self.below(4));
        [u64::MAX - k, value][usize::from(self.below(8) > 0)]
    }

    /// A number from 0 to `max`.
    fn upto(&mut self, max: u64) -> u64 {
        match max.checked_add(1) {
            Some(n) => self.below(n),
            None => self.next(),
        }
    }

    /// An item of the non-empty `items`.
    fn pick<T: Clone>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize].clone()
    }
}

/// A sequence that the generator made with the answers of the driver.
#[derive(Debug, Clone)]
pub struct Sequence {
    pub seed: u64,
    /// Whether it is a sequence that fills the buffer.
    pub fill: bool,
    /// Its requests, `seq` first.
    pub requests: Vec<Request>,
    /// The responses of the driver of the specification.
    pub spec: Vec<Response>,
    /// The steps at which the generator aimed at a refusal.
    pub aimed: usize,
}

/// The sequence of `seed`, each request answered by `ask`.
pub fn sequence(
    seed: u64,
    mut ask: impl FnMut(&Request) -> Result<Response, String>,
) -> Result<Sequence, String> {
    let mut g = Gen::new(seed);
    let (fill, mut aimed) = (g.rng.below(FILL) == 0, 0);
    let (mut requests, mut spec) = (Vec::new(), Vec::new());
    let mut step = |g: &mut Gen, request: Request| {
        let response = ask(&request)?;
        g.observe(&request, &response)?;
        requests.push(request);
        spec.push(response);
        Ok::<(), String>(())
    };
    step(&mut g, op!("seq seed={seed}"))?;
    if fill {
        let table = g.new_table(false);
        step(&mut g, table)?;
        for request in g.fill() {
            step(&mut g, request)?;
        }
    }
    let steps = if fill { 0 } else { 1 + g.rng.below(STEPS) };
    for _ in 0..steps {
        let illegal = g.rng.below(100) < ILLEGAL;
        aimed += usize::from(illegal);
        let request = if illegal { g.illegal() } else { g.legal() };
        step(&mut g, request)?;
    }
    Ok(Sequence {
        seed,
        fill,
        requests,
        spec,
        aimed,
    })
}

/// A reference that `occupy` returned.
#[derive(Debug, Clone, Copy)]
struct Ref {
    pool: u64,
    slot: u64,
    generation: u64,
}

/// What the generator reads of the world in the canonical text: the state
/// and the generation of each slot of each pool, with a table, the keys of
/// the buffer and the seven items `[limit, ordinary, control]` of each free
/// record by its handle number.
#[derive(Debug, Default)]
struct View {
    slots: Vec<Vec<(String, u64)>>,
    keys: Vec<String>,
    records: BTreeMap<usize, [[u64; 3]; 7]>,
}

/// The view of the canonical text `state`.
fn view(state: &str) -> Option<View> {
    let mut view = View::default();
    for segment in state.split(' ') {
        let (prefix, content) = segment.split_once('=')?;
        let items = content.split(';').filter(|item| !item.is_empty());
        match prefix {
            "pool" => {
                let (_, slots) = content.split_once(':')?;
                let slots = slots.split(';').filter(|slot| !slot.is_empty());
                let slot = |slot: &str| {
                    let (state, rest) = slot.split_once('/')?;
                    Some((state.to_string(), rest.split('/').next()?.parse().ok()?))
                };
                view.slots.push(slots.map(slot).collect::<Option<_>>()?);
            }
            "ws" => {
                let keys = items.map(|entry| entry.split_once('>').map(|(key, _)| key.into()));
                view.keys = keys.collect::<Option<_>>()?;
            }
            "records" => {
                for record in items {
                    let (handle, items) = record.split_once(':')?;
                    let mut quota = [[0; 3]; 7];
                    for (at, item) in items.split(',').enumerate() {
                        let numbers = item.split('.').map(|n| n.parse().ok());
                        let numbers: Vec<u64> = numbers.collect::<Option<_>>()?;
                        *quota.get_mut(at)? = numbers.try_into().ok()?;
                    }
                    let handle = handle.strip_prefix('h')?.parse().ok()?;
                    view.records.insert(handle, quota);
                }
            }
            _ => {}
        }
    }
    Some(view)
}

/// The generator of one sequence.
struct Gen {
    rng: SplitMix64,
    view: View,
    /// The capacities and the first pool number of the table, once built.
    table: Option<([u64; 14], u64)>,
    /// The capacities that `objects::validate_capacities` gave.
    validated: Vec<String>,
    /// The handles in order: a reference, or none for a free record.
    handles: Vec<Option<Ref>>,
    /// The requests that the next legal steps make.
    plan: VecDeque<Request>,
}

/// The numbers joined by `/`.
fn joined(numbers: &[u64]) -> String {
    Vec::from_iter(numbers.iter().map(u64::to_string)).join("/")
}

/// The numbers of a value joined by `/`.
fn numbers<const N: usize>(text: &str) -> Option<[u64; N]> {
    let numbers: Option<Vec<u64>> = text.split('/').map(|n| n.parse().ok()).collect();
    numbers?.try_into().ok()
}

impl Gen {
    fn new(seed: u64) -> Gen {
        let (view, plan) = (View::default(), VecDeque::new());
        let (validated, handles) = (Vec::new(), Vec::new());
        let rng = SplitMix64::new(seed);
        Gen {
            rng,
            view,
            table: None,
            validated,
            handles,
            plan,
        }
    }

    /// Reads the response to `request`.
    fn observe(&mut self, request: &Request, response: &Response) -> Result<(), String> {
        let state = &response.state;
        self.view = view(state).ok_or_else(|| format!("not a canonical text: {state}"))?;
        if !matches!(response.answer, Answer::Ok(_)) {
            return Ok(());
        }
        if let Some(handle) = response.field("handle") {
            if handle != format!("h{}", self.handles.len()) {
                return Err(format!("the driver numbers a handle {handle}"));
            }
            let reference = response.field("reference").and_then(|r| {
                let [pool, slot, generation] = numbers(&r.strip_prefix('r')?.replace(':', "/"))?;
                Some(Ref {
                    pool,
                    slot,
                    generation,
                })
            });
            self.handles.push(reference);
        }
        match request.op.as_str() {
            "objects::validate_capacities" => {
                self.validated
                    .extend(response.field("capacities").map(String::from));
            }
            "ObjectTable::new" => {
                let capacities = request.arg("capacities").and_then(numbers::<14>);
                let first = request.arg("first").and_then(|first| first.parse().ok());
                self.table = capacities.zip(first);
            }
            _ => {}
        }
        Ok(())
    }

    /// A legal step: the next of the plan, or a new action.
    fn legal(&mut self) -> Request {
        if let Some(next) = self.plan.pop_front() {
            return next;
        }
        if self.table.is_none() {
            return match self.rng.below(8) {
                0..=3 => self.new_table(false),
                4 => self.validate(false),
                5 => self.capacities(),
                6 => self.quota(false),
                _ => op!("WriteSet::discard"),
            };
        }
        match self.rng.below(16) {
            0..=2 => self.occupy(),
            3..=4 => self.release(),
            5..=6 => op!("WriteSet::commit point=none"),
            7 => self.stage(),
            8 => self.resolve(false),
            9 => self.choose(false),
            10 => op!("ObjectTable::counts pool={}", self.rng.pick(&POOLS)),
            11 => op!("WriteSet::discard"),
            12 => self.capacities(),
            _ => self.quota(false),
        }
    }

    /// A step that the contract refuses: the one of `stale_release`, or one
    /// of an entry that can be refused in the world: one with a table, one
    /// with a free record, of the six quota entries that can be refused
    /// thrice as often, or one of the two that need neither.
    fn illegal(&mut self) -> Request {
        if let Some(request) = self.stale_release() {
            return request;
        }
        let (table, records) = (self.table.is_some(), !self.view.records.is_empty());
        let open = [
            true, true, table, table, table, table, table, records, records, records,
        ];
        let open = Vec::from_iter((0..open.len()).filter(|at| open[*at]));
        match self.rng.pick(&open) {
            0 => self.validate(true),
            1 => self.new_table(true),
            2 => self.resolve(true),
            3 => self.choose(true),
            4 => self.bad_occupy(),
            5 => self.bad_release(),
            6 => op!("WriteSet::commit point=armed"),
            _ => self.quota(true),
        }
    }

    /// The fields of a record of small capacities: a few slots in each pool,
    /// at least as many threads as processes, reserves of 0 or 1 within their
    /// pools, and once in eight the most capability slots, 65,536.
    fn fields(&mut self) -> [u64; 12] {
        let mut fields = [1 + self.rng.below(3); 12];
        fields[1] += self.rng.below(3);
        for (at, most) in [(2, 3), (3, 3), (4, 2), (5, 4), (6, 2)] {
            fields[at] = 1 + self.rng.below(most);
        }
        fields[5] = [65_536, fields[5]][usize::from(self.rng.below(8) > 0)];
        for at in 0..5 {
            fields[7 + at] = self.rng.below(2).min(fields[at]);
        }
        fields
    }

    /// `objects::validate_capacities` of a record of [`Gen::fields`], or with
    /// `bad` one that a check refuses, at times with few free pages or the most others.
    fn validate(&mut self, bad: bool) -> Request {
        let (mut fields, small, mut length) = (self.fields(), self.rng.below(64), 48);
        let mut free = [small, 1 << 20][usize::from(self.rng.below(4) > 0)];
        match self.rng.below(6) {
            _ if !bad => {}
            3 => length = 47,
            5 => free = 0,
            _ => self.invalid(&mut fields),
        }
        let bytes = fields
            .iter()
            .flat_map(|field| (*field as u32).to_le_bytes());
        let bytes = String::from_iter(bytes.take(length).map(|byte| format!("{byte:02x}")));
        let (pool, cpus, others) = (self.rng.below(5), 1 + self.rng.below(2), self.rng.below(5));
        let others = [u64::MAX, others][usize::from(self.rng.below(16) > 0)];
        let sizes = joined(&SIZES.map(|(_, size)| size));
        op!(
            "objects::validate_capacities bytes={bytes} free={free} table_pool={pool} cpus={cpus} others={others} sizes={sizes}"
        )
    }

    /// `fields` made invalid for `Capacities::valid`: a capacity of 0, fewer
    /// threads than processes, a reserve beyond its pool or 65,537 capability slots.
    fn invalid(&mut self, fields: &mut [u64]) {
        match self.rng.below(4) {
            0 => fields[self.rng.below(7) as usize] = 0,
            1 => (fields[0], fields[1]) = (3, 2),
            2 => fields[7] = fields[0] + 1,
            _ => fields[5] = 65_537,
        }
    }

    /// `Capacities::allocations` or `root_limits` of capacities that
    /// `validate_capacities` gave in the sequence, as the sequences of the
    /// driver require, or a legal `validate_capacities` before there are any.
    fn capacities(&mut self) -> Request {
        if self.validated.is_empty() {
            return self.validate(false);
        }
        let capacities = self.rng.pick(&self.validated);
        if self.rng.below(2) == 0 {
            let sizes = joined(&SIZES.map(|(_, size)| size));
            let owners = joined(&OWNERS.map(|(_, owner)| owner));
            return op!(
                "Capacities::allocations capacities={capacities} sizes={sizes} owners={owners}"
            );
        }
        let mut value = || {
            let small = 2 + self.rng.below(14);
            self.rng.pick(&[0, 1, small, 1 << 32, u64::MAX])
        };
        let (committed, loaded) = (value(), value());
        op!("Capacities::root_limits capacities={capacities} committed={committed} loaded={loaded}")
    }

    /// `ObjectTable::new` of capacities that `validate_capacities` gave or of
    /// small ones, at a first pool number that fits, on storage of their
    /// sizes; with `bad`, at the first pool number 0 or one whose successors
    /// do not fit, on storage of another size, or of invalid capacities.
    fn new_table(&mut self, bad: bool) -> Request {
        let given = !self.validated.is_empty() && self.rng.below(2) == 0;
        let given = given.then(|| self.rng.pick(&self.validated));
        let mut caps = given.as_deref().and_then(numbers::<14>).unwrap_or_else(|| {
            let mut caps = [0; 14];
            caps[..12].copy_from_slice(&self.fields());
            caps[12..].copy_from_slice(&[self.rng.below(5), 1 + self.rng.below(2)]);
            caps
        });
        let mut first = match self.rng.below(8) {
            0 => u64::MAX - 5,
            _ => 1 + self.rng.below(1000),
        };
        let mut storage = [caps[0], caps[1], caps[2], caps[3], caps[4]];
        let at = self.rng.below(5) as usize;
        match self.rng.below(5) {
            _ if !bad => {}
            0 => first = 0,
            1 => first = u64::MAX - 4,
            2 if storage[at] > 0 => storage[at] -= 1,
            4 => {
                self.invalid(&mut caps);
                storage = [caps[0], caps[1], caps[2], caps[3], caps[4]];
            }
            _ => storage[at] += 1,
        }
        let (caps, storage) = (joined(&caps), joined(&storage));
        op!("ObjectTable::new capacities={caps} first={first} storage={storage}")
    }

    /// The first pool number and the capacities of the table.
    fn table(&self) -> ([u64; 14], u64) {
        self.table.unwrap_or(([0; 14], 0))
    }

    /// Whether the slot `slot` of the pool at `at` is allocated.
    fn allocated(&self, at: usize, slot: usize) -> bool {
        let state = self.view.slots.get(at).and_then(|slots| slots.get(slot));
        state.is_some_and(|(state, _)| state != "free" && state != "retired")
    }

    /// The free slots of the pool at `at`.
    fn free(&self, at: usize) -> Vec<usize> {
        let slots = self.view.slots.get(at).map_or(&[][..], Vec::as_slice);
        Vec::from_iter((0..slots.len()).filter(|slot| slots[*slot].0 == "free"))
    }

    /// The position of the pool of a reference, with a table.
    fn position(&self, r: &Ref) -> Option<usize> {
        let at = r.pool.checked_sub(self.table().1)?;
        (at < 6).then_some(at as usize)
    }

    /// The handles of live references: their numbers and references.
    fn live(&self) -> Vec<(usize, Ref)> {
        let handles = self.handles.iter().enumerate();
        let refs = handles.filter_map(|(n, held)| held.map(|r| (n, r)));
        let live = |(_, r): &(usize, Ref)| {
            let at = self.position(r);
            let current = at.and_then(|at| self.view.slots.get(at)?.get(r.slot as usize));
            at.is_some_and(|at| self.allocated(at, r.slot as usize))
                && current.is_some_and(|(_, generation)| *generation == r.generation)
        };
        Vec::from_iter(refs.filter(live))
    }

    /// The handles of references of the table that are no longer live.
    fn released(&self) -> Vec<usize> {
        let live = self.live();
        Vec::from_iter((0..self.handles.len()).filter(|n| {
            let held = self.handles[*n].is_some_and(|r| self.position(&r).is_some());
            held && !live.iter().any(|(m, _)| m == n)
        }))
    }

    /// Half the illegal steps when the slot of a released reference is allocated
    /// again: its slot and counts staged and its `release`, which the
    /// contract refuses as `StaleReference` for the generation.
    fn stale_release(&mut self) -> Option<Request> {
        let reused = Vec::from_iter(self.released().into_iter().filter(|n| {
            let at = self.handles[*n].and_then(|r| Some((self.position(&r)?, r.slot)));
            at.is_some_and(|(at, slot)| self.allocated(at, slot as usize))
        }));
        if reused.is_empty() || self.rng.below(2) > 0 {
            return None;
        }
        let n = self.rng.pick(&reused);
        let r = self.handles[n]?;
        let name = POOLS[self.position(&r)?];
        self.plan.extend([
            op!("WriteSet::stage key=counts:{name}"),
            op!("ObjectTable::release reference=h{n} kind={name}"),
        ]);
        Some(op!("WriteSet::stage key=slot:{name}:{}", r.slot))
    }

    /// The slot that `choose` gives in the pool at `at` for `class`, as the
    /// contract states it: the lowest free one of the ordinary range, or for
    /// a control allocation of the reserved tail first.
    fn chosen(&self, at: usize, class: &str) -> Option<usize> {
        let (caps, _) = self.table();
        let carved = CARVED.iter().find(|(pool, _, _)| *pool == at);
        let reserve = carved.map_or(0, |(_, _, reserve)| caps[*reserve] as usize);
        let free = self.free(at);
        let length = self.view.slots.get(at).map_or(0, Vec::len);
        let tail = length.saturating_sub(reserve);
        let ordinary = free.iter().copied().find(|slot| *slot < tail);
        match class {
            "control" => free.iter().copied().find(|slot| *slot >= tail).or(ordinary),
            _ => ordinary,
        }
    }

    /// The plan of an occupation: `choose`, the slot and the counts staged,
    /// `occupy`, the slot sometimes staged again, and sometimes the commit.
    fn occupy(&mut self) -> Request {
        let mut options = Vec::new();
        for (at, _, _) in CARVED {
            for class in ["ordinary", "control"] {
                options.extend(self.chosen(at, class).map(|slot| (at, class, slot)));
            }
        }
        if options.is_empty() {
            return self.stage();
        }
        let (at, class, slot) = self.rng.pick(&options);
        let (pool, name) = (self.table().1 + at as u64, POOLS[at]);
        let live = self.live().into_iter();
        let processes = Vec::from_iter(live.filter(|(_, r)| self.position(r) == Some(0)));
        let owner = match processes.is_empty() || self.rng.below(3) > 0 {
            true => "kernel".to_string(),
            false => format!("h{}", self.rng.pick(&processes).0),
        };
        self.plan.extend([
            op!("WriteSet::stage key=slot:{name}:{slot}"),
            op!("WriteSet::stage key=counts:{name}"),
            op!("ObjectTable::occupy pool={pool} slot={slot} owner={owner}"),
        ]);
        if self.rng.below(2) == 0 {
            self.plan
                .push_back(op!("WriteSet::stage key=slot:{name}:{slot}"));
        }
        if self.rng.below(2) == 0 {
            self.plan.push_back(op!("WriteSet::commit point=none"));
        }
        op!("ObjectTable::choose pool={pool} class={class}")
    }

    /// The plan of a release of a live reference: its slot and its counts
    /// staged, `release`, and sometimes the commit.
    fn release(&mut self) -> Request {
        let live = self.live();
        if live.is_empty() {
            return self.occupy();
        }
        let (n, r) = self.rng.pick(&live);
        let name = POOLS[self.position(&r).unwrap_or_default()];
        self.plan.extend([
            op!("WriteSet::stage key=counts:{name}"),
            op!("ObjectTable::release reference=h{n} kind={name}"),
        ]);
        if self.rng.below(2) == 0 {
            self.plan.push_back(op!("WriteSet::commit point=none"));
        }
        op!("WriteSet::stage key=slot:{name}:{}", r.slot)
    }

    /// `stage` of a key that the buffer holds, a third of the time, or of
    /// another key.
    fn stage(&mut self) -> Request {
        if !self.view.keys.is_empty() && self.rng.below(3) == 0 {
            return op!("WriteSet::stage key={}", self.rng.pick(&self.view.keys));
        }
        let at = self.rng.below(6) as usize;
        let length = self.view.slots.get(at).map_or(1, Vec::len) as u64;
        let key = match self.rng.below(6) {
            0..=2 => format!("slot:{}:{}", POOLS[at], self.rng.below(length + 1)),
            3 => format!("counts:{}", POOLS[at]),
            4 => "kernel".to_string(),
            _ => format!("other:{}", self.rng.below(4)),
        };
        op!("WriteSet::stage key={key}")
    }

    /// The reference of the device directory, which the table allocates.
    fn directory(&self) -> String {
        let directory = self.view.slots.get(4).and_then(|slots| slots.first());
        let generation = directory.map_or(1, |(_, generation)| *generation);
        format!("r{}:0:{generation}", self.table().1 + 4)
    }

    /// `resolve` of a live reference or of the device directory; with `bad`,
    /// of a reference of another kind, a generation next to the current one of
    /// an allocated slot, a released reference or a slot beyond its pool.
    fn resolve(&mut self, bad: bool) -> Request {
        let first = self.table().1;
        if !bad {
            let live = self.live().into_iter();
            let live = live.filter_map(|(n, r)| Some((format!("h{n}"), self.position(&r)?)));
            let options = Vec::from_iter([(self.directory(), 4)].into_iter().chain(live));
            let (reference, at) = self.rng.pick(&options);
            return op!(
                "ObjectTable::resolve reference={reference} kind={}",
                POOLS[at]
            );
        }
        let mut allocated = Vec::new();
        for (at, slots) in self.view.slots.iter().enumerate() {
            for (slot, (_, generation)) in slots.iter().enumerate() {
                if self.allocated(at, slot) {
                    allocated.push((at, slot, *generation));
                }
            }
        }
        let (at, slot, generation) = self.rng.pick(&allocated);
        let (pool, length) = (first + at as u64, self.view.slots[at].len() as u64);
        let stale = match generation > 0 && self.rng.below(2) == 0 {
            true => generation - 1,
            false => generation + 1,
        };
        let released = self.released();
        let (reference, kind) = match self.rng.below(4) {
            0 => {
                let mut kinds = Vec::from_iter(POOLS.iter().filter(|kind| **kind != POOLS[at]));
                kinds.extend(OTHER_KINDS.iter());
                (
                    format!("r{pool}:{slot}:{generation}"),
                    *self.rng.pick(&kinds),
                )
            }
            1 if !released.is_empty() => {
                let n = self.rng.pick(&released);
                let at = self.handles[n].and_then(|r| self.position(&r));
                (format!("h{n}"), POOLS[at.unwrap_or_default()])
            }
            2 => (
                format!("r{pool}:{}:1", length + self.rng.below(3)),
                POOLS[at],
            ),
            _ => (format!("r{pool}:{slot}:{stale}"), POOLS[at]),
        };
        op!("ObjectTable::resolve reference={reference} kind={kind}")
    }

    /// `choose` of a pool with a free slot in the range of the class; with
    /// `bad`, of a number of no pool, of the device directory or of a pool
    /// without a free slot in the range.
    fn choose(&mut self, bad: bool) -> Request {
        let first = self.table().1;
        let mut options = Vec::new();
        for at in 0..6 {
            for class in ["ordinary", "control"] {
                if self.chosen(at, class).is_some() != bad {
                    options.push((first + at as u64, class));
                }
            }
        }
        if bad {
            options.push((first.wrapping_add(6 + self.rng.below(3)), "ordinary"));
            options.push((first - 1, "control"));
        }
        if options.is_empty() {
            return op!("ObjectTable::counts pool={}", self.rng.pick(&POOLS));
        }
        let (pool, class) = self.rng.pick(&options);
        op!("ObjectTable::choose pool={pool} class={class}")
    }

    /// `occupy` of a slot beyond its pool, of a free slot that the buffer does
    /// not hold, or with the number of no carved pool.
    fn bad_occupy(&mut self) -> Request {
        let first = self.table().1;
        let (at, _, _) = self.rng.pick(&CARVED);
        let length = self.view.slots.get(at).map_or(0, Vec::len) as u64;
        let staged = |slot: &usize| {
            self.view
                .keys
                .contains(&format!("slot:{}:{slot}", POOLS[at]))
        };
        let unstaged = Vec::from_iter(self.free(at).into_iter().filter(|s| !staged(s)));
        let (pool, slot) = match self.rng.below(3) {
            0 if !unstaged.is_empty() => (first + at as u64, self.rng.pick(&unstaged) as u64),
            1 => (first.wrapping_add(6 + self.rng.below(3)), 0),
            _ => (first + at as u64, length + self.rng.below(3)),
        };
        op!("ObjectTable::occupy pool={pool} slot={slot} owner=kernel")
    }

    /// `release` of a live reference whose slot the buffer does not hold, of
    /// one with another kind, of a slot beyond its pool, or of the device
    /// directory with its slot and counts staged first.
    fn bad_release(&mut self) -> Request {
        let mut options = vec![(self.directory(), "device_directory")];
        for (n, r) in self.live() {
            let at = self.position(&r).unwrap_or_default();
            options.push((format!("h{n}"), POOLS[(at + 1) % 6]));
            if !self
                .view
                .keys
                .contains(&format!("slot:{}:{}", POOLS[at], r.slot))
            {
                options.push((format!("h{n}"), POOLS[at]));
            }
        }
        let (at, _, _) = self.rng.pick(&CARVED);
        let length = self.view.slots.get(at).map_or(0, Vec::len) as u64;
        let (pool, slot) = (self.table().1 + at as u64, length + self.rng.below(2));
        options.push((format!("r{pool}:{slot}:1"), POOLS[at]));
        let (reference, kind) = self.rng.pick(&options);
        let release = op!("ObjectTable::release reference={reference} kind={kind}");
        if reference != self.directory() {
            return release;
        }
        self.plan
            .extend([op!("WriteSet::stage key=counts:{kind}"), release]);
        op!("WriteSet::stage key=slot:{kind}:0")
    }

    /// A quota entry on the free records, or a new record; with `bad`, a call
    /// beyond the room of a record or its usage, a split beyond the room but
    /// within the limit, after an ordinary charge if none is used, a merge of
    /// a child with a usage, after a control usage when no child has one, or
    /// a `start_root` of a record whose split items are not 0.
    fn quota(&mut self, bad: bool) -> Request {
        let records = Vec::from_iter(self.view.records.iter().map(|(n, items)| (*n, *items)));
        let (capability_slots, pool) = (self.rng.below(5), self.rng.below(5));
        let start = op!("start_record capability_slots={capability_slots} table_pool={pool}");
        if records.is_empty() {
            return [op!("record"), start][self.rng.below(2) as usize].clone();
        }
        let (h, items) = self.rng.pick(&records);
        let at = self.rng.below(7) as usize;
        let [limit, ordinary, control] = items[at];
        let used = |items: &[[u64; 3]; 7]| SPLIT.iter().any(|at| items[*at][1..] != [0, 0]);
        let clear = |items: &[[u64; 3]; 7]| SPLIT.iter().all(|at| items[*at] == [0; 3]);
        let other = Vec::from_iter(records.iter().filter(|(n, _)| *n != h).copied());
        let more = 1 + self.rng.below(3);
        let class = self.rng.pick(&["ordinary", "control"]);
        let usage = if class == "ordinary" {
            ordinary
        } else {
            control
        };
        let entry = |op| format!("QuotaRecord::{op} record=h{h} item={}", ITEMS[at]);
        let room = limit.saturating_sub(ordinary);
        let (n, choice) = match bad {
            false => (self.rng.upto(room), self.rng.below(10)),
            true => (room.saturating_add(more), self.rng.below(6)),
        };
        match (bad, choice) {
            (false, 0) => op!("record"),
            (false, 1) => start,
            (false, 2) | (true, 0) => op!("{} n={n}", entry("check")),
            (false, 3) if class == "control" => {
                op!(
                    "{} n={} class=control",
                    entry("charge"),
                    self.rng.huge(1, 3)
                )
            }
            (false, 3) | (true, 1) => op!("{} n={n} class=ordinary", entry("charge")),
            (false, 4) => op!(
                "{} n={} class={class}",
                entry("credit"),
                self.rng.upto(usage)
            ),
            (true, 2) => op!(
                "{} n={} class={class}",
                entry("credit"),
                usage.saturating_add(more)
            ),
            // Two records first.
            (true, 3 | 4) if other.is_empty() => op!("record"),
            (false, 5) | (true, 3) if !other.is_empty() => {
                let (child, _) = self.rng.pick(&other);
                let split = SPLIT[self.rng.below(5) as usize];
                let [limit, used, _] = items[split];
                let n = [1 + self.rng.below(limit), used][usize::from(used > 0)];
                let share = match bad {
                    false => self.rng.upto(limit.saturating_sub(used)),
                    true => limit.saturating_sub(n) + 1 + self.rng.below(n),
                };
                let item = ITEMS[split];
                let split =
                    op!("QuotaRecord::split parent=h{h} child=h{child} item={item} share={share}");
                if !bad || used > 0 || limit == 0 {
                    return split;
                }
                self.plan.push_back(split);
                op!("QuotaRecord::charge record=h{h} item={item} n={n} class=ordinary")
            }
            (false, 6) | (true, 4) => {
                let children = Vec::from_iter(other.iter().filter(|(_, i)| used(i) == bad));
                let merge = |child| op!("QuotaRecord::merge parent=h{h} child=h{child}");
                match (children.is_empty(), other.first()) {
                    (false, _) => merge(self.rng.pick(&children).0),
                    (true, Some((child, _))) if bad => {
                        self.plan.push_back(merge(*child));
                        let item = ITEMS[SPLIT[self.rng.below(5) as usize]];
                        op!("QuotaRecord::charge record=h{child} item={item} n=1 class=control")
                    }
                    _ => op!("{}", entry("usage")),
                }
            }
            (false, 7) | (true, 5) => {
                let fit = Vec::from_iter(records.iter().filter(|(_, i)| clear(i) != bad));
                if fit.is_empty() {
                    return op!("{}", entry("usage"));
                }
                let (h, _) = *self.rng.pick(&fit);
                let limits = joined(&[0; 5].map(|_: u64| self.rng.huge(0, 9)));
                op!("QuotaRecord::start_root record=h{h} limits={limits}")
            }
            _ => op!("{}", entry("usage")),
        }
    }

    /// The requests of a sequence that fills the buffer after its table:
    /// [`W`] distinct keys, and one more that the full buffer refuses.
    fn fill(&mut self) -> Vec<Request> {
        let mut keys = BTreeSet::new();
        while keys.len() < W + 1 {
            let at = self.rng.below(6) as usize;
            keys.insert(match self.rng.below(4) {
                0 => format!("slot:{}:{}", POOLS[at], self.rng.below(4)),
                1 => format!("counts:{}", POOLS[at]),
                2 => "kernel".to_string(),
                _ => format!("other:{}", self.rng.next()),
            });
        }
        Vec::from_iter(keys.into_iter().map(|key| op!("WriteSet::stage key={key}")))
    }
}
