//! The quota records over a tree of processes: creations of objects and of children
//! with what they stage, aborts, grants, copies and closes in a random order from fixed
//! seeds. After each the records are those of a model that holds the objects, the
//! capabilities and the pages themselves, each with its owner, and counts them anew; and
//! each capability names its object, those of a child and its creator to the thread of the
//! child that thread.
//! No process ends here: the trees of the module `lifecycle` have that.
//!
//! Feature: krepi.kernel.creation

use super::children::{CHILD, next};
use super::commit::*;
use super::handles::*;
use super::spawn::{DATA, TEXT};
use super::staged::{objects, packed};
use super::*;

/// The capability slots of a table.
const TABLE: u64 = 24;

/// A process: its creator, none for the root; the limits of its record in the order of
/// [`ITEMS`]; its loaded pages; and the child that it has staged.
struct Member {
    process: ObjectRef,
    creator: Option<ObjectRef>,
    limits: [u64; 7],
    loaded: u64,
    staged: Staged,
}

/// A staged child: its shares, as its limits; the pages of its image; the two slots of
/// the table of its creator; and of each grant the slot and the object.
type Staged = ([u64; 7], u64, [u64; 2], Vec<(u64, ObjectRef)>);

/// The processes in the order of their creation, the endpoints and the notifications,
/// each after its owner, and the capabilities: the holder, the handle and the object.
/// The children of a process are those that it created, in this order.
struct Model {
    members: Vec<Member>,
    objects: Vec<(ObjectRef, ObjectRef)>,
    held: Vec<(ObjectRef, u64, ObjectRef)>,
}

impl Model {
    /// Compares the state: the record, the owner and the count of the capabilities of
    /// each object, the lifecycle record of each process with its links, the handle and
    /// the object of each capability, the sums of the usages with what is allocated, and
    /// those of the limits with `start`, the record of the root before its first
    /// creation.
    fn check(&self, state: &State, start: &[ItemQuota; 7]) {
        let (mut used, mut limits) = ([0_u64; 7], [0_u64; 7]);
        let names = |object| self.held.iter().filter(|held| held.2 == object).count() as u64;
        for member in &self.members {
            let process = member.process;
            let children = self.members.iter().filter(|m| m.creator == Some(process));
            let chain = |of: Option<ObjectRef>| {
                let made = |m: &&Member| of.is_some() && m.creator == of;
                let slots = self.members.iter().filter(made).map(|m| m.process.slot + 1);
                [std::vec![0], slots.collect(), std::vec![0]].concat()
            };
            let (own, beside) = (chain(Some(process)), chain(member.creator));
            let at = beside.iter().position(|slot| *slot == process.slot + 1);
            let [previous, next] = at.map_or([0; 2], |at| [beside[at - 1], beside[at + 1]]);
            let links = [own[1], own[own.len() - 2], previous, next];
            assert_eq!(state.records[process.slot as usize], alive(links));
            let owned = |pool| {
                let owned = self.objects.iter().filter(|(owner, _)| *owner == process);
                owned.filter(|(_, object)| object.pool == pool).count() as u64
            };
            let held = self.held.iter().filter(|held| held.0 == process);
            let [children, held] = [children.count() as u64, held.count() as u64];
            let (endpoints, notifications) = (owned(POOL + 2), owned(POOL + 3));
            let usage = [
                children,
                endpoints,
                notifications,
                held,
                0,
                member.loaded,
                33,
            ];
            let owner = member
                .creator
                .map_or(ObjectOwner::Kernel, ObjectOwner::Process);
            let record = std::array::from_fn(|one| item(member.limits[one], usage[one], 0));
            let expected = (SlotState::Allocated(owner), 1, record, names(process));
            let row = &state.slots[0][process.slot as usize];
            assert_eq!(*row, expected);
            assert!((0..7).all(|one| usage[one] <= member.limits[one]));
            used = std::array::from_fn(|one| used[one] + usage[one]);
            limits = std::array::from_fn(|one| limits[one] + row.2[one].limit);
        }
        for (owner, object) in &self.objects {
            let row = &state.slots[object.pool as usize - 1][object.slot as usize];
            let owner = SlotState::Allocated(ObjectOwner::Process(*owner));
            let expected = (owner, object.generation, names(*object));
            assert_eq!((row.0, row.1, row.3), expected);
        }
        for (holder, handle, object) in &self.held {
            let row = holder.slot as u64 * TABLE + (handle & 0xffff);
            let words = &state.entries[row as usize].words;
            let named = [object.pool, object.slot as u64, object.generation];
            assert_eq!((words[1], &words[4..7]), (handle >> 16, &named[..]));
        }
        let [processes, threads, endpoints, notifications, ..] = state.counts.map(|c| c.allocated);
        let filled = state.entries.iter().filter(|entry| entry.words[0] != 0);
        // The kernel domain owns the root, whose pages are not of the pool.
        let allocated = [
            processes - 1,
            endpoints,
            notifications,
            filled.count() as u64,
        ];
        assert_eq!((&used[..4], threads), (&allocated[..], processes));
        assert_eq!(used[5], LOADED + 64 - state.pool.1[3] as u64);
        for one in [0, 1, 2, 4, 5] {
            assert_eq!(limits[one], start[one].limit);
        }
    }
}

/// Of 2,400 operations each that passes changes the model, and a refused one leaves the
/// state. Each kind but the close passes and is refused, and children have children.
#[test]
fn the_quotas_of_a_tree_of_processes_are_conserved() {
    let (mut outcomes, mut grandchildren) = ([[0; 2]; 8], 0);
    for first in 1..9_u64 {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64.wrapping_mul(first);
        let mut fixture = Fixture::of([12, 13, 9, 9, 1, TABLE as u32, 1, 1, 1, 0, 0, 0]);
        let root = fixture.boots().expect("the root");
        fixture.caller = root;
        fixture.complete();
        // A child and its thread get the same slot, the root and its thread the last.
        let thread_of = |process: ObjectRef| ObjectRef {
            pool: POOL + 1,
            slot: process.slot + (process == root) as u32,
            ..process
        };
        let mut before = fixture.state();
        let start = before.slots[0][root.slot as usize].2;
        let mut model = Model {
            members: std::vec![Member {
                process: root,
                creator: None,
                limits: start.map(|item| item.limit),
                loaded: LOADED,
                staged: Staged::default(),
            }],
            objects: Vec::new(),
            held: std::vec![(root, OWN, root), (root, OWN_THREAD, thread_of(root))],
        };
        model.check(&before, &start);
        for _ in 0..300 {
            let index = next(&mut seed, model.members.len() as u64) as usize;
            let caller = model.members[index].process;
            let own = model.held.iter().filter(|held| held.0 == caller);
            let own: Vec<_> = own.copied().collect();
            let (_, source, object) = own[next(&mut seed, own.len() as u64) as usize];
            let [slot, other] = [TABLE; 2].map(|end| next(&mut seed, end));
            let row = |slot| (caller.slot as u64 * TABLE + slot) as usize;
            // The handle that an empty slot gives next has its generation.
            let handle = |slot| before.entries[row(slot)].words[1] << 16 | slot;
            fixture.caller = caller;
            let act = [0, 1, 2, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7][next(&mut seed, 13) as usize];
            let passed = match act {
                0 | 1 => {
                    let pool = [Pool::Endpoint, Pool::Notification][act];
                    let made = fixture.creates(pool, [OWN, OWN_THREAD, slot]);
                    if made.is_ok() {
                        let (made, ..) = fixture.held(caller, slot).expect("a capability");
                        assert_eq!(made.pool, POOL + 2 + act as u64);
                        model.objects.push((caller, made));
                        model.held.push((caller, handle(slot), made));
                    }
                    made.is_ok()
                }
                2 => {
                    // Up to half of what is left of each item, and a little more.
                    let left = before.slots[0][caller.slot as usize].2;
                    let shares = left.map(|one| (one.limit - one.ordinary) / 2 + 2);
                    let shares = shares.map(|end| next(&mut seed, end));
                    let [
                        children,
                        endpoints,
                        notifications,
                        pages,
                        committed,
                        loaded,
                        _,
                    ] = shares;
                    let pages = pages % 2;
                    let (masks, loaded) = (packed(slot, other, 31, 15), 4 + loaded);
                    let shares = objects(children, endpoints, notifications);
                    let begun = [OWN, masks, loaded << 32 | committed, shares, CHILD_IMAGE];
                    let begun = fixture.begins(begun).is_ok();
                    if begun {
                        for segment in &[TEXT, DATA][..1 + pages as usize] {
                            assert_eq!(fixture.spawn_segment(*segment), Ok(()));
                        }
                        let mut limits = [children, endpoints, notifications, TABLE, 0, loaded, 33];
                        limits[4] = committed;
                        let staged = (limits, 4 + pages, [slot, other], Vec::new());
                        model.members[index].staged = staged;
                    }
                    begun
                }
                3 => {
                    let granted = fixture.grants([source, 7, slot]).is_ok();
                    if granted {
                        model.members[index].staged.3.push((slot, object));
                    }
                    granted
                }
                4 => fixture.aborts().is_ok(),
                5 => {
                    let creator = thread_of(caller);
                    let own = fixture.ledger.admitted().0[creator.slot as usize].2;
                    let call = Call {
                        creator,
                        classes: 0,
                        amounts: [0, 0, own.background.div_ceil(2)],
                        ..COMMIT
                    };
                    let committed = fixture.commits(call);
                    if committed == Ok(None) {
                        let staged = std::mem::take(&mut model.members[index].staged);
                        let (limits, loaded, slots, grants) = staged;
                        let process = ObjectRef {
                            slot: model.members.len() as u32 - 1,
                            ..CHILD
                        };
                        for one in [0, 1, 2, 4, 5] {
                            model.members[index].limits[one] -= limits[one];
                        }
                        model.members.push(Member {
                            process,
                            creator: Some(caller),
                            limits,
                            loaded,
                            staged: Staged::default(),
                        });
                        let handles = slots.map(handle);
                        for (one, object) in [process, thread_of(process)].into_iter().enumerate() {
                            model.held.push((caller, handles[one], object));
                            model.held.push((process, at(one as u64), object));
                        }
                        let grants = grants.into_iter();
                        let grants = grants.map(|(slot, object)| (process, at(slot), object));
                        model.held.extend(grants);
                        grandchildren += (caller != root) as u32;
                        model.check(&fixture.state(), &start);
                        assert_eq!(fixture.completes(), handles);
                    }
                    assert!(!matches!(committed, Ok(Some(_))));
                    committed.is_ok()
                }
                6 => {
                    let copied = fixture.table(|tables, objects, buffer| {
                        tables.copy(objects, buffer, caller, Handle(source), slot)
                    });
                    if copied.is_ok() {
                        model.held.push((caller, handle(slot), object));
                    }
                    copied.is_ok()
                }
                // A process keeps the two capabilities that its calls name.
                _ if source & 0xffff < 2 => continue,
                _ => {
                    assert_eq!(fixture.close(source), Ok(()));
                    model
                        .held
                        .retain(|held| (held.0, held.1) != (caller, source));
                    // The last capability of an endpoint or a notification ends it.
                    let named = model.held.iter().any(|held| held.2 == object);
                    model.objects.retain(|made| named || made.1 != object);
                    true
                }
            };
            let after = fixture.state();
            if !passed {
                assert_eq!(after, before, "{act}");
            }
            model.check(&after, &start);
            outcomes[act][passed as usize] += 1;
            before = after;
        }
    }
    let both = |act: &[u32; 2]| act[0] > 0 && act[1] > 0;
    assert!(outcomes[..7].iter().all(both), "{outcomes:?}");
    assert!(grandchildren > 9, "{grandchildren}");
}
