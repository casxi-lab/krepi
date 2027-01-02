//! What the boot of the root makes: the state after it, field by field, and
//! its charges, its limits, its two capabilities and its admission.
//!
//! Feature: krepi.kernel.root

use super::*;
use crate::capabilities::{CapabilityError, Handle, Rights};
use crate::vm::check_config;

/// The record of the root process of the reference.
fn record(fixture: &Fixture, root: ObjectRef) -> QuotaRecord {
    let slot = fixture.root.objects.resolve(root, ObjectKind::Process);
    slot.expect("the root").record
}

/// The boot takes the reserved slots of the two pools and ASID 1, changes what
/// the contract states and nothing else, and gives the copy of the lower
/// kernel set as its first plan, which gives the segment of the root, and no
/// other, the table record of that set. Whatever the VM heads and the lifecycle
/// records were, those of the root are new then, and those of another slot are as
/// before.
#[test]
fn ex1_the_boot_makes_the_root_and_changes_nothing_else() {
    let mut fixture = Fixture::new();
    for slot in [0, 3] {
        fixture.root.slots.regions[slot] = used_head();
        states::fill(&mut fixture.root.slots.records, slot as u32);
    }
    let before = fixture.state();
    match fixture.boot() {
        Ok((process, Step::CloneKernel(_, 3))) => assert_eq!(process.parts(), (1, 3, 1)),
        Ok(_) => panic!("another step"),
        Err(error) => panic!("{error:?}"),
    }
    let mut expected = with_root(&before);
    assert_eq!(before.tables, [(3, tables().snapshot().1); 4]);
    expected.tables[3].0 = 1;
    assert_eq!(fixture.state(), expected);
    fixture.settled();
}

/// The pages of both RW segments and of the stack count as private pages of
/// loaded images of the ordinary class; the page of the boot information,
/// which the private allocation holds as well, does not.
#[test]
fn the_page_of_the_boot_information_is_not_charged() {
    let fixture = Fixture::booted();
    let used = record(&fixture, ROOT).usage(QuotaItem::LoadedPages);
    assert_eq!((used.ordinary, used.control), (2 + 1 + 16, 0));
    assert_eq!(fixture.plan.private_pages(), 1 + 2 + 1 + 16);
}

/// The limits of the root on child processes, endpoints and notifications are
/// what the control reserves leave of the pools, the child processes those of
/// the smaller of the process and the thread pool; the limit on committed
/// pages is an argument, here `root_vm_pages` of the VM part of a record that
/// `check_config` accepts, and that on private pages `root_private_pages` of
/// the limits of loading. Without a reserve the root takes the first slot.
#[test]
fn the_limits_of_the_root_follow_the_capacity_record() {
    for (record_of_boot, vm_part, slot, [children, endpoints, notifications, loaded]) in [
        (
            [4, 8, 8, 8, 1, 16, 1, 1, 1, 0, 0, 0],
            [256, 300, 9, 0],
            3,
            [3, 8, 8, 510],
        ),
        (
            [6, 7, 5, 6, 1, 16, 1, 1, 4, 2, 1, 0],
            [257, 1, 9, 0],
            5,
            [3, 3, 5, 511],
        ),
        (
            [5, 9, 4, 3, 1, 2, 1, 0, 0, 0, 3, 0],
            [u32::MAX, 2, 9, 0],
            0,
            [5, 4, 0, 40],
        ),
    ] {
        let mut fixture = Fixture::of(record_of_boot);
        let fields = record_of_boot.into_iter().chain(vm_part);
        let bytes: Vec<u8> = fields.flat_map(u32::to_le_bytes).collect();
        let config = check_config(&bytes, record_of_boot[0]).expect("a configuration");
        fixture.committed = config.root_vm_pages() as u64;
        fixture.root.limits.root_private_pages = loaded as u32;
        let root = fixture.boots().expect("the root");
        assert_eq!(root.slot, slot);
        let record = record(&fixture, root);
        let limit = |item| record.usage(item).limit;
        assert_eq!(limit(QuotaItem::ChildProcesses), children);
        assert_eq!(limit(QuotaItem::Endpoints), endpoints);
        assert_eq!(limit(QuotaItem::Notifications), notifications);
        assert_eq!(limit(QuotaItem::CommittedPages), vm_part[0] as u64);
        assert_eq!(limit(QuotaItem::LoadedPages), loaded);
    }
}

/// The kernel domain pays for the pair with the control usage of its child
/// processes, and has no limit and no other usage.
#[test]
fn the_kernel_domain_is_charged_for_the_pair_alone() {
    let mut expected = [item(0, 0, 0); 7];
    expected[0].control = 1;
    assert_eq!(Fixture::booted().state().kernel, expected);
}

/// `0@1` is the capability of the root to itself with every right to a
/// process, `1@1` that to its thread with every right to a thread; no other
/// slot of its table holds one.
#[test]
fn ex2_the_two_fixed_handles_name_the_root_and_its_thread() {
    let fixture = Fixture::booted();
    let (tables, objects) = (&fixture.root.capabilities, &fixture.root.objects);
    let found = |slot, kind, rights| {
        let handle = Handle(0x1_0000 + slot);
        let found = tables.lookup(objects, ROOT, handle, kind, Rights(rights));
        found.map(|found| (found.object, found.badge))
    };
    let (process, thread) = (ObjectKind::Process, ObjectKind::Thread);
    assert_eq!(found(PROCESS_SLOT, process, 31), Ok((ROOT, 0)));
    assert_eq!(found(THREAD_SLOT, thread, 15), Ok((THREAD, 0)));
    let beyond = Err(CapabilityError::PermissionDenied);
    assert_eq!(found(PROCESS_SLOT, process, 32), beyond);
    assert_eq!(found(THREAD_SLOT, thread, 16), beyond);
    assert_eq!(
        found(THREAD_SLOT, process, 1),
        Err(CapabilityError::WrongType)
    );
    for slot in 2..16 {
        let empty = Err(CapabilityError::NoCapability);
        assert_eq!(found(slot, process, 1), empty);
    }
}

/// The kernel domain admits the thread of the root in the class control: it
/// gets every holding, with nothing spent from the period of the boot on, and
/// is alone in the run queues, while nothing runs and nothing asks for a new
/// choice.
#[test]
fn the_thread_of_the_root_is_admitted_with_every_holding() {
    let fixture = Fixture::booted();
    let (records, unallocated, root) = fixture.ledger.admitted();
    let (class, ceiling, holdings) = records[THREAD.slot as usize];
    assert_eq!((class, ceiling), (Class::Control, Class::Control));
    let amounts = |held: Amounts| [held.control, held.interactive, held.background];
    assert_eq!(amounts(holdings), [20, 50, 25]);
    assert_eq!((amounts(unallocated), root), ([0; 3], true));
    let account = fixture.ledger.account(THREAD);
    assert_eq!((account.spent, account.remaining), ((0, 2), 20));
    assert_eq!((account.cpu, account.source), (0, None));
    let queue = |class| fixture.queues.ready(class);
    assert_eq!(queue(Class::Control), (std::vec![7], false));
    assert_eq!(queue(Class::Interactive), (Vec::new(), false));
    assert_eq!(queue(Class::Background), (Vec::new(), false));
    let (threads, idle) = fixture.queues.admitted();
    let ready = (THREAD, true, Class::Control, Class::Control, 10);
    assert_eq!((threads, idle), (std::vec![ready], true));
}
