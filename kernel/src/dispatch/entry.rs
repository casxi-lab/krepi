//! The body of a transition: the settlement of the expired waits, the class of
//! the event, and the operation of a system call up to its result.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The current thread is read from the scheduler record after the settlements
//! and before the operation, since `yield` and a call that blocks end its
//! dispatch. The result goes to the thread that was read. An operation that ends its
//! caller, and a user fault, write none. An operation that gives plans keeps its
//! dispatch, so the thread is read again after each of them.

use super::operations::{self, Ending, Staged};
use super::{
    CODES, Call, Cpu, Event, Giver, Lent, Pending, Status, TablePlan, Transition, compose_return,
    finish, messages, revocation, succeeded, syscall, window,
};
use crate::address_space::{self, Exception};
use crate::capabilities::{Handle, Rights, Tables};
use crate::context::{Bounds, Context};
use crate::creation::{self, Process, Segments, Step};
use crate::ipc::{self, SettleOutcome, SettleResult};
use crate::ledger::Amounts;
use crate::objects::{FaultPoint, ObjectKind, ObjectRef, ObjectTable};
use crate::scheduler::{self, RunQueues};
use crate::vm;
use crate::waits::{
    self, Expiry, Outcome, Party, SignalTarget, VALUES, WaitCopies, WaitKind, Waits,
};
use crate::{CallTables, KernelRoot, SlotTables, THREADS, lifecycle, memory_of, names, process_of};

/// What an event asks for.
enum Caught {
    /// The halt.
    Halt,
    /// Nothing but the return.
    Interrupt,
    /// The system call of the current thread, or the status that refuses it.
    Call(Party, Result<Call, Status>),
    /// The end of the process of the current thread for its user fault.
    Fault(Party, lifecycle::FaultRecord),
}

/// The body of [`super::entry()`], with the fault-injection point `point` of the
/// write set of the operation.
pub(super) fn transition<'r, 's>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    lent: Lent<'s>,
    event: Event,
    now: u64,
    point: FaultPoint,
) -> Transition<'r, 's> {
    let bounds = match window() {
        Ok(bounds) => bounds,
        Err(_) => return Transition::Halt,
    };
    let settled = settle_expired(
        &mut root.objects,
        &mut root.capabilities,
        &mut root.slots.contexts,
        root.calls,
        cpu,
        &bounds,
        now,
    );
    if !settled {
        return Transition::Halt;
    }
    let (caller, call) = match caught(cpu.queues, root.slots, event) {
        Caught::Halt => return Transition::Halt,
        Caught::Interrupt => return compose_return(root, cpu, now),
        Caught::Call(caller, call) => (caller, call),
        Caught::Fault(caller, record) => {
            let step = lifecycle::fault(
                root,
                cpu.ledger,
                cpu.queues,
                cpu.buffers,
                &mut cpu.working.ipc,
                &mut cpu.working.waits,
                &bounds,
                &CODES,
                caller.process,
                record,
                now,
            );
            return process_stepped(root, cpu, &bounds, caller, caller.process, step, now);
        }
    };
    let process = caller.process;
    // The process that the acknowledgement of a plan of the module `lifecycle` takes.
    let mut target = process;
    let (objects, buffer) = (&mut root.objects, &mut cpu.buffers.buffer);
    // What an operation on private memory takes beside the two.
    let (slots, rows, count) = (&mut *root.slots, &mut *root.rows, root.vm_regions);
    let (segments, tables, slot) = (lent.segments, root.tables, process.slot);
    let (pool, cap, audit) = (&mut root.pool, root.vm_page_cap, &mut cpu.buffers.audit);
    // What one on messages and waits takes.
    let (calls, thread) = (&mut *root.calls, caller.thread);
    let party = ipc::Party { thread, process };
    let staged = match call {
        Err(status) => Staged::Closed(Ending::Failure(status)),
        Ok(Call::Yield) => {
            let yielded = scheduler::yield_now(cpu.queues, cpu.ledger, objects, buffer, now);
            operations::yielded(yielded)
        }
        Ok(Call::Sleep { deadline }) => {
            operations::sleep(objects, &calls.waits, cpu, caller, deadline, now)
        }
        Ok(Call::Copy { source, slot }) => {
            let source = Handle(source);
            let copied = (root.capabilities).copy(objects, buffer, process, source, slot);
            operations::placed(copied)
        }
        Ok(Call::Derive {
            source,
            rights,
            slot,
            badge,
        }) => {
            let (tables, source) = (&mut root.capabilities, Handle(source));
            let derived = tables.derive(objects, buffer, process, source, rights, slot, badge);
            operations::placed(derived)
        }
        Ok(Call::Close { handle }) => {
            let (tables, handle) = (&mut root.capabilities, Handle(handle));
            let closed = messages::close(objects, tables, calls, cpu, process, handle, now);
            Staged::Open(closed)
        }
        Ok(Call::Revoke { handle }) => {
            let (tables, waits) = (&mut root.capabilities, &calls.waits);
            let (processes, pool, handle) = (&slots.processes, root.first_pool, Handle(handle));
            Staged::Open(revocation::revoke(
                objects, tables, processes, waits, cpu, pool, process, handle, now,
            ))
        }
        Ok(Call::CreateEndpoint {
            create,
            thread,
            slot,
        }) => {
            let (create, thread) = (Handle(create), Handle(thread));
            let copies = &mut cpu.working.ipc;
            operations::created(creation::create_endpoint(
                root, copies, buffer, process, create, thread, slot,
            ))
        }
        Ok(Call::CreateNotification { create, slot }) => {
            let create = Handle(create);
            operations::created(creation::create_notification(
                root, buffer, process, create, slot,
            ))
        }
        Ok(Call::SpawnBegin {
            create,
            slots_and_masks,
            page_shares,
            object_shares,
            image,
        }) => operations::spawned(creation::spawn_begin(
            root,
            cpu.buffers,
            lent.images,
            process,
            Handle(create),
            slots_and_masks,
            page_shares,
            object_shares,
            image,
        )),
        Ok(Call::SpawnSegment {
            offset,
            file_bytes,
            address,
            memory_bytes,
            flags,
        }) => operations::spawned(creation::spawn_segment(
            root,
            cpu.buffers,
            process,
            offset,
            file_bytes,
            address,
            memory_bytes,
            flags,
        )),
        Ok(Call::SpawnGrant {
            source,
            rights,
            slot,
        }) => {
            let source = Handle(source);
            operations::spawned(creation::spawn_grant(
                root,
                cpu.buffers,
                process,
                source,
                rights,
                slot,
            ))
        }
        Ok(Call::SpawnCommit {
            create,
            entry,
            class_and_ceiling,
            amount_control,
            amount_interactive,
            amount_background,
        }) => {
            let amounts = Amounts {
                control: amount_control,
                interactive: amount_interactive,
                background: amount_background,
            };
            operations::committed(creation::spawn_commit(
                root,
                cpu.ledger,
                cpu.queues,
                cpu.buffers,
                segments,
                lent.images,
                process,
                caller.thread,
                Handle(create),
                entry,
                class_and_ceiling,
                amounts,
                now,
            ))
        }
        Ok(Call::SpawnAbort) => {
            operations::spawned(creation::spawn_abort(root, cpu.buffers, process))
        }
        Ok(Call::Call {
            endpoint,
            word0,
            word1,
            deadline,
            source,
            rights_and_mode,
        }) => {
            let (ipc, waits, tables) = (&calls.ipc, &calls.waits, &mut root.capabilities);
            let (copies, w_copies) = (&mut cpu.working.ipc, &mut cpu.working.waits);
            let (queues, ledger, right) = (&mut *cpu.queues, &mut *cpu.ledger, Rights::SEND);
            let served = messages::served(
                objects, tables, slots, ipc, copies, process, endpoint, right,
            );
            let message = [word0, word1];
            let transfer = messages::transfer_of(source, rights_and_mode);
            operations::returned(ipc::call(
                ipc, copies, waits, w_copies, tables, queues, ledger, objects, buffer, party,
                endpoint, message, deadline, transfer, served, now,
            ))
        }
        Ok(Call::Receive {
            endpoint,
            deadline,
            reply_slot,
            transfer_slot,
        }) => {
            let (ipc, waits, tables) = (&mut calls.ipc, &mut calls.waits, &mut root.capabilities);
            let (copies, w_copies) = (&mut cpu.working.ipc, &mut cpu.working.waits);
            let (queues, ledger, right) = (&mut *cpu.queues, &mut *cpu.ledger, Rights::RECEIVE);
            let served = messages::served(
                objects, tables, slots, ipc, copies, process, endpoint, right,
            );
            let (contexts, bounds, reply, transfer) =
                (&mut slots.contexts, &bounds, reply_slot, transfer_slot);
            operations::returned(ipc::receive(
                ipc, copies, waits, w_copies, tables, queues, ledger, objects, buffer, audit,
                contexts, bounds, &CODES, party, endpoint, deadline, reply, transfer, served, now,
            ))
        }
        Ok(Call::Reply {
            reply,
            word0,
            word1,
        }) => {
            let (ipc, waits, tables) = (&calls.ipc, &calls.waits, &mut root.capabilities);
            let (copies, w_copies) = (&mut cpu.working.ipc, &mut cpu.working.waits);
            let (queues, ledger, message) = (&mut *cpu.queues, &mut *cpu.ledger, [word0, word1]);
            operations::returned(ipc::reply(
                ipc, copies, waits, w_copies, tables, queues, ledger, objects, buffer, party,
                reply, message, now,
            ))
        }
        Ok(Call::Signal { notification, bits }) => {
            let (waits, tables, copies) =
                (&calls.waits, &root.capabilities, &mut cpu.working.waits);
            let target = SignalTarget::Handle(caller, notification);
            let given = waits::signal(waits, copies, tables, objects, buffer, target, bits);
            Staged::Open(match operations::woken(objects, cpu, given, now) {
                Ok(()) => Ok(Ending::Success([0; VALUES])),
                Err(status) => Err(status),
            })
        }
        Ok(Call::Wait {
            notification,
            deadline,
        }) => {
            let (waits, tables, copies) =
                (&calls.waits, &root.capabilities, &mut cpu.working.waits);
            let handle = notification;
            let waited = waits::wait(
                waits, copies, tables, objects, buffer, caller, handle, deadline, now,
            );
            Staged::Open(operations::waited(objects, cpu, waited, now))
        }
        Ok(Call::WaitSetAdd { position, source }) => {
            let tables = &root.capabilities;
            Staged::Open(messages::wait_set_add(
                objects, tables, calls, cpu, caller, position, source,
            ))
        }
        Ok(Call::WaitSetRemove { position }) => {
            let (waits, copies) = (&calls.waits, &mut cpu.working.waits);
            Staged::Open(operations::registered(waits::wait_set_remove(
                waits, copies, objects, buffer, caller, position,
            )))
        }
        Ok(Call::WaitSetWait { deadline }) => {
            let tables = &root.capabilities;
            Staged::Open(messages::wait_set_wait(
                objects, tables, calls, cpu, caller, deadline, now,
            ))
        }
        Ok(Call::Reserve { address, pages }) => {
            match memory_of(slots, rows, count, segments, tables, slot) {
                Some(memory) => operations::reserved(vm::reserve(
                    objects,
                    memory.regions,
                    memory.rows,
                    buffer,
                    audit,
                    process,
                    address,
                    pages,
                )),
                None => Staged::Halt,
            }
        }
        Ok(Call::Commit { address, pages }) => {
            match memory_of(slots, rows, count, segments, tables, slot) {
                Some(memory) => operations::begun(vm::commit(
                    objects,
                    memory.regions,
                    memory.rows,
                    memory.tables,
                    memory.base,
                    memory.bits,
                    pool,
                    cap,
                    buffer,
                    audit,
                    process,
                    address,
                    pages,
                )),
                None => Staged::Halt,
            }
        }
        Ok(Call::Decommit { address, pages }) => {
            match memory_of(slots, rows, count, segments, tables, slot) {
                Some(memory) => operations::begun(vm::decommit(
                    objects,
                    memory.regions,
                    memory.rows,
                    memory.tables,
                    memory.base,
                    memory.bits,
                    buffer,
                    audit,
                    process,
                    address,
                    pages,
                )),
                None => Staged::Halt,
            }
        }
        Ok(Call::Mprotect {
            address,
            pages,
            protection,
        }) => match memory_of(slots, rows, count, segments, tables, slot) {
            Some(memory) => operations::begun(vm::mprotect(
                objects,
                memory.regions,
                memory.rows,
                memory.tables,
                memory.base,
                memory.bits,
                buffer,
                audit,
                process,
                address,
                pages,
                protection,
            )),
            None => Staged::Halt,
        },
        Ok(Call::Release { address }) => {
            match memory_of(slots, rows, count, segments, tables, slot) {
                Some(memory) => operations::begun(vm::release(
                    objects,
                    memory.regions,
                    memory.rows,
                    memory.tables,
                    memory.base,
                    memory.bits,
                    buffer,
                    audit,
                    process,
                    address,
                )),
                None => Staged::Halt,
            }
        }
        Ok(Call::Exit { code }) => operations::left(lifecycle::exit(
            root,
            cpu.ledger,
            cpu.queues,
            cpu.buffers,
            &mut cpu.working.ipc,
            &mut cpu.working.waits,
            &bounds,
            &CODES,
            caller,
            code,
            now,
        )),
        Ok(Call::Kill { process: handle }) => {
            let handle = Handle(handle);
            target = target_of(objects, &root.capabilities, process, handle);
            operations::left(lifecycle::kill(
                root,
                cpu.ledger,
                cpu.queues,
                cpu.buffers,
                &mut cpu.working.ipc,
                &mut cpu.working.waits,
                &bounds,
                &CODES,
                segments,
                caller,
                handle,
                now,
            ))
        }
        Ok(Call::Query {
            process: handle,
            selector,
        }) => {
            let (ledger, handle) = (&*cpu.ledger, Handle(handle));
            operations::answered(lifecycle::query(root, ledger, caller, handle, selector))
        }
        Ok(Call::Reap { process: handle }) => operations::settled_process(lifecycle::reap(
            root,
            cpu.ledger,
            cpu.queues,
            cpu.buffers,
            &mut cpu.working.ipc,
            &mut cpu.working.waits,
            &bounds,
            &CODES,
            caller,
            Handle(handle),
            now,
        )),
        Ok(Call::Watch {
            process: handle,
            notification,
            bits,
        }) => operations::settled_process(lifecycle::watch(
            root,
            cpu.ledger,
            cpu.queues,
            cpu.buffers,
            &mut cpu.working.ipc,
            &mut cpu.working.waits,
            &bounds,
            &CODES,
            caller,
            Handle(handle),
            Handle(notification),
            bits,
            now,
        )),
    };
    match staged {
        Staged::Open(result) => written_back(root, cpu, &bounds, caller, result, now, point),
        Staged::Closed(ending) => ended(root, cpu, &bounds, caller, ending, now),
        Staged::Step(step) => stepped(root, cpu, &bounds, caller, step, now),
        Staged::Memory(step) => memory_stepped(root, cpu, &bounds, caller, step, now),
        Staged::Process(step) => process_stepped(root, cpu, &bounds, caller, target, step, now),
        Staged::Halt => Transition::Halt,
    }
}

/// The process of the handle of a `kill`, for the acknowledgement of a plan, since a step
/// does not name it. This is the lookup of the entry, which writes nothing. When it fails,
/// the process is the caller's own, and the entry gives the error.
fn target_of(
    objects: &mut ObjectTable<'_>,
    tables: &Tables,
    caller: ObjectRef,
    process: Handle,
) -> ObjectRef {
    let (kind, rights) = (ObjectKind::Process, Rights::CONTROL);
    match tables.lookup(objects, caller, process, kind, rights) {
        Ok(found) => found.object,
        Err(_) => caller,
    }
}

/// The end of the call of the thread `caller`, whose operation gave `result` and has its
/// write set in progress: the end of the write set, after the mark of a revocation the
/// settlement of the waits that it ends, and the return. These are one function so that
/// no path of [`transition`] takes the object table by `&mut` in more than four calls
/// (`docs/conventions/provable-subset.md`).
fn written_back<'r>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    caller: Party,
    result: Result<Ending, Status>,
    now: u64,
    point: FaultPoint,
) -> Transition<'r, 'static> {
    let (objects, tables) = (&mut root.objects, &mut root.capabilities);
    let (contexts, calls) = (&mut root.slots.contexts, &mut *root.calls);
    let ending = operations::end(objects, tables, contexts, calls, cpu, bounds, result, point);
    let settled = match ending {
        Ending::Marked(target) => {
            revocation::settle(objects, tables, contexts, calls, cpu, bounds, target, now)
        }
        _ => true,
    };
    if settled {
        ended(root, cpu, bounds, caller, ending, now)
    } else {
        Transition::Halt
    }
}

/// The body of [`super::resume`] with the storage of the lower tables. The current
/// thread, which gets the result, has to be the thread of the pending value, and the
/// acknowledgement of the component of that value refuses the others without a plan in
/// flight.
pub(super) fn resume<'r, 's>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    segments: Segments<'s>,
    pending: Pending,
) -> Transition<'r, 's> {
    let bounds = match window() {
        Ok(bounds) => bounds,
        Err(_) => return Transition::Halt,
    };
    let caller = match current(cpu.queues, &root.slots.processes) {
        Some(caller) => caller,
        None => return Transition::Halt,
    };
    if !names(Some(caller.thread), pending.thread) {
        return Transition::Halt;
    }
    let reference = pending.process;
    match pending.giver {
        Giver::Creation => {
            match creation::acknowledge(root, cpu.buffers, segments, Process { reference }) {
                Ok(step) => stepped(root, cpu, &bounds, caller, step, pending.now),
                Err(_) => Transition::Halt,
            }
        }
        Giver::Memory => {
            let (slots, rows, count) = (&mut *root.slots, &mut *root.rows, root.vm_regions);
            let (tables, slot) = (root.tables, reference.slot);
            match memory_of(slots, rows, count, segments, tables, slot) {
                Some(memory) => match vm::acknowledge(
                    &mut root.objects,
                    memory.regions,
                    memory.rows,
                    memory.tables,
                    memory.base,
                    memory.bits,
                    &mut root.pool,
                    &mut cpu.buffers.buffer,
                    &mut cpu.buffers.audit,
                    reference,
                ) {
                    Ok(step) => memory_stepped(root, cpu, &bounds, caller, step, pending.now),
                    Err(_) => Transition::Halt,
                },
                None => Transition::Halt,
            }
        }
        Giver::Lifecycle => match lifecycle::acknowledge(root, cpu.buffers, segments, reference) {
            Ok(step) => process_stepped(root, cpu, &bounds, caller, reference, step, pending.now),
            Err(_) => Transition::Halt,
        },
    }
}

/// What a step of the commit of the thread `caller` makes of the transition that
/// began at `now`: its plan, with a pending value of the caller and its process;
/// after the last plan, the return, with the two handles as the result of the call;
/// and the halt for a failure after the first write-back, and for the end of the
/// boot of a root, which no commit gives.
pub(super) fn stepped<'r, 's>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    caller: Party,
    step: Step<'s>,
    now: u64,
) -> Transition<'r, 's> {
    let pending = Pending {
        thread: caller.thread,
        process: caller.process,
        now,
        giver: Giver::Creation,
    };
    match step {
        Step::CloneKernel(plan, slot) => Transition::Write(TablePlan::Clone(plan), slot, pending),
        Step::MapPage(plan, slot) => Transition::Write(TablePlan::Page(plan), slot, pending),
        Step::CopyFrame(plan) => Transition::Frame(plan, pending),
        Step::Created(handles) => {
            let ending = Ending::Success([handles[0].0, handles[1].0, 0, 0, 0]);
            ended(root, cpu, bounds, caller, ending, now)
        }
        Step::Complete | Step::Failed(_) => Transition::Halt,
    }
}

/// What a step of an operation of the module `vm` in the call of the thread `caller`
/// makes of the transition that began at `now`: its plan, with a pending value for that
/// module; for `Again` the call made again; for `Done` success without a result; and the
/// halt for a failure after the write-back. An error from before the write-back is no
/// step but the status of the call.
pub(super) fn memory_stepped<'r>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    caller: Party,
    step: vm::Step,
    now: u64,
) -> Transition<'r, 'static> {
    let process = caller.process;
    let pending = Pending {
        thread: caller.thread,
        process,
        now,
        giver: Giver::Memory,
    };
    match step {
        vm::Step::Write(plan) => Transition::Write(TablePlan::Page(plan), process.slot, pending),
        vm::Step::Frame(plan) => Transition::Frame(plan, pending),
        vm::Step::Again => ended(root, cpu, bounds, caller, Ending::Again, now),
        vm::Step::Done => {
            let ending = Ending::Success([0; VALUES]);
            ended(root, cpu, bounds, caller, ending, now)
        }
        vm::Step::Failed(_) => Transition::Halt,
    }
}

/// What a step of the end of a process makes of the transition that began at `now`, in
/// the call of the thread `caller` or after its user fault: its plan, with a pending
/// value of the caller and of `target`, the target of a `kill`; for `Again` the call made
/// again; for `Done` success without a result; for `NoReturn` no result and the return of
/// another thread; and the halt for the end of the root and for an error that no contract
/// allows.
pub(super) fn process_stepped<'r>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    caller: Party,
    target: ObjectRef,
    step: lifecycle::Step,
    now: u64,
) -> Transition<'r, 'static> {
    let pending = Pending {
        thread: caller.thread,
        process: target,
        now,
        giver: Giver::Lifecycle,
    };
    match step {
        lifecycle::Step::Release(plan) => Transition::Release(plan, pending),
        lifecycle::Step::Reset(plan, slot) => {
            Transition::Write(TablePlan::Reset(plan), slot, pending)
        }
        lifecycle::Step::Zero(plan) => Transition::Frame(plan, pending),
        lifecycle::Step::Again => ended(root, cpu, bounds, caller, Ending::Again, now),
        lifecycle::Step::Done => {
            let ending = Ending::Success([0; VALUES]);
            ended(root, cpu, bounds, caller, ending, now)
        }
        // The end of the process has taken the thread out of scheduling. With a dispatch it
        // would return to EL0 all the same.
        lifecycle::Step::NoReturn => match scheduler::running(cpu.queues) {
            Some(_) => Transition::Halt,
            None => ended(root, cpu, bounds, caller, Ending::NoReturn, now),
        },
        lifecycle::Step::Halt | lifecycle::Step::Failed(_) => Transition::Halt,
    }
}

/// The end of the call of the thread `caller`: its result in the saved context, and
/// the return.
fn ended<'r>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    caller: Party,
    ending: Ending,
    now: u64,
) -> Transition<'r, 'static> {
    let context = &mut root.slots.contexts[caller.thread.slot as usize];
    operations::write(context, bounds, ending);
    compose_return(root, cpu, now)
}

/// What the event asks for. An exception needs a current thread with a process:
/// without one, and at a vector that takes no entry from EL0, it is the halt. A user
/// fault, every class but `Svc` and `Irq`, asks for the end of the process. An interrupt
/// needs no rule: the return compares the time with the deadline of the dispatch.
fn caught(queues: &RunQueues, slots: &SlotTables, event: Event) -> Caught {
    let (vector, esr, far) = match event {
        Event::Exception {
            vector, esr, far, ..
        } => (vector, esr, far),
        Event::Pending { .. } | Event::Wake { .. } => return Caught::Interrupt,
    };
    let caller = match current(queues, &slots.processes) {
        Some(caller) => caller,
        None => return Caught::Halt,
    };
    match address_space::classify(vector, esr) {
        Some((Exception::Irq, _)) => Caught::Interrupt,
        Some((Exception::Svc, _)) => {
            let registers = registers(&slots.contexts[caller.thread.slot as usize]);
            // The immediate is the low 16 bits of the syndrome of an `SVC`.
            Caught::Call(caller, syscall((esr & 0xffff) as u16, &registers))
        }
        Some((exception, Some(cause))) => {
            Caught::Fault(caller, lifecycle::fault_record(exception, cause, esr, far))
        }
        // Each of the other classes has a cause.
        Some((_, None)) | None => Caught::Halt,
    }
}

/// The current thread with its process, or none without a dispatch or without a
/// process.
pub(super) fn current(
    queues: &RunQueues,
    processes: &[Option<ObjectRef>; THREADS],
) -> Option<Party> {
    let thread = match scheduler::running(queues) {
        Some(running) => running.thread,
        None => return None,
    };
    match process_of(processes, thread) {
        Some(process) => Some(Party { thread, process }),
        None => None,
    }
}

/// The registers `x0` to `x8` of a call, as the entry from EL0 saved them.
fn registers(context: &Context) -> [u64; 9] {
    let x = &context.x;
    [x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8]]
}

/// Settles every wait whose deadline is not later than `now`, in the order of
/// the deadline table and each in a write set of its own, and gives whether
/// every settlement passed. A thread has at most one wait, and a settlement that
/// passes ends one, so one for each thread slot leaves none.
fn settle_expired(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    contexts: &mut [Context; THREADS],
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    now: u64,
) -> bool {
    let mut settled = 0;
    while settled < THREADS {
        let expiry = match expired(&calls.waits, &cpu.working.waits, now) {
            Some(expiry) => expiry,
            None => return true,
        };
        let ended = match expiry.kind {
            WaitKind::Call | WaitKind::Receive => {
                let (thread, outcome) = (expiry.thread, SettleOutcome::Timeout);
                end_call(objects, calls, cpu, thread, outcome, now)
            }
            WaitKind::Sleep => {
                let outcome = Outcome::Success([0; VALUES]);
                end_wait(objects, &calls.waits, cpu, expiry, outcome, now)
            }
            WaitKind::Notification | WaitKind::WaitSet => {
                end_wait(objects, &calls.waits, cpu, expiry, Outcome::Timeout, now)
            }
            // A thread without a wait is not in the deadline table.
            WaitKind::None => false,
        };
        let point = FaultPoint::NONE;
        let written = finish(objects, tables, contexts, calls, cpu, bounds, ended, point);
        if !ended || !succeeded(&written) {
            return false;
        }
        settled += 1;
    }
    true
}

/// The first wait of the deadline table when its deadline is not later than
/// `now`.
fn expired(waits: &Waits, copies: &WaitCopies, now: u64) -> Option<Expiry> {
    match waits::first_deadline(waits, copies) {
        Some(expiry) => {
            if expiry.deadline <= now {
                Some(expiry)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The end of a wait of the module `waits` with `outcome`, on the copies, and
/// the readiness of its thread: whether both passed. A wait that has ended
/// already, which the deadline table does not hold, would stay in it, so it
/// counts as a failure.
fn end_wait(
    objects: &mut ObjectTable<'_>,
    waits: &Waits,
    cpu: &mut Cpu<'_>,
    expiry: Expiry,
    outcome: Outcome,
    now: u64,
) -> bool {
    let (copies, buffer) = (&mut cpu.working.waits, &mut cpu.buffers.buffer);
    let (thread, generation) = (expiry.thread, expiry.generation);
    match waits::complete(waits, copies, objects, buffer, thread, generation, outcome) {
        Ok(Some(thread)) => {
            let queued = scheduler::enqueue(cpu.queues, cpu.ledger, objects, buffer, thread, now);
            succeeded(&queued)
        }
        Ok(None) | Err(_) => false,
    }
}

/// The end of a call or of a receive, on the copies: with a timeout, which makes its
/// thread ready itself, or with a revocation, which pauses it. It gives whether it
/// passed. A thread without such a wait counts as a failure, as in [`end_wait`].
pub(super) fn end_call(
    objects: &mut ObjectTable<'_>,
    calls: &CallTables,
    cpu: &mut Cpu<'_>,
    thread: ObjectRef,
    outcome: SettleOutcome,
    now: u64,
) -> bool {
    let settled = ipc::settle(
        &calls.ipc,
        &mut cpu.working.ipc,
        &calls.waits,
        &mut cpu.working.waits,
        cpu.queues,
        cpu.ledger,
        objects,
        &mut cpu.buffers.buffer,
        thread,
        outcome,
        now,
    );
    match settled {
        Ok(SettleResult::Settled) => true,
        Ok(SettleResult::None) | Err(_) => false,
    }
}
