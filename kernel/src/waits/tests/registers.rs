//! The results of a completion in the saved context of its thread.
//!
//! Feature: krepi.kernel.waits

use super::*;
use crate::context::{Bounds, Context};

/// The start of the code range of the contexts.
const CODE: u64 = 0x1000_0000;

/// The start of the stack range of the contexts.
const STACK: u64 = 0x1000_3000;

/// The length of both ranges.
const PAGE: u64 = 0x1000;

/// The bit SSBS of `PSTATE`, which `validate` refuses.
const SSBS: u64 = 1 << 12;

/// A saved context with a value of its own in every general register.
fn saved() -> Context {
    let mut context = Context::new(CODE, STACK + PAGE);
    for (register, value) in context.x.iter_mut().enumerate() {
        *value = register as u64 + 11;
    }
    context
}

/// The fields that a write could change: the general registers, the stack
/// pointer, the return address and the `PSTATE`.
fn fields(context: &Context) -> ([u64; 31], [u64; 3]) {
    (context.x, [context.sp, context.elr, context.spsr])
}

/// The results that the commit of a completion with `outcome` gives, for a wait
/// of `thread` of the kind `kind` whose record has the form `form`.
fn completed(kind: WaitKind, form: Form, outcome: Outcome) -> Completion {
    let mut store = Store::new();
    let (mut bench, [thread], _, [_, waits]) = Bench::notified(&mut store);
    match kind {
        WaitKind::Notification => assert_eq!(bench.wait_on(thread, waits, 12, 0), BLOCKED),
        WaitKind::Sleep => assert_eq!(bench.sleep(thread, 12, 0), BLOCKED),
        WaitKind::WaitSet => {
            let [a, b] = bench.more().map(Some);
            bench.register(thread, [a, b, None, None]);
            assert_eq!(bench.wait_on_set(thread, 12, NOT_CALLED, 0), BLOCKED);
        }
        _ => bench.begin(thread, 12),
    }
    assert_eq!(bench.wait(thread).form, Form::Six);
    bench.force(thread, |wait| wait.form = form);
    let (given, completion) = bench.complete(thread, outcome);
    let wakes = !matches!(outcome, Outcome::Revoked(_, _));
    assert_eq!(given, wakes.then_some(thread));
    assert_eq!(bench.wait(thread).kind, WaitKind::None);
    completion.expect("the results of the wait")
}

/// A completion writes the code of its outcome and its values into the
/// registers of the form of its wait, `x0` to `x5` for every wait of an
/// operation, 0 where the outcome has no value, and no other field. A wait on a
/// notification has its bits as the first value, and a sleep none; one on a wait
/// set has its ready set and its removed set, also when a revocation ends it.
#[test]
fn a_completion_writes_the_registers_of_its_form() {
    let bounds = Bounds::new(CODE, PAGE, STACK, PAGE).expect("the ranges of the tests");
    let values = [1, 2, u64::MAX, 4, 1 << 63];
    let refused = Outcome::Refused(DeliveryError::LoanDepth);
    let (call, waits) = (WaitKind::Call, WaitKind::Notification);
    let cases = [
        (call, Form::Six, Outcome::Success(values), values),
        (call, Form::Six, Outcome::Timeout, [0; 5]),
        (call, Form::Six, Outcome::PeerClosed, [0; 5]),
        (
            call,
            Form::Six,
            Outcome::Revoked(CAPABILITY, NO_POSITION),
            [0; 5],
        ),
        (call, Form::Six, refused, [0; 5]),
        (call, Form::Two, Outcome::Success(values), values),
        (call, Form::Two, Outcome::Timeout, [0; 5]),
        (waits, Form::Six, success(9), [9, 0, 0, 0, 0]),
        (waits, Form::Six, Outcome::Timeout, [0; 5]),
        (WaitKind::Sleep, Form::Six, success(0), [0; 5]),
        (WaitKind::WaitSet, Form::Six, report(5, 2), [5, 2, 0, 0, 0]),
        (WaitKind::WaitSet, Form::Six, Outcome::Timeout, [0; 5]),
        (
            WaitKind::WaitSet,
            Form::Six,
            Outcome::Revoked(CAPABILITY, [false, true, false, false]),
            [0, 2, 0, 0, 0],
        ),
    ];
    for (kind, form, outcome, values) in cases {
        let mut context = saved();
        let mut expected = fields(&context);
        let written = if form == Form::Six { 5 } else { 1 };
        expected.0[0] = 77;
        expected.0[1..=written].copy_from_slice(&values[..written]);
        completed(kind, form, outcome).write(&mut context, &bounds, 77);
        assert_eq!(fields(&context), expected, "{kind:?} {outcome:?}");
    }
}

/// A saved context that `validate` refuses gets no register, and the wait, that
/// of a call, that on a notification or on a wait set or a sleep, has ended with
/// its thread given all the same.
#[test]
fn a_refused_context_gets_no_result_and_its_wait_ends() {
    let bounds = Bounds::new(CODE, PAGE, STACK, PAGE).expect("the ranges of the tests");
    let break_context: [fn(&mut Context); 3] = [
        |context| context.spsr |= SSBS,
        |context| context.sp = STACK + PAGE + 16,
        |context| context.elr = CODE + PAGE,
    ];
    for broken in break_context {
        let mut context = saved();
        broken(&mut context);
        assert!(context.validate(&bounds).is_err());
        let before = fields(&context);
        for (kind, form, outcome) in [
            (WaitKind::Call, Form::Six, Outcome::Success([9; 5])),
            (WaitKind::Call, Form::Two, Outcome::Success([9; 5])),
            (WaitKind::Notification, Form::Six, success(9)),
            (WaitKind::Notification, Form::Six, Outcome::Timeout),
            (WaitKind::Sleep, Form::Six, success(0)),
            (WaitKind::WaitSet, Form::Six, report(3, 0)),
            (WaitKind::WaitSet, Form::Six, Outcome::Timeout),
        ] {
            let results = completed(kind, form, outcome);
            results.write(&mut context, &bounds, 77);
            assert_eq!(fields(&context), before);
        }
    }
}
