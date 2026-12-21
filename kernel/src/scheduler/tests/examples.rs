//! The examples of the scheduler in the feature document
//! `docs/features/kernel/scheduling.md`, one test for each, named after its
//! number.
//!
//! Feature: krepi.kernel.scheduling

use super::*;

/// ex7: the slice, the credit and the end of the period each end a dispatch
/// of A, and a throttled A leaves the CPU idle until the end of the period.
#[test]
fn ex7_a_dispatch_ends_at_its_earliest_limit() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    let a = bench.admit(Class::Control, 13, 0).expect("A");
    bench.runs(0, None, a, 10);
    assert_eq!(bench.preempt(10), Ok(()));
    bench.runs(10, None, a, 13);
    assert_eq!(bench.preempt(13), Ok(()));
    bench.idles(13, None, Some(100));
    bench.runs(197, None, a, 200);
}

/// ex8: an early preemption is refused; the readiness of a control thread
/// sets the reschedule flag, and the preemption puts the background thread
/// back at the head with the rest of its slice.
#[test]
fn ex8_a_woken_control_thread_preempts() {
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, BUDGET, 10);
    let h = bench.admit(Class::Control, 20, 0).expect("H");
    let l = bench.admit(Class::Background, 20, 0).expect("L");
    bench.runs(0, None, h, 10);
    assert_eq!(bench.block(2), Ok(()));
    bench.runs(2, None, l, 12);
    let refused = SchedulerError::InvalidState;
    bench.refuses(refused, &[h, l], 5, |bench| bench.preempt(5));
    assert_eq!(bench.enqueue(h, 7), Ok(()));
    assert!(bench.flag());
    assert_eq!(bench.preempt(7), Ok(()));
    assert_eq!(
        (bench.queue(Class::Background), bench.left(l)),
        ([l.slot].to_vec(), 5)
    );
    bench.runs(7, None, h, 17);
}
