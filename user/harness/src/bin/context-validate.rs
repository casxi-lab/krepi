//! The root program of the test image of the refused contexts: the
//! supervisor runs three processes of the program in turn, whose saved
//! contexts the image changes so that `validate` refuses them, and checks
//! the fault record of each, then a fourth, the control, whose context the
//! image leaves.
//!
//! Feature: krepi.kernel.context
//!
//! Each process runs the program with its role in `x0`. The supervisor,
//! role 0, runs the roles 1 to 4 in order with `RUN`, which returns the
//! fault record of the process of the role when it has ended: its cause
//! value in `x0`, 0 when the process ended without a fault record, its
//! exception class in `x1` and its address in `x2`, each [`NONE`] when the
//! record holds none. It reports `fault-records`, which holds when each
//! record of the roles 1 to 3 is that of a refused context, the cause
//! `Other`, 9, with no exception class and no address, and the control,
//! role 4, ended with none, and ends the case. A process of the roles 1 to
//! 4 makes the call `REFUSE`, after which the image changes the saved
//! context of the roles 1 to 3, and then the call `EXIT`, which only a
//! return to it after `REFUSE` reaches, that of the control. On the host it
//! is an empty program.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod refused {
    use core::arch::asm;
    use krepi_harness::{EXIT, NONE, REFUSE, RUN, VERSION, call, check, finish};

    /// The roles of the processes whose saved contexts the image changes,
    /// one for each rule of `validate` that a saved context can break.
    const ROLES: [u64; 3] = [1, 2, 3];
    /// The role of the control, whose saved context the image leaves.
    const CONTROL: u64 = 4;
    /// The cause value of `Other` in the table of user faults of the
    /// address-space contract.
    const OTHER: u64 = 9;

    /// The call `RUN` of `role`: the fault record of its process, which the
    /// kernel writes into `x0` to `x2`, with `x3` to `x5` 0.
    fn run(role: u64) -> [u64; 3] {
        let (cause, class, address): (u64, u64, u64);
        // SAFETY: the call passes its values in registers and changes no
        // memory of the program; the kernel returns after the `SVC` with
        // every register as the call left it but `x0` to `x5`.
        unsafe {
            asm!(
                "svc #0",
                inlateout("x0") role => cause,
                lateout("x1") class,
                lateout("x2") address,
                lateout("x3") _,
                lateout("x4") _,
                lateout("x5") _,
                in("x7") VERSION,
                in("x8") RUN,
                options(nostack),
            );
        }
        [cause, class, address]
    }

    /// The supervisor, role 0.
    fn supervisor() -> ! {
        let mut held = [false; 10];
        for (index, role) in ROLES.into_iter().enumerate() {
            let [cause, class, address] = run(role);
            held[3 * index] = cause == OTHER;
            held[3 * index + 1] = class == NONE;
            held[3 * index + 2] = address == NONE;
        }
        held[9] = run(CONTROL) == [0, NONE, NONE];
        check("fault-records", &held);
        finish()
    }

    /// The program's entry, which `_start` calls with the OR of `x0` to
    /// `x30`, the role, the stack pointer and `NZCV`.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(role: u64, _: u64, _: u64) -> ! {
        if role == 0 {
            supervisor()
        }
        call(REFUSE, 0, 0);
        // Only a return that restored the changed context reaches this call.
        call(EXIT, 0, 0);
        panic!("refused process ran")
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
