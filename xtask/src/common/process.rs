//! The stop signal and the process groups that the proof gate and
//! `cargo xtask check` watch in the same way: each sees the end of a command
//! without collecting it, through [`leader_ended`], and kills its group before
//! collecting it, so that the kill cannot reach a group that took over a freed
//! number.

use std::io;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// How long a caller waits for the processes of a killed group to end.
pub const GROUP_END: Duration = Duration::from_secs(60);

/// The pause between two looks at a command or a group.
pub(crate) const PAUSE: Duration = Duration::from_millis(10);

/// The stop signal that reached the gate or `cargo xtask check`, or 0.
static STOP: AtomicUsize = AtomicUsize::new(0);

/// Restores the default disposition of `SIGCHLD`, which the watch needs, and
/// lets SIGINT and SIGTERM stop the gate, and SIGHUP unless it is ignored, as
/// under `nohup`. Called once, before the gate starts any command, and by
/// `cargo xtask check` before its first step: the signal then sets the flag
/// that [`stop_signal`] reads.
pub fn init() {
    // SAFETY: the default disposition installs no handler and touches no
    // memory of this process.
    unsafe { libc::signal(libc::SIGCHLD, libc::SIG_DFL) };
    // SAFETY: all bits zero is a valid `sigaction`, into which a null new
    // action only reads the disposition of SIGHUP.
    let ignored = unsafe {
        let mut hangup: libc::sigaction = std::mem::zeroed();
        libc::sigaction(libc::SIGHUP, std::ptr::null(), &mut hangup);
        hangup.sa_sigaction == libc::SIG_IGN
    };
    for signal in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP] {
        if signal != libc::SIGHUP || !ignored {
            // The crate refuses only the signals that cannot be caught.
            signal_hook::flag::register_usize(signal, &STOP, signal as usize)
                .expect("SIGINT, SIGTERM and SIGHUP can be caught");
        }
    }
}

/// The stop signal that reached the process since [`init`], if one did.
pub(crate) fn stop_signal() -> Option<i32> {
    let signal = STOP.load(Ordering::SeqCst);
    // Signal numbers are small and positive.
    (signal != 0).then_some(signal as i32)
}

/// Whether the command `leader` has ended, looked at without collecting it.
pub(crate) fn leader_ended(leader: libc::pid_t) -> io::Result<bool> {
    // SAFETY: all bits zero is a valid `siginfo_t`.
    let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
    // SAFETY: `info` is valid and writable for the call. `leader` is an
    // uncollected child of this process, so it names that child alone;
    // `WNOWAIT` leaves it uncollected, and `WNOHANG` returns at once.
    let result = unsafe {
        libc::waitid(
            libc::P_PID,
            leader as libc::id_t,
            &mut info,
            libc::WEXITED | libc::WNOHANG | libc::WNOWAIT,
        )
    };
    if result == -1 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: after a successful `waitid`, `info` holds the zeroes written
    // above or the report of a child, whose process number is set.
    let reported = unsafe { info.si_pid() } != 0;
    // Some systems report a stopped child even though only ended children
    // were asked for.
    Ok(reported
        && matches!(
            info.si_code,
            libc::CLD_EXITED | libc::CLD_KILLED | libc::CLD_DUMPED
        ))
}

/// Kills every process of `group`, whose leader has not been collected.
pub(crate) fn kill_group(group: libc::pid_t) {
    // SAFETY: killpg touches no memory of this process. The uncollected
    // leader keeps the number of `group` from naming a later group. A
    // failure leaves processes behind, which `group_ended` reports.
    unsafe { libc::killpg(group, libc::SIGKILL) };
}

/// Whether `group`, whose leader has been collected, has no process left
/// within [`GROUP_END`].
pub(crate) fn group_ended(group: libc::pid_t) -> bool {
    let deadline = Instant::now() + GROUP_END;
    loop {
        // SAFETY: signal 0 sends nothing and touches no memory of this
        // process; a new group with the number would only be reported as
        // survivors.
        let result = unsafe { libc::kill(-group, 0) };
        if result == -1 && io::Error::last_os_error().raw_os_error() == Some(libc::ESRCH) {
            return true;
        }
        let now = Instant::now();
        if now >= deadline {
            return false;
        }
        std::thread::sleep(PAUSE.min(deadline - now));
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use std::os::unix::process::CommandExt;
    use std::process::{Command, Stdio};

    use super::*;

    /// The variable that makes the process of a test the one that reports
    /// how [`init`] leaves the stop signals.
    const INIT: &str = "KREPI_XTASK_INIT";

    /// Makes `command` start with `disposition` for SIGHUP.
    pub(crate) fn with_hangup(command: &mut Command, disposition: libc::sighandler_t) {
        // SAFETY: between fork and exec the closure calls only `signal`,
        // which is async-signal-safe, and allocates nothing.
        unsafe {
            command.pre_exec(move || {
                libc::signal(libc::SIGHUP, disposition);
                Ok(())
            })
        };
    }

    /// The disposition of `signal` in this process: `SIG_DFL`, `SIG_IGN` or
    /// a handler.
    fn disposition(signal: libc::c_int) -> libc::sighandler_t {
        // SAFETY: all bits zero is a valid `sigaction`, into which a null new
        // action only reads the disposition of `signal`.
        unsafe {
            let mut action: libc::sigaction = std::mem::zeroed();
            libc::sigaction(signal, std::ptr::null(), &mut action);
            action.sa_sigaction
        }
    }

    /// The error number with which signal 0 to the group `group` fails, or
    /// `None` if a process of the group exists.
    pub(crate) fn probe(group: i32) -> Option<i32> {
        // SAFETY: signal 0 sends nothing and touches no memory of this
        // process.
        let result = unsafe { libc::kill(-group, 0) };
        (result == -1).then(|| {
            io::Error::last_os_error()
                .raw_os_error()
                .expect("kill sets an error number")
        })
    }

    #[test]
    fn a_hangup_that_is_ignored_at_the_start_stays_ignored() {
        if let Some(ignored) = std::env::var_os(INIT) {
            // The test executable, started again with SIGHUP ignored or not.
            init();
            let handled = |signal| !matches!(disposition(signal), libc::SIG_DFL | libc::SIG_IGN);
            assert!(handled(libc::SIGINT) && handled(libc::SIGTERM));
            if ignored == "yes" {
                assert_eq!(disposition(libc::SIGHUP), libc::SIG_IGN);
            } else {
                assert!(handled(libc::SIGHUP));
            }
            return;
        }
        let (_, tests) = module_path!()
            .split_once("::")
            .expect("a module path below the crate");
        let name = format!("{tests}::a_hangup_that_is_ignored_at_the_start_stays_ignored");
        for (ignored, disposition) in [("no", libc::SIG_DFL), ("yes", libc::SIG_IGN)] {
            let mut command = Command::new(std::env::current_exe().expect("the test executable"));
            command
                .args([name.as_str(), "--exact", "--test-threads=1"])
                .env(INIT, ignored)
                .stdin(Stdio::null());
            with_hangup(&mut command, disposition);
            let output = command.output().expect("run the test executable");
            let said = String::from_utf8_lossy(&output.stdout);
            assert!(output.status.success(), "{ignored}: {said}");
            assert!(said.contains("test result: ok. 1 passed"), "{said}");
        }
    }
}
