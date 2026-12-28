//! What the commands of xtask share: the type of the command table, the Cargo
//! and the Git that they run, the flags of the containers that they start and
//! the line of libtest that they read.

use std::ffi::OsString;
use std::path::Path;
use std::process;

/// A command of `cargo xtask`, possibly with subcommands of its own.
#[derive(Clone, Copy)]
pub struct Command {
    pub name: &'static str,
    pub about: &'static str,
    pub subcommands: &'static [Command],
}

/// The flags of every container of the formal step and of the gate besides
/// the user, the mount and the working directory.
pub const GATE_FLAGS: &str = "--pull never --init --read-only --tmpfs /tmp --cap-drop ALL \
                              --security-opt no-new-privileges --network none";

/// The start of the line of libtest that the replay passed with: an exact
/// filter that matches no test passes as well.
pub const REPLAYED: &str = "test result: ok. 1 passed; 0 failed";

/// The Cargo that the steps run: `CARGO`, which Cargo sets for the commands it
/// runs, or else `cargo` from the search path.
pub fn cargo() -> OsString {
    std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into())
}

/// Git in the directory `root`, on the repository that holds it, not on the
/// one that the variables of a hook or of `git rebase -x` name. It keeps the
/// configuration of the caller, `GIT_CONFIG_*` included.
pub fn git(root: &Path) -> process::Command {
    let mut command = process::Command::new("git");
    command.current_dir(root);
    for name in [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_OBJECT_DIRECTORY",
        "GIT_COMMON_DIR",
    ] {
        command.env_remove(name);
    }
    command
}
