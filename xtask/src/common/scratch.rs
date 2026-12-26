//! A directory for the files of one unit test, removed with its value.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::command::cargo;

pub struct Scratch(pub PathBuf);

impl Scratch {
    /// A new directory below the profile directory of the build, whose
    /// `deps` directory holds the test executable.
    pub fn new(label: &str) -> Scratch {
        let executable = std::env::current_exe().expect("locate the test executable");
        let profile = executable
            .parent()
            .and_then(Path::parent)
            .expect("the test executable lies in the deps directory of a profile");
        Scratch::below(&profile.join("scratch"), label)
    }

    /// A new directory below the system's temporary directory, outside the
    /// repository, so that no Cargo configuration of the repository lies
    /// above it.
    pub fn temporary(label: &str) -> Scratch {
        Scratch::below(&std::env::temp_dir(), label)
    }

    fn below(base: &Path, label: &str) -> Scratch {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = base.join(format!(
            "krepi-xtask-{label}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        // A directory of the same name can only be left over from an
        // earlier process with the same identifier.
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create the scratch directory");
        Scratch(path)
    }

    /// Writes `text` to the relative path `name`, with its directories.
    pub fn write(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().expect("a file has a directory"))
            .expect("create a scratch directory");
        fs::write(path, text).expect("write a scratch file");
    }

    /// Writes `Cargo.lock` for the kernel workspace, offline.
    pub fn lock(&self) {
        let output = Command::new(cargo())
            .args([
                "generate-lockfile",
                "--offline",
                "--manifest-path",
                "kernel/Cargo.toml",
            ])
            .current_dir(&self.0)
            .output()
            .expect("run cargo generate-lockfile");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{stderr}");
    }
}

/// Git with `args` in the scratch repository `dir`, without the configuration
/// of the host and the repository that a hook or `git rebase -x` names.
fn git_command(dir: &Path, args: &[&str]) -> Command {
    let mut command = Command::new("git");
    command.args(args).current_dir(dir);
    command.env("GIT_CONFIG_NOSYSTEM", "1");
    command.env("GIT_CONFIG_GLOBAL", "/dev/null");
    for name in ["GIT_DIR", "GIT_INDEX_FILE", "GIT_WORK_TREE"] {
        command.env_remove(name);
    }
    for name in ["GIT_AUTHOR_NAME", "GIT_COMMITTER_NAME"] {
        command.env(name, "a");
        command.env(name.replace("NAME", "EMAIL"), "a@example.com");
    }
    command
}

/// Runs [`git_command`], which must succeed.
pub fn git(dir: &Path, args: &[&str]) {
    let status = git_command(dir, args).status().expect("run git");
    assert!(status.success(), "git {args:?}");
}

#[test]
fn git_does_not_inherit_the_repository_of_its_caller() {
    let command = git_command(Path::new("."), &["init"]);
    let removed = |name: &str| command.get_envs().any(|e| e == (name.as_ref(), None));
    assert!(removed("GIT_DIR") && removed("GIT_INDEX_FILE") && removed("GIT_WORK_TREE"));
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
