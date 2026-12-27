//! Tests of the commit-message hook, `.githooks/commit-msg`. They run it
//! with `/bin/sh`, which its first line names, on a message file written for
//! each of its rules, in the C locale and in a UTF-8 locale, as a shell may
//! count the length of a string in bytes in one and in characters in the
//! other. They run in the `test` step.

use std::process::Command;

use crate::common::scratch::Scratch;

/// The hook, relative to the repository root.
const HOOK: &str = ".githooks/commit-msg";
/// The locales of each message.
const LOCALES: [&str; 2] = ["C", "C.UTF-8"];
/// The line above the diff that `git commit -v` writes into the message.
const SCISSORS: &str = "# ------------------------ >8 ------------------------";

/// Runs the hook on a file that holds `message`, in `locale`: its exit
/// status and its standard error.
fn run(message: &str, locale: &str) -> (Option<i32>, String) {
    let scratch = Scratch::new("commit-msg");
    scratch.write("COMMIT_EDITMSG", message);
    let output = Command::new("/bin/sh")
        .arg(crate::common::repo::root().join(HOOK))
        .arg(scratch.0.join("COMMIT_EDITMSG"))
        .env_clear()
        .env("PATH", std::env::var_os("PATH").unwrap_or_default())
        .env("LC_ALL", locale)
        .output()
        .expect("run the hook");
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    (output.status.code(), stderr)
}

/// Requires the hook to accept `message` in each locale.
#[track_caller]
fn accepts(message: &str) {
    for locale in LOCALES {
        let (code, stderr) = run(message, locale);
        assert_eq!(code, Some(0), "{locale}: {message:?}: {stderr}");
    }
}

/// Requires the hook to reject `message` in each locale, with an error that
/// contains `reason`.
#[track_caller]
fn rejects(message: &str, reason: &str) {
    for locale in LOCALES {
        let (code, stderr) = run(message, locale);
        assert_eq!(code, Some(1), "{locale}: {message:?}: {stderr}");
        assert!(stderr.contains(reason), "{locale}: {message:?}: {stderr}");
    }
}

#[test]
fn the_header_follows_conventional_commits() {
    accepts("feat(hook): check the commit header\n");
    accepts("feat(api)!: change the evaluation result contract\n");
    let form = "header does not follow Conventional Commits";
    rejects("update the hook\n", form);
    rejects("feat: \n", form);
    rejects("# Only a comment.\n", form);
    rejects("", form);
}

#[test]
fn the_header_has_at_most_72_characters_and_not_bytes() {
    // Each `ξ` is one character of two bytes in UTF-8.
    accepts(&format!("docs: {}\n", "ξ".repeat(66)));
    rejects(
        &format!("docs: {}\n", "ξ".repeat(67)),
        "header is 73 characters",
    );
    accepts(&format!("docs: {}\n", "a".repeat(66)));
    rejects(
        &format!("docs: {}\n", "a".repeat(67)),
        "header is 73 characters",
    );
    // Characters of one to four bytes, with continuation bytes at both ends of
    // the range 0x80-0xBF.
    let mixed = |faces: usize| {
        format!(
            "docs: {}{}{}{}\n",
            "a".repeat(22),
            "\u{bf}".repeat(22),
            "\u{20ac}".repeat(11),
            "\u{1f600}".repeat(faces),
        )
    };
    accepts(&mixed(11));
    rejects(&mixed(12), "header is 73 characters");
}

#[test]
fn a_blank_line_follows_the_header() {
    let joined = "the line after the header is not blank";
    rejects("feat: add a check\nexplain it\n", joined);
    accepts("feat: add a check\n\nexplain it\n");
    // Git strips trailing whitespace, so such a line ends the paragraph.
    accepts("feat: add a check\n \t\nexplain it\n");
    // Git does not take a no-break space for whitespace.
    rejects("feat: add a check\n\u{a0}\nexplain it\n", joined);
    accepts("\n\nfeat: add a check\n");
}

#[test]
fn comment_lines_and_everything_below_the_scissors_are_left_out() {
    let joined = "the line after the header is not blank";
    accepts("# Enter the message.\n\nfeat: add a check\n# A comment.\n\nexplain it\n");
    rejects("feat: add a check\n# A comment.\nexplain it\n", joined);
    accepts(&format!(
        "feat: add a check\n{SCISSORS}\ndiff --git a/x b/x\n"
    ));
    accepts(&format!(
        "feat: add a check\n\nexplain it\n{SCISSORS}\n# Do not modify or remove the line above.\ndiff --git a/x b/x\n+x\n"
    ));
}

#[test]
fn the_messages_that_git_writes_pass() {
    accepts("Merge branch 'topic'\n");
    accepts(&format!(
        "Revert \"docs: {}\"\n\nThis reverts commit 0123456789abcdef0123456789abcdef01234567.\n",
        "ξ".repeat(66)
    ));
    accepts("fixup! feat: add a check\n");
    accepts("squash! feat: add a check\n\nexplain it\n");
}
