//! The repository as Git tracks it.
//!
//! Checks that read a tree see tracked files only, so a fresh clone and a
//! working copy with build output or ignored files give the same result.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use super::command::git;

/// The directory of the workflows.
pub const WORKFLOWS: &str = ".github/workflows";
/// The manifest of exact tool versions, at the repository root.
pub const TOOLCHAINS: &str = "toolchains.toml";
/// The rustup toolchain file, at the repository root.
pub const RUST_TOOLCHAIN: &str = "rust-toolchain.toml";

/// The root of the repository: the parent of the xtask crate.
pub fn root() -> PathBuf {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .expect("the xtask crate is inside the repository")
        .to_path_buf()
}

/// A tracked entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Entry {
    /// A regular file and its content.
    File(Vec<u8>),
    /// A symbolic link and its target as stored.
    Symlink(String),
    /// A submodule.
    Submodule,
}

/// The tracked entries, keyed by repository-relative paths with `/`
/// separators.
#[derive(Debug, Default, Clone)]
pub struct Tree {
    entries: BTreeMap<String, Entry>,
}

impl Tree {
    /// Reads the tracked entries of the working copy at `root`.
    pub fn load(root: &Path) -> Result<Tree, String> {
        let output = git(root)
            .args(["ls-files", "--stage", "-z"])
            .output()
            .map_err(|error| format!("cannot run git ls-files: {error}"))?;
        if !output.status.success() {
            return Err(format!(
                "git ls-files failed: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
        let mut tree = Tree::default();
        for record in output.stdout.split(|&byte| byte == 0) {
            if record.is_empty() {
                continue;
            }
            let record = std::str::from_utf8(record)
                .map_err(|_| "git ls-files printed a path that is not UTF-8".to_string())?;
            let (meta, path) = record
                .split_once('\t')
                .ok_or_else(|| format!("unexpected git ls-files record `{record}`"))?;
            let mode = meta.split(' ').next().unwrap_or_default();
            let on_disk = root.join(path);
            let entry = match mode {
                "120000" => {
                    let target = fs::read_link(&on_disk)
                        .map_err(|error| format!("cannot read link {path}: {error}"))?;
                    Entry::Symlink(target.to_string_lossy().into_owned())
                }
                "160000" => Entry::Submodule,
                _ => Entry::File(
                    fs::read(&on_disk).map_err(|error| format!("cannot read {path}: {error}"))?,
                ),
            };
            tree.entries.insert(path.to_string(), entry);
        }
        Ok(tree)
    }

    /// Builds a tree from in-memory files, for tests.
    #[cfg(test)]
    pub fn from_files(files: &[(&str, &str)]) -> Tree {
        let mut tree = Tree::default();
        for (path, content) in files {
            tree.insert(path, Entry::File(content.as_bytes().to_vec()));
        }
        tree
    }

    /// Adds or replaces an entry.
    pub fn insert(&mut self, path: &str, entry: Entry) {
        self.entries.insert(path.to_string(), entry);
    }

    /// All entries in path order.
    pub fn entries(&self) -> impl Iterator<Item = (&str, &Entry)> {
        self.entries
            .iter()
            .map(|(path, entry)| (path.as_str(), entry))
    }

    /// The paths of tracked regular files whose content is UTF-8, with the
    /// content.
    pub fn texts(&self) -> impl Iterator<Item = (&str, &str)> {
        self.entries.iter().filter_map(|(path, entry)| match entry {
            Entry::File(bytes) => std::str::from_utf8(bytes)
                .ok()
                .map(|text| (path.as_str(), text)),
            _ => None,
        })
    }

    /// The content of a tracked UTF-8 file.
    pub fn text(&self, path: &str) -> Option<&str> {
        match self.entries.get(path) {
            Some(Entry::File(bytes)) => std::str::from_utf8(bytes).ok(),
            _ => None,
        }
    }

    /// Whether `path` is a tracked entry or a directory that holds one. The
    /// empty path is the repository root.
    pub fn exists(&self, path: &str) -> bool {
        if path.is_empty() || self.entries.contains_key(path) {
            return true;
        }
        let prefix = format!("{path}/");
        self.entries
            .range(prefix.clone()..)
            .next()
            .is_some_and(|(key, _)| key.starts_with(&prefix))
    }
}

/// The directory part of a repository-relative path; empty at the root.
pub fn parent(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
}

/// Joins `relative` to the repository-relative directory `base` without
/// touching the file system. Returns `None` when the result leaves the
/// repository or `relative` is absolute.
pub fn join(base: &str, relative: &str) -> Option<String> {
    if relative.starts_with('/') {
        return None;
    }
    let mut parts: Vec<&str> = base.split('/').filter(|part| !part.is_empty()).collect();
    for part in relative.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            _ => parts.push(part),
        }
    }
    Some(parts.join("/"))
}

/// Whether the repository-relative `path` is `dir` or lies below it.
pub fn is_within(path: &str, dir: &str) -> bool {
    path == dir
        || path
            .strip_prefix(dir)
            .is_some_and(|rest| rest.starts_with('/'))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::scratch::{Scratch, git};

    /// The repository that a second start of the test executable reads.
    const REPOSITORY: &str = "KREPI_XTASK_HOOKED";

    #[test]
    fn the_tree_is_that_of_the_root_whatever_git_variables_say() {
        let files = |root: &Path| {
            let tree = Tree::load(root).expect("a repository");
            Vec::from_iter(tree.entries().map(|(path, _)| path.to_string()))
        };
        if let Some(root) = std::env::var_os(REPOSITORY) {
            assert_eq!(files(Path::new(&root)), ["own"]);
            return;
        }
        let repository = |file: &str| {
            let scratch = Scratch::new("variables");
            scratch.write(file, "text\n");
            git(&scratch.0, &["init", "--quiet"]);
            git(&scratch.0, &["add", file]);
            scratch
        };
        let (own, other) = (repository("own"), repository("other"));
        assert_eq!(files(&other.0), ["other"]);
        // As a hook of the other repository starts the command.
        let git_dir = other.0.join(".git");
        let name = "common::repo::tests::the_tree_is_that_of_the_root_whatever_git_variables_say";
        let started = std::process::Command::new(std::env::current_exe().expect("the tests"))
            .args([name, "--exact", "--nocapture"])
            .env(REPOSITORY, &own.0)
            .env("GIT_DIR", &git_dir)
            .env("GIT_WORK_TREE", &other.0)
            .env("GIT_INDEX_FILE", git_dir.join("index"))
            .env("GIT_OBJECT_DIRECTORY", git_dir.join("objects"))
            .env("GIT_COMMON_DIR", &git_dir)
            .output()
            .expect("run the test executable");
        let said = String::from_utf8_lossy(&started.stdout);
        let errors = String::from_utf8_lossy(&started.stderr);
        assert!(started.status.success(), "{said}{errors}");
        assert!(said.contains("test result: ok. 1 passed"), "{said}");
    }

    #[test]
    fn join_resolves_relative_paths() {
        assert_eq!(
            join("user/sdk", "../../kernel/abi").as_deref(),
            Some("kernel/abi")
        );
        assert_eq!(join("docs", "./a.md").as_deref(), Some("docs/a.md"));
        assert_eq!(join("", "../outside"), None);
        assert_eq!(join("kernel", "/etc"), None);
    }

    #[test]
    fn is_within_compares_whole_components() {
        assert!(is_within("kernel/abi", "kernel"));
        assert!(is_within("kernel", "kernel"));
        assert!(!is_within("kernel-tools/x", "kernel"));
    }

    #[test]
    fn exists_sees_files_and_their_directories() {
        let tree = Tree::from_files(&[("docs/a/b.md", "")]);
        assert!(tree.exists("docs/a/b.md"));
        assert!(tree.exists("docs/a"));
        assert!(tree.exists("docs"));
        assert!(!tree.exists("doc"));
        assert!(!tree.exists("docs/a/c.md"));
    }
}
