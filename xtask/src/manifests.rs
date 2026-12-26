//! The manifests step: crate licenses, release profiles, the dependency
//! direction between the two workspaces, the tables of the tracked Cargo
//! configuration and, as Cargo resolves it, the kernel workspace's freedom
//! from external crates, the dependency edges between its crates, the
//! shape of its root manifest and the contracts that list the sources of
//! its core.

use std::path::Path;

use toml::{Table, Value};

use crate::check;
use crate::common::repo::{self, Entry, Tree};
use crate::common::sources;
use crate::common::workspace::{check_dependencies, dependency_paths, kernel_metadata};
use crate::krepi::workspace::{ABI, KERNEL, USER, check_kernel_workspace};
use crate::subset;

/// The license of every crate in the repository.
pub const LICENSE: &str = "MIT";

/// The manifests step.
pub fn run(root: &Path) -> Result<(), String> {
    let tree = Tree::load(root)?;
    let mut problems = check(&tree);
    problems.extend(check_kernel_workspace(root));
    // The roots of the kernel targets, for the sources of the core; a
    // resolution that fails is already a problem of the check above.
    if let Ok(metadata) = kernel_metadata(root, KERNEL) {
        match sources::roots(&metadata, KERNEL) {
            Ok(roots) => problems.extend(unlisted_sources(&tree, &roots)),
            Err(problem) => problems.push(problem),
        }
    }
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("\n"))
    }
}

/// The sources of the core, the `.rs` files below `kernel/src/` in `tree`,
/// that the `paths` block of no contract lists, apart from those that the
/// inventory reaches from the `roots` of the kernel targets only as test
/// code: every file that production code reaches, or that no `mod`
/// declaration reaches, is listed.
fn unlisted_sources(tree: &Tree, roots: &[(String, bool)]) -> Vec<String> {
    let (listed, _) = subset::listed(tree);
    let reached = sources::inventory(tree, roots, KERNEL).0.reached;
    let core = format!("{KERNEL}/src");
    let sources = tree.entries().map(|(path, _)| path);
    let sources = sources.filter(|path| path.ends_with(".rs") && repo::is_within(path, &core));
    let unlisted = sources.filter(|path| !listed.contains(*path));
    (unlisted.filter(|path| reached.get(*path) != Some(&false)))
        .map(|path| {
            format!("{path}: a source of the core that the paths block of no contract lists")
        })
        .collect()
}

/// Every manifest problem in `tree`.
pub fn check(tree: &Tree) -> Vec<String> {
    let mut problems = Vec::new();
    let mut manifests = Vec::new();
    for (path, text) in tree.texts() {
        if path == "Cargo.toml" || path.ends_with("/Cargo.toml") {
            match text.parse::<Table>() {
                Ok(table) => manifests.push((path, table)),
                Err(error) => problems.push(format!("{path}: not valid TOML: {error}")),
            }
        }
    }
    for (path, table) in &manifests {
        if table.contains_key("package") {
            check_license(path, table, &manifests, &mut problems);
        }
        check_dependencies(path, table, KERNEL, &mut problems);
        check_user_dependencies(path, table, &mut problems);
    }
    for workspace in [KERNEL, USER] {
        check_workspace_root(workspace, &manifests, &mut problems);
    }
    check_kernel_sources(tree, &mut problems);
    check_cargo_configs(tree, &mut problems);
    problems
}

/// Checks the path dependencies of the manifest `path` of the user-space
/// workspace, which reach [`KERNEL`] only through the ABI crate.
fn check_user_dependencies(path: &str, table: &Table, problems: &mut Vec<String>) {
    let dir = repo::parent(path);
    if !repo::is_within(dir, USER) {
        return;
    }
    for (entry, relative) in dependency_paths(table) {
        let resolved = repo::join(dir, &relative);
        if !resolved.is_some_and(|target| !repo::is_within(&target, KERNEL) || target == ABI) {
            problems.push(format!(
                "{path}: {entry} has path `{relative}`; user-space crates may reach the kernel \
                 workspace only through the ABI crate (kernel/abi)"
            ));
        }
    }
}

fn check_license(
    path: &str,
    table: &Table,
    manifests: &[(&str, Table)],
    problems: &mut Vec<String>,
) {
    let license = table
        .get("package")
        .and_then(|package| package.get("license"));
    let inherited = license
        .and_then(|value| value.get("workspace"))
        .and_then(Value::as_bool)
        == Some(true);
    let resolved = if inherited {
        workspace_root(path, manifests).and_then(|(_, root)| {
            root.get("workspace")
                .and_then(|workspace| workspace.get("package"))
                .and_then(|package| package.get("license"))
                .and_then(Value::as_str)
        })
    } else {
        license.and_then(Value::as_str)
    };
    if resolved != Some(LICENSE) {
        problems.push(format!(
            "{path}: the package license must be {LICENSE}, found {}",
            resolved.unwrap_or("none")
        ));
    }
}

/// The nearest manifest at or above the directory of `path` that declares a
/// workspace.
fn workspace_root<'a>(
    path: &str,
    manifests: &'a [(&'a str, Table)],
) -> Option<&'a (&'a str, Table)> {
    let mut dir = repo::parent(path).to_string();
    loop {
        let candidate = if dir.is_empty() {
            "Cargo.toml".to_string()
        } else {
            format!("{dir}/Cargo.toml")
        };
        if let Some(found) = manifests
            .iter()
            .find(|(manifest, table)| *manifest == candidate && table.contains_key("workspace"))
        {
            return Some(found);
        }
        if dir.is_empty() {
            return None;
        }
        dir = repo::parent(&dir).to_string();
    }
}

fn check_workspace_root(workspace: &str, manifests: &[(&str, Table)], problems: &mut Vec<String>) {
    let path = format!("{workspace}/Cargo.toml");
    let Some((_, table)) = manifests.iter().find(|(manifest, _)| *manifest == path) else {
        problems.push(format!(
            "{path}: missing; the {workspace} workspace has no root manifest"
        ));
        return;
    };
    if !table.contains_key("workspace") {
        problems.push(format!("{path}: must declare [workspace]"));
    }
    let overflow_checks = table
        .get("profile")
        .and_then(|profile| profile.get("release"))
        .and_then(|release| release.get("overflow-checks"))
        .and_then(Value::as_bool);
    if overflow_checks != Some(true) {
        problems.push(format!(
            "{path}: [profile.release] must set overflow-checks = true"
        ));
    }
}

/// The string literal at the start of `text`, after optional whitespace.
fn leading_literal(text: &str) -> Option<&str> {
    let rest = text.trim_start().strip_prefix('"')?;
    rest.find('"').map(|end| &rest[..end])
}

/// Symbolic links and literal source paths in the kernel workspace stay
/// inside it.
fn check_kernel_sources(tree: &Tree, problems: &mut Vec<String>) {
    for (path, entry) in tree.entries() {
        if !repo::is_within(path, KERNEL) {
            continue;
        }
        let dir = repo::parent(path);
        match entry {
            Entry::Symlink(target) => {
                if !repo::join(dir, target)
                    .is_some_and(|resolved| repo::is_within(&resolved, KERNEL))
                {
                    problems.push(format!(
                        "{path}: symbolic link to `{target}` leaves kernel/"
                    ));
                }
            }
            Entry::File(_) if path.ends_with(".rs") => {
                let Some(text) = tree.text(path) else {
                    continue;
                };
                for (number, line) in text.lines().enumerate() {
                    for literal in source_paths(line) {
                        if !repo::join(dir, literal)
                            .is_some_and(|resolved| repo::is_within(&resolved, KERNEL))
                        {
                            problems.push(format!(
                                "{path}:{}: the source path `{literal}` leaves kernel/",
                                number + 1
                            ));
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// The literal paths given to `include!`, `include_bytes!`, `include_str!`
/// and `#[path = ...]` on one line of Rust source.
fn source_paths(line: &str) -> Vec<&str> {
    let mut found = Vec::new();
    for marker in ["include!(", "include_bytes!(", "include_str!("] {
        for (at, _) in line.match_indices(marker) {
            if let Some(literal) = leading_literal(&line[at + marker.len()..]) {
                found.push(literal);
            }
        }
    }
    for (at, _) in line.match_indices("#[path") {
        let rest = line[at + "#[path".len()..].trim_start();
        if let Some(rest) = rest.strip_prefix('=')
            && let Some(literal) = leading_literal(rest)
        {
            found.push(literal);
        }
    }
    found
}

/// Whether the tracked `path`, without regard to ASCII case as a
/// case-insensitive file system reads it, is a `.cargo` entry that stands
/// for the directory (a link or a submodule) or a configuration file in a
/// `.cargo` directory, at the repository root or in a directory of the
/// kernel workspace.
fn is_kernel_cargo_config(path: &str) -> bool {
    let path = path.to_ascii_lowercase();
    let dir = path
        .strip_suffix("/config.toml")
        .or_else(|| path.strip_suffix("/config"))
        .unwrap_or(&path);
    let (outer, name) = dir.rsplit_once('/').unwrap_or(("", dir));
    name == ".cargo" && (outer.is_empty() || repo::is_within(outer, KERNEL))
}

/// Every string in `value`, at any depth.
fn strings(value: &Value, found: &mut Vec<String>) {
    match value {
        Value::String(text) => found.push(text.clone()),
        Value::Array(items) => items.iter().for_each(|item| strings(item, found)),
        Value::Table(table) => table.values().for_each(|item| strings(item, found)),
        _ => {}
    }
}

/// Tracked Cargo configuration that applies to the kernel workspace holds
/// only the tables `[alias]` and `[target.<TARGET>]`, the bare-metal target
/// of the images, and the latter only `rustflags`, which
/// [`config_tables`] checks; and it passes rustc no crate and no library
/// search path: no string in it, split at whitespace, has a word that starts
/// with `--extern` or `-L`.
fn check_cargo_configs(tree: &Tree, problems: &mut Vec<String>) {
    for (path, _) in tree
        .entries()
        .filter(|(path, _)| is_kernel_cargo_config(path))
    {
        let Some(Ok(table)) = tree.text(path).map(str::parse::<Table>) else {
            problems.push(format!(
                "{path}: Cargo configuration must be a regular file of valid TOML"
            ));
            continue;
        };
        config_tables(path, &table, problems);
        let mut texts = Vec::new();
        strings(&Value::Table(table), &mut texts);
        for word in texts.iter().flat_map(|text| text.split_whitespace()) {
            if word.starts_with("--extern") || word.starts_with("-L") {
                problems.push(format!(
                    "{path}: `{word}` would pass rustc a crate or a library search path"
                ));
            }
        }
    }
}

/// The tables and keys of the Cargo configuration `table` in `path` other
/// than `[alias]` and the `rustflags` of `[target.<TARGET>]`: a profile, a
/// build setting, the flags of another target, the environment of rustc, a
/// source replacement or a patch would change what the kernel workspace
/// builds outside its manifests.
fn config_tables(path: &str, table: &Table, problems: &mut Vec<String>) {
    let mut refused = Vec::new();
    for (key, value) in table {
        match (key.as_str(), value.as_table()) {
            ("alias", _) => {}
            ("target", Some(targets)) => {
                for (target, flags) in targets {
                    match flags.as_table() {
                        Some(flags) if target == check::TARGET => refused.extend(
                            (flags.keys().filter(|key| *key != "rustflags"))
                                .map(|key| format!("target.{target}.{key}")),
                        ),
                        _ => refused.push(format!("[target.{target}]")),
                    }
                }
            }
            (key, _) => refused.push(format!("[{key}]")),
        }
    }
    for what in refused {
        problems.push(format!(
            "{path}: Cargo configuration may hold only [alias] and the rustflags of \
             [target.{}], not {what}",
            check::TARGET
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const KERNEL_ROOT: &str = "[workspace]\nmembers = [\"abi\", \"core\"]\n\n[workspace.package]\nlicense = \"MIT\"\n\n[profile.release]\noverflow-checks = true\n";
    const USER_ROOT: &str = "[workspace]\nmembers = [\"sdk\"]\n\n[workspace.package]\nlicense = \"MIT\"\n\n[workspace.dependencies]\nkrepi-abi = { path = \"../kernel/abi\" }\n\n[profile.release]\noverflow-checks = true\n";
    const ABI_CRATE: &str = "[package]\nname = \"krepi-abi\"\nlicense.workspace = true\n";
    const CORE_CRATE: &str = "[package]\nname = \"core-crate\"\nlicense = \"MIT\"\n\n[dependencies]\nkrepi-abi = { path = \"../abi\" }\n";
    const SDK_CRATE: &str = "[package]\nname = \"krepi-sdk\"\nlicense.workspace = true\n\n[dependencies]\nkrepi-abi.workspace = true\n";
    const XTASK_CRATE: &str = "[package]\nname = \"xtask\"\nlicense = \"MIT\"\n\n[workspace]\n";

    fn valid() -> Vec<(&'static str, String)> {
        vec![
            ("kernel/Cargo.toml", KERNEL_ROOT.to_string()),
            ("kernel/abi/Cargo.toml", ABI_CRATE.to_string()),
            ("kernel/core/Cargo.toml", CORE_CRATE.to_string()),
            (
                "kernel/core/src/lib.rs",
                "include!(\"generated.rs\");\n".to_string(),
            ),
            ("user/Cargo.toml", USER_ROOT.to_string()),
            ("user/sdk/Cargo.toml", SDK_CRATE.to_string()),
            ("xtask/Cargo.toml", XTASK_CRATE.to_string()),
        ]
    }

    fn problems_with(change: impl FnOnce(&mut Vec<(&'static str, String)>)) -> Vec<String> {
        let mut files = valid();
        change(&mut files);
        let borrowed: Vec<(&str, &str)> = files
            .iter()
            .map(|(path, text)| (*path, text.as_str()))
            .collect();
        check(&Tree::from_files(&borrowed))
    }

    fn replace(files: &mut [(&'static str, String)], path: &str, text: &str) {
        let file = files
            .iter_mut()
            .find(|(name, _)| *name == path)
            .expect("file exists");
        file.1 = text.to_string();
    }

    #[test]
    fn the_valid_layout_passes() {
        assert_eq!(problems_with(|_| {}), Vec::<String>::new());
    }

    #[test]
    fn rejects_a_license_other_than_mit() {
        let problems = problems_with(|files| {
            replace(
                files,
                "kernel/core/Cargo.toml",
                &CORE_CRATE.replace("\"MIT\"", "\"Apache-2.0\""),
            );
        });
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].contains("license must be MIT"), "{problems:?}");
    }

    #[test]
    fn rejects_an_inherited_license_other_than_mit() {
        let problems = problems_with(|files| {
            replace(
                files,
                "user/Cargo.toml",
                &USER_ROOT.replace("\"MIT\"", "\"GPL-2.0\""),
            );
        });
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].starts_with("user/sdk/Cargo.toml"),
            "{problems:?}"
        );
    }

    #[test]
    fn rejects_a_release_profile_without_overflow_checks() {
        let problems = problems_with(|files| {
            replace(
                files,
                "kernel/Cargo.toml",
                &KERNEL_ROOT.replace("overflow-checks = true", "opt-level = 3"),
            );
        });
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].contains("overflow-checks"), "{problems:?}");
    }

    #[test]
    fn rejects_a_kernel_build_dependency_on_user_space() {
        let problems = problems_with(|files| {
            let text = format!(
                "{CORE_CRATE}\n[build-dependencies]\nkrepi-sdk = {{ path = \"../../user/sdk\" }}\n"
            );
            replace(files, "kernel/core/Cargo.toml", &text);
        });
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("[build-dependencies] krepi-sdk"),
            "{problems:?}"
        );
    }

    #[test]
    fn rejects_kernel_paths_that_leave_the_tree_in_other_tables() {
        let problems = problems_with(|files| {
            let text = format!(
                "{CORE_CRATE}\n[target.'cfg(test)'.dev-dependencies]\nx = {{ path = \"../../xtask\" }}\n\n[patch.crates-io]\ny = {{ path = \"../../../outside\" }}\n"
            );
            replace(files, "kernel/core/Cargo.toml", &text);
        });
        assert_eq!(problems.len(), 2, "{problems:?}");
    }

    #[test]
    fn rejects_a_user_dependency_on_a_kernel_crate_other_than_the_abi() {
        let problems = problems_with(|files| {
            let text = format!("{SDK_CRATE}core-crate = {{ path = \"../../kernel/core\" }}\n");
            replace(files, "user/sdk/Cargo.toml", &text);
        });
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("only through the ABI crate"),
            "{problems:?}"
        );
    }

    #[test]
    fn rejects_kernel_symlinks_and_source_paths_that_leave_the_tree() {
        let mut files = valid();
        replace(
            &mut files,
            "kernel/core/src/lib.rs",
            "include!(\"../../../user/x.rs\");\nconst B: &[u8] = include_bytes!(\"inside.bin\");\n#[path = \"../../../xtask/src/main.rs\"]\nmod m;\n",
        );
        let borrowed: Vec<(&str, &str)> = files
            .iter()
            .map(|(path, text)| (*path, text.as_str()))
            .collect();
        let mut tree = Tree::from_files(&borrowed);
        tree.insert("kernel/core/link", Entry::Symlink("../../user".to_string()));
        tree.insert("kernel/core/inner", Entry::Symlink("src".to_string()));
        let problems = check(&tree);
        assert_eq!(problems.len(), 3, "{problems:?}");
        assert!(
            problems
                .iter()
                .any(|problem| problem.starts_with("kernel/core/link"))
        );
        assert!(
            problems
                .iter()
                .any(|problem| problem.contains(":1: the source path"))
        );
        assert!(
            problems
                .iter()
                .any(|problem| problem.contains(":3: the source path"))
        );
    }

    /// The tree of a contract whose `Extractability` section lists the
    /// crate root of the core and `kernel/src/a.rs`, with `files`.
    fn core(files: &[(&str, &str)]) -> Tree {
        let contract =
            "# C\n\n## Extractability\n\n```paths\nkernel/src/lib.rs\nkernel/src/a.rs\n```\n";
        Tree::from_files(&[&[("docs/domains/d/c/contract.md", contract)], files].concat())
    }

    /// The root of the library of the core, a production root.
    fn lib_root() -> [(String, bool); 1] {
        [("kernel/src/lib.rs".to_string(), true)]
    }

    #[test]
    fn rejects_an_unlisted_source_of_the_core() {
        let tree = core(&[
            ("kernel/src/lib.rs", "mod a;\nmod b;\n"),
            ("kernel/src/a.rs", "pub fn a() {}\n"),
            ("kernel/src/b.rs", "pub fn b() {}\n"),
        ]);
        assert_eq!(
            unlisted_sources(&tree, &lib_root()),
            ["kernel/src/b.rs: a source of the core that the paths block of no contract lists"]
        );
    }

    #[test]
    fn accepts_a_test_only_source_of_the_core() {
        // A test module in a file of its own, reached only as test code,
        // and a crate outside the core.
        let tree = core(&[
            ("kernel/src/lib.rs", "mod a;\n#[cfg(test)]\nmod tests;\n"),
            ("kernel/src/a.rs", "pub fn a() {}\n"),
            ("kernel/src/tests.rs", "fn t() {}\n"),
            ("kernel/abi/src/lib.rs", "pub fn abi() {}\n"),
        ]);
        let mut roots = lib_root().to_vec();
        roots.push(("kernel/abi/src/lib.rs".to_string(), true));
        assert_eq!(unlisted_sources(&tree, &roots), Vec::<String>::new());
        // A source that no module declaration reaches is no test code.
        let mut tree = tree;
        tree.insert(
            "kernel/src/lost.rs",
            Entry::File(b"pub fn lost() {}\n".to_vec()),
        );
        assert_eq!(
            unlisted_sources(&tree, &roots),
            ["kernel/src/lost.rs: a source of the core that the paths block of no contract lists"]
        );
    }

    fn config_problems(path: &'static str, entry: Entry) -> Vec<String> {
        let files: Vec<(&str, String)> = valid();
        let borrowed: Vec<(&str, &str)> = files
            .iter()
            .map(|(path, text)| (*path, text.as_str()))
            .collect();
        let mut tree = Tree::from_files(&borrowed);
        tree.insert(path, entry);
        check(&tree)
    }

    fn config(text: &str) -> Entry {
        Entry::File(text.as_bytes().to_vec())
    }

    #[test]
    fn accepts_the_cargo_configuration_of_the_repository() {
        let text = include_str!("../../.cargo/config.toml");
        assert_eq!(
            config_problems(".cargo/config.toml", config(text)),
            Vec::<String>::new()
        );
    }

    #[test]
    fn accepts_cargo_configuration_that_passes_no_crate() {
        let text = "[target.aarch64-unknown-none-softfloat]\nrustflags = [\"-C\", \"link-arg=-Tlink.ld\"]\n\n[alias]\nk = \"build --release\"\n";
        assert_eq!(
            config_problems("kernel/.cargo/config.toml", config(text)),
            Vec::<String>::new()
        );
    }

    #[test]
    fn rejects_extern_and_library_search_paths_in_cargo_configuration() {
        // The flags as an array and as one string.
        let flags = [
            (
                "[\"--extern\", \"x=/tmp/libx.rlib\", \"-L/tmp\"]",
                ["`--extern`", "`-L/tmp`"],
            ),
            (
                "\"--extern=y=/tmp/liby.rlib -L dependency=/tmp\"",
                ["`--extern=y=/tmp/liby.rlib`", "`-L`"],
            ),
        ];
        for (flags, words) in flags {
            let text = format!("[target.aarch64-unknown-none-softfloat]\nrustflags = {flags}\n");
            let problems = config_problems("kernel/.cargo/config.toml", config(&text));
            assert_eq!(problems.len(), 2, "{problems:?}");
            for word in words {
                assert!(
                    problems.iter().any(|problem| problem.contains(word)),
                    "{word}: {problems:?}"
                );
            }
        }
    }

    #[test]
    fn rejects_cargo_configuration_whatever_the_case_of_its_name() {
        let text = "[target.aarch64-unknown-none-softfloat]\nrustflags = [\"-L/tmp\"]\n";
        for path in [
            ".cargo/config",
            "kernel/.Cargo/Config.toml",
            "Kernel/abi/.CARGO/CONFIG",
        ] {
            let problems = config_problems(path, config(text));
            assert_eq!(problems.len(), 1, "{path}: {problems:?}");
            assert!(problems[0].contains("`-L/tmp`"), "{problems:?}");
        }
    }

    /// The one problem of the Cargo configuration `text` at the repository
    /// root, which must name `what`.
    fn refused_config(text: &str, what: &str) {
        assert_eq!(
            config_problems(".cargo/config.toml", config(text)),
            [format!(
                ".cargo/config.toml: Cargo configuration may hold only [alias] and the \
                 rustflags of [target.aarch64-unknown-none-softfloat], not {what}"
            )]
        );
    }

    #[test]
    fn rejects_a_profile_in_cargo_configuration() {
        refused_config("[profile.dev]\nopt-level = 1\n", "[profile]");
    }

    #[test]
    fn rejects_build_in_cargo_configuration() {
        refused_config("[build]\ntarget-dir = \"elsewhere\"\n", "[build]");
    }

    #[test]
    fn rejects_another_target_in_cargo_configuration() {
        let text = "[target.aarch64-unknown-none]\nrustflags = [\"-C\", \"opt-level=0\"]\n";
        refused_config(text, "[target.aarch64-unknown-none]");
        // Nor any key of the bare-metal target of the images but its flags.
        let text = "[target.aarch64-unknown-none-softfloat]\nlinker = \"ld\"\n";
        refused_config(text, "target.aarch64-unknown-none-softfloat.linker");
    }

    #[test]
    fn rejects_cargo_configuration_behind_a_symbolic_link() {
        for path in [".cargo", "kernel/.cargo/config.toml"] {
            let problems = config_problems(path, Entry::Symlink("elsewhere".to_string()));
            assert_eq!(problems.len(), 1, "{problems:?}");
            assert!(problems[0].contains("regular file"), "{problems:?}");
        }
    }
}
