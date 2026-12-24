//! The manifests step: crate licenses, release profiles, the dependency
//! direction between the two workspaces, the tables of the tracked Cargo
//! configuration and, as Cargo resolves it, the kernel workspace's freedom
//! from external crates, the dependency edges between its crates, the
//! shape of its root manifest and the contracts that list the sources of
//! its core.

use std::fs;
use std::path::Path;
use std::process::Command;

use serde_json::Value as Json;
use toml::{Table, Value};

use crate::check;
use crate::formal::inventory;
use crate::repo::{self, Entry, Tree};
use crate::subset;

/// The kernel workspace. Its crates may only reach paths inside it.
pub const KERNEL: &str = "kernel";
/// The root package of the kernel workspace, which its root manifest
/// declares once the workspace has one.
pub const KERNEL_PACKAGE: &str = "krepi-kernel";
/// The user-space workspace.
pub const USER: &str = "user";
/// The ABI crate: the only kernel-workspace crate that user space may use.
pub const ABI: &str = "kernel/abi";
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
        match inventory::roots(&metadata, KERNEL) {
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
    let reached = inventory::inventory(tree, roots, KERNEL).0.reached;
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
    }
    for workspace in [KERNEL, USER] {
        check_workspace_root(workspace, &manifests, &mut problems);
    }
    check_kernel_sources(tree, &mut problems);
    check_cargo_configs(tree, &mut problems);
    problems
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

/// The `path` of every dependency entry: the dependency tables at the top
/// level, under `[target.*]` and `[workspace]`, and every `[patch.*]` table.
pub(crate) fn dependency_paths(table: &Table) -> Vec<(String, String)> {
    const KINDS: [&str; 3] = ["dependencies", "dev-dependencies", "build-dependencies"];
    let mut sections: Vec<(String, &Table)> = Vec::new();
    for kind in KINDS {
        if let Some(section) = table.get(kind).and_then(Value::as_table) {
            sections.push((kind.to_string(), section));
        }
    }
    if let Some(targets) = table.get("target").and_then(Value::as_table) {
        for (cfg, target) in targets {
            for kind in KINDS {
                if let Some(section) = target.get(kind).and_then(Value::as_table) {
                    sections.push((format!("target.{cfg}.{kind}"), section));
                }
            }
        }
    }
    if let Some(section) = table
        .get("workspace")
        .and_then(|workspace| workspace.get("dependencies"))
        .and_then(Value::as_table)
    {
        sections.push(("workspace.dependencies".to_string(), section));
    }
    if let Some(patches) = table.get("patch").and_then(Value::as_table) {
        for (source, section) in patches {
            if let Some(section) = section.as_table() {
                sections.push((format!("patch.{source}"), section));
            }
        }
    }
    let mut paths = Vec::new();
    for (section, entries) in sections {
        for (name, entry) in entries {
            if let Some(path) = entry.get("path").and_then(Value::as_str) {
                paths.push((format!("[{section}] {name}"), path.to_string()));
            }
        }
    }
    paths
}

/// Checks the path dependencies of the manifest `path`: one of the kernel
/// workspace `kernel` depends on paths inside it alone, and one of the
/// user-space workspace reaches [`KERNEL`] only through the ABI crate.
fn check_dependencies(path: &str, table: &Table, kernel: &str, problems: &mut Vec<String>) {
    let dir = repo::parent(path);
    let in_kernel = repo::is_within(dir, kernel);
    let in_user = repo::is_within(dir, USER);
    if !in_kernel && !in_user {
        return;
    }
    for (entry, relative) in dependency_paths(table) {
        let resolved = repo::join(dir, &relative);
        let allowed = match &resolved {
            None => false,
            Some(target) if in_kernel => repo::is_within(target, kernel),
            Some(target) => !repo::is_within(target, KERNEL) || target == ABI,
        };
        if !allowed {
            let rule = if in_kernel {
                format!("crates of the workspace {kernel}/ may only depend on paths inside it")
            } else {
                "user-space crates may reach the kernel workspace only through the ABI crate (kernel/abi)".to_string()
            };
            problems.push(format!("{path}: {entry} has path `{relative}`; {rule}"));
        }
    }
}

/// The problems of the path dependencies of the manifests of the kernel
/// workspace `kernel` of a layout among `paths`, read below `root`, as
/// [`check`] finds those of [`KERNEL`] in the checkout.
pub fn kernel_dependency_problems<'a>(
    root: &Path,
    paths: impl IntoIterator<Item = &'a String>,
    kernel: &str,
) -> Result<Vec<String>, String> {
    let mut problems = Vec::new();
    for path in paths {
        if repo::is_within(path, kernel) && path.ends_with("/Cargo.toml") {
            let text = fs::read_to_string(root.join(path))
                .map_err(|error| format!("cannot read {path}: {error}"))?;
            let table = (text.parse::<Table>())
                .map_err(|error| format!("{path}: not valid TOML: {error}"))?;
            check_dependencies(path, &table, kernel, &mut problems);
        }
    }
    Ok(problems)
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

/// The arguments of Cargo that resolve the kernel workspace offline, from its
/// `Cargo.lock` and with every feature of its members, run from the
/// repository root; the proof gate runs the same command in its export of
/// the repository, for the workspace `kernel` of its layout.
pub fn kernel_metadata_args(kernel: &str) -> Vec<String> {
    let manifest = format!("{kernel}/Cargo.toml");
    [
        "metadata",
        "--format-version",
        "1",
        "--locked",
        "--offline",
        "--all-features",
        "--manifest-path",
        &manifest,
    ]
    .map(str::to_string)
    .to_vec()
}

/// Asks Cargo to resolve the kernel workspace below `root` with
/// [`kernel_metadata_args`] and returns what it reports. A registry or Git
/// package that is not cached, or a stale `Cargo.lock`, fails the
/// resolution.
pub fn kernel_metadata(root: &Path, kernel: &str) -> Result<Json, String> {
    let args = kernel_metadata_args(kernel);
    let program = check::cargo();
    let shown = format!("{} {}", program.to_string_lossy(), args.join(" "));
    println!("$ {shown}");
    let output = Command::new(&program)
        .args(&args)
        .current_dir(root)
        .output()
        .map_err(|error| format!("cannot run `{shown}`: {error}"))?;
    let stderr = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() {
        let status = output.status;
        return Err(format!(
            "`{shown}` exited with {status}:\n{}",
            stderr.trim_end()
        ));
    }
    eprint!("{stderr}");
    serde_json::from_slice(&output.stdout)
        .map_err(|error| format!("`{shown}` printed no valid JSON: {error}"))
}

/// Resolves the kernel workspace below `root` with [`kernel_metadata`] and
/// checks what Cargo reports.
pub fn check_kernel_workspace(root: &Path) -> Vec<String> {
    let workspace = [KERNEL, KERNEL_PACKAGE];
    match kernel_metadata(root, KERNEL) {
        Ok(metadata) => check_kernel_metadata(&metadata, &root.join(KERNEL), workspace),
        Err(problem) => vec![problem],
    }
}

/// Problems in what `cargo metadata` reports for the kernel workspace in
/// `kernel`, `workspace` with its root package: its root must be `kernel`,
/// and every package must be a member of it, with its manifest and the
/// sources of its targets inside `kernel`; and the problems of
/// [`root_shape`] in its root manifest. For the kernel workspace of this
/// repository, [`KERNEL`] with [`KERNEL_PACKAGE`], so in the `manifests`
/// step and in the proof gate on its export, the problems of
/// [`edge_problems`] as well. Paths are compared with symbolic links
/// resolved; a path that cannot be resolved is a problem. Each problem
/// names the directory of the workspace.
pub fn check_kernel_metadata(metadata: &Json, kernel: &Path, workspace: [&str; 2]) -> Vec<String> {
    let ws = workspace[0];
    let kernel = match fs::canonicalize(kernel) {
        Ok(kernel) => kernel,
        Err(error) => return vec![format!("cannot resolve {}: {error}", kernel.display())],
    };
    let resolve = |path: &Json| path.as_str().and_then(|path| fs::canonicalize(path).ok());
    let inside = |path: &Json| resolve(path).is_some_and(|path| path.starts_with(&kernel));
    let mut problems = Vec::new();
    let root = &metadata["workspace_root"];
    if resolve(root).as_ref() != Some(&kernel) {
        problems.push(format!(
            "{ws} workspace: the root {root} does not resolve to {ws}/"
        ));
    }
    let (Some(packages), Some(members)) = (
        metadata["packages"].as_array(),
        metadata["workspace_members"].as_array(),
    ) else {
        problems.push(format!(
            "{ws} workspace: cargo metadata lists no packages or members"
        ));
        return problems;
    };
    for package in packages {
        let (name, id) = (&package["name"], &package["id"]);
        // Members have no source: registry and Git packages are never members.
        if !members.contains(id) {
            problems.push(format!(
                "{ws} workspace: package {name} is not a member: {id}"
            ));
            continue;
        }
        let manifest = &package["manifest_path"];
        if !inside(manifest) {
            problems.push(format!(
                "{ws} workspace: package {name} has a manifest that does not resolve inside {ws}/: {manifest}"
            ));
        }
        for target in package["targets"].as_array().into_iter().flatten() {
            let (target, path) = (&target["name"], &target["src_path"]);
            if !inside(path) {
                problems.push(format!(
                    "{ws} workspace: target {target} of package {name} has a source that does not resolve inside {ws}/: {path}"
                ));
            }
        }
    }
    problems.extend(root_problems(packages, &kernel, workspace));
    if workspace == [KERNEL, KERNEL_PACKAGE] {
        problems.extend(edge_problems(metadata, members, &kernel));
    }
    problems
}

/// The four kinds of crate of the kernel workspace, which the directory of
/// each package gives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// The core, the root package, in the workspace directory itself.
    Core,
    /// The ABI crate, in `abi`.
    Abi,
    /// The architecture crate, in `arch`.
    Arch,
    /// A board crate, in a directory directly below `boards`.
    Board,
}

impl Kind {
    /// The kind of the package in the resolved directory `dir` of the
    /// kernel workspace in the resolved directory `kernel`, if it has one.
    fn of(dir: &Path, kernel: &Path) -> Option<Kind> {
        match () {
            _ if dir == kernel => Some(Kind::Core),
            _ if dir == kernel.join("abi") => Some(Kind::Abi),
            _ if dir == kernel.join("arch") => Some(Kind::Arch),
            _ if dir.parent() == Some(&kernel.join("boards")) => Some(Kind::Board),
            _ => None,
        }
    }

    /// The kinds that a crate of this kind may depend on.
    fn allowed(self) -> &'static [Kind] {
        match self {
            Kind::Core | Kind::Abi => &[],
            Kind::Arch => &[Kind::Core],
            Kind::Board => &[Kind::Arch, Kind::Core],
        }
    }

    /// The rule of [`Kind::allowed`] in words.
    fn rule(self) -> &'static str {
        match self {
            Kind::Core => "the core depends on no crate",
            Kind::Abi => "the ABI crate depends on no crate",
            Kind::Arch => "the architecture crate depends only on the core",
            Kind::Board => "a board crate depends only on the architecture crate and the core",
        }
    }
}

/// The dependency edges of the kernel workspace of this repository in
/// `kernel`, a resolved path, that the source layout forbids, in what
/// `cargo metadata` reports: each member whose manifest resolves inside
/// `kernel` is of one of the four kinds of [`Kind`] by its directory, and
/// each of its dependencies that Cargo resolved, normal, build or
/// development and for any target, is one that its kind allows. The core
/// and the ABI crate depend on nothing at all; for the other kinds, a
/// dependency on a package that is no member, or whose manifest lies
/// outside `kernel`, is already a problem of [`check_kernel_metadata`].
/// The edges come from the resolution, so a dependency that a `[patch]`
/// or a renaming leads to a member is seen as well.
fn edge_problems(metadata: &Json, members: &[Json], kernel: &Path) -> Vec<String> {
    let mut problems = Vec::new();
    let packages = metadata["packages"].as_array().into_iter().flatten();
    let shown = |dir: &Path| match dir.strip_prefix(kernel) {
        Ok(below) if below.as_os_str().is_empty() => format!("{KERNEL}/"),
        Ok(below) => format!("{KERNEL}/{}", below.display()),
        Err(_) => dir.display().to_string(),
    };
    // The name, the directory and the kind of each package by its id; the
    // kind only for a member inside `kernel` of one of the four kinds.
    let mut found = Vec::new();
    for package in packages {
        let (name, id) = (&package["name"], &package["id"]);
        let manifest = package["manifest_path"]
            .as_str()
            .and_then(|p| fs::canonicalize(p).ok());
        let dir = manifest
            .as_deref()
            .and_then(Path::parent)
            .map(Path::to_path_buf);
        let local = dir.filter(|dir| members.contains(id) && dir.starts_with(kernel));
        let kind = local.as_deref().and_then(|dir| Kind::of(dir, kernel));
        if let (Some(dir), None) = (&local, kind) {
            problems.push(format!(
                "{KERNEL} workspace: package {name} is in {}, which is not the core \
                 ({KERNEL}/), the ABI crate ({KERNEL}/abi), the architecture crate \
                 ({KERNEL}/arch) or a board crate (a directory directly below {KERNEL}/boards/)",
                shown(dir)
            ));
        }
        let place = local.as_deref().map(|dir| format!(" in {}", shown(dir)));
        found.push((
            id,
            format!("package {name}{}", place.unwrap_or_default()),
            kind,
        ));
    }
    let Some(nodes) = metadata["resolve"]["nodes"].as_array() else {
        problems.push(format!(
            "{KERNEL} workspace: cargo metadata reports no resolution of the dependencies"
        ));
        return problems;
    };
    let package = |id: &Json| found.iter().find(|(other, ..)| *other == id);
    for node in nodes {
        let Some((_, from, Some(kind))) = package(&node["id"]) else {
            continue;
        };
        for dep in node["deps"].as_array().into_iter().flatten() {
            let to = package(&dep["pkg"]);
            let forbidden = match (kind, to.and_then(|(.., to)| *to)) {
                (Kind::Core | Kind::Abi, _) => true,
                (_, Some(to)) => !kind.allowed().contains(&to),
                (_, None) => false,
            };
            if !forbidden {
                continue;
            }
            let fallback = format!("package {}", dep["name"]);
            let to = to.map_or(fallback, |(_, to, _)| to.clone());
            // Each kind of the dependency, with the target that it is for.
            let mut kinds = Vec::new();
            for dep_kind in dep["dep_kinds"].as_array().into_iter().flatten() {
                let what = match dep_kind["kind"].as_str() {
                    None => "a normal",
                    Some("build") => "a build",
                    Some("dev") => "a development",
                    Some(_) => "a",
                };
                let target = dep_kind["target"].as_str();
                kinds.push((what, target.map(|target| format!(" for `{target}`"))));
            }
            if kinds.is_empty() {
                kinds.push(("a", None));
            }
            for (what, target) in kinds {
                problems.push(format!(
                    "{KERNEL} workspace: {from} has {what} dependency on {to}{}; {}",
                    target.unwrap_or_default(),
                    kind.rule()
                ));
            }
        }
    }
    problems
}

/// The tables of the root manifest of the kernel workspace, each with the
/// keys that it may hold.
const ROOT_TABLES: [(&str, &str); 5] = [
    (
        "package",
        "name version edition license publish description rust-version",
    ),
    ("workspace", "resolver members package"),
    ("lints", "rust"),
    ("profile", "release"),
    ("lib", "path"),
];

/// The kinds of the targets of the root package.
const ROOT_KINDS: [&str; 2] = ["lib", "test"];

/// The name of the package that the manifest `text` declares, if it has
/// `[package]`; an empty name when it has none.
pub fn root_package(text: &str) -> Result<Option<String>, String> {
    let table: Table = (text.parse()).map_err(|error| format!("not valid TOML: {error}"))?;
    let name = |package: &Value| {
        package
            .get("name")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string()
    };
    Ok(table.get("package").map(name))
}

/// The problems of the shape of the root manifest of the kernel workspace,
/// `manifest`, whose package has targets of the `kinds` that `cargo
/// metadata` reports, as `(kind, source)`, and the library `lib`, as its
/// path and text. A manifest without `[package]`, of a virtual workspace,
/// passes. With it, the package is `root` of the workspace `kernel`, with
/// only the tables and keys of [`ROOT_TABLES`], unsafe code forbidden, only
/// targets of [`ROOT_KINDS`], even among those that Cargo finds by itself,
/// and an unconditional `#![no_std]` in its library.
pub fn root_shape(
    [kernel, root]: [&str; 2],
    manifest: &str,
    kinds: &[(String, String)],
    lib: Option<(&str, &str)>,
) -> Vec<String> {
    let path = format!("{kernel}/Cargo.toml");
    let table: Table = match manifest.parse() {
        Ok(table) => table,
        Err(error) => return vec![format!("{path}: not valid TOML: {error}")],
    };
    let Some(package) = table.get("package") else {
        return Vec::new();
    };
    let mut problems = Vec::new();
    let name = package.get("name").and_then(Value::as_str).unwrap_or("");
    if name != root {
        problems.push(format!(
            "{path}: the root package is named `{name}`, not `{root}`"
        ));
    }
    for (key, value) in &table {
        let Some((_, keys)) = ROOT_TABLES.iter().find(|(table, _)| table == key) else {
            problems.push(format!("{path}: the root manifest may not have [{key}]"));
            continue;
        };
        let Some(value) = value.as_table() else {
            problems.push(format!("{path}: `{key}` is not a table"));
            continue;
        };
        let allowed = |inner: &&String| keys.split(' ').any(|allowed| allowed == inner.as_str());
        for inner in value.keys().filter(|inner| !allowed(inner)) {
            problems.push(format!(
                "{path}: the root manifest may not have {key}.{inner}"
            ));
        }
    }
    let unsafe_code = (table.get("lints"))
        .and_then(|lints| lints.get("rust"))
        .and_then(|rust| rust.get("unsafe_code"))
        .and_then(Value::as_str);
    if unsafe_code != Some("forbid") {
        problems.push(format!(
            "{path}: the root manifest must set lints.rust.unsafe_code = \"forbid\""
        ));
    }
    for (kind, source) in kinds
        .iter()
        .filter(|(kind, _)| !ROOT_KINDS.contains(&kind.as_str()))
    {
        let what = match kind.as_str() {
            "custom-build" => "a build script".to_string(),
            kind => format!("a target of the kind {kind}"),
        };
        problems.push(format!(
            "{path}: the root package may not have {what}, {source}"
        ));
    }
    let unconditional = |attr: &syn::Attribute| {
        matches!(attr.style, syn::AttrStyle::Inner(_))
            && matches!(&attr.meta, syn::Meta::Path(path) if path.is_ident("no_std"))
    };
    let no_std = |text| syn::parse_file(text).map(|file| file.attrs.iter().any(unconditional));
    match lib.map(|(lib, text)| (lib, no_std(text))) {
        None => problems.push(format!("{path}: the root package has no library")),
        Some((_, Ok(true))) => {}
        Some((lib, Ok(false))) => problems.push(format!(
            "{lib}: the library of the root package must have an unconditional #![no_std]"
        )),
        Some((lib, Err(error))) => problems.push(format!("{lib}: does not parse: {error}")),
    }
    problems
}

/// The problems of [`root_shape`] for the root manifest in `kernel`, a
/// resolved path of `ws`, and the package of `packages` whose manifest it is.
fn root_problems(packages: &[Json], kernel: &Path, ws: [&str; 2]) -> Vec<String> {
    let manifest = kernel.join("Cargo.toml");
    let text = |path: &Path| {
        fs::read_to_string(path).map_err(|error| format!("cannot read {}: {error}", path.display()))
    };
    let resolved = |value: &Json| value.as_str().and_then(|path| fs::canonicalize(path).ok());
    let below = |path: &Path| match path.strip_prefix(kernel) {
        Ok(below) => format!("{}/{}", ws[0], below.display()),
        Err(_) => path.display().to_string(),
    };
    let root = (packages.iter())
        .find(|package| resolved(&package["manifest_path"]) == Some(manifest.clone()));
    let targets = root
        .into_iter()
        .flat_map(|root| root["targets"].as_array().into_iter().flatten());
    let (mut kinds, mut lib) = (Vec::new(), None);
    for target in targets {
        let source = resolved(&target["src_path"]).unwrap_or_default();
        for kind in (target["kind"].as_array().into_iter().flatten()).filter_map(Json::as_str) {
            lib = lib.or_else(|| (kind == "lib").then(|| source.clone()));
            kinds.push((kind.to_string(), below(&source)));
        }
    }
    match (text(&manifest), lib.map(|lib| (below(&lib), text(&lib)))) {
        (Err(error), _) | (_, Some((_, Err(error)))) => vec![error],
        (Ok(toml), Some((lib, Ok(text)))) => root_shape(ws, &toml, &kinds, Some((&lib, &text))),
        (Ok(toml), None) => root_shape(ws, &toml, &kinds, None),
    }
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
    use serde_json::json;

    use super::*;
    use crate::scratch::Scratch;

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

    /// A path in this repository, which exists, as Cargo would print it.
    fn at(path: &str) -> Json {
        Json::from(repo::root().join(path).to_string_lossy().into_owned())
    }

    /// A package whose id is its name, with the given source, manifest and
    /// targets (kind and source), paths relative to the repository root.
    fn package(name: &str, source: Json, manifest: &str, targets: &[(&str, &str)]) -> Json {
        let targets: Vec<Json> = targets
            .iter()
            .map(|(kind, path)| json!({ "name": kind, "kind": [kind], "src_path": at(path) }))
            .collect();
        json!({ "name": name, "id": name, "source": source, "manifest_path": at(manifest), "targets": targets })
    }

    /// The member `m` of the kernel workspace.
    fn member(manifest: &str, targets: &[(&str, &str)]) -> Json {
        package("m", Json::Null, manifest, targets)
    }

    const LIB: [(&str, &str); 1] = [("lib", "kernel/abi/src/lib.rs")];

    fn local() -> Json {
        member("kernel/abi/Cargo.toml", &LIB)
    }

    /// The root package of the kernel workspace of this repository, as Cargo
    /// reports it.
    fn core_package() -> Json {
        let lib = [("lib", "kernel/src/lib.rs")];
        package(KERNEL_PACKAGE, Json::Null, "kernel/Cargo.toml", &lib)
    }

    /// The problems of a kernel workspace with the root `root`, whose
    /// members are its root package and `m`, and the given packages next to
    /// its root package.
    fn metadata_problems(root: &str, packages: &[Json]) -> Vec<String> {
        let packages = [&[core_package()], packages].concat();
        let members = ["m", KERNEL_PACKAGE];
        let metadata = json!({
            "workspace_root": at(root),
            "workspace_members": members,
            "packages": packages,
            "resolve": { "nodes": [] },
        });
        check_kernel_metadata(
            &metadata,
            &repo::root().join(KERNEL),
            [KERNEL, KERNEL_PACKAGE],
        )
    }

    /// The single problem of a kernel workspace with `extra` next to a local
    /// member.
    fn only_problem(extra: Json) -> String {
        let problems = metadata_problems(KERNEL, &[local(), extra]);
        assert_eq!(problems.len(), 1, "{problems:?}");
        problems[0].clone()
    }

    #[test]
    fn metadata_of_local_members_passes() {
        let targets = [
            ("lib", "kernel/abi/src/lib.rs"),
            ("test", "kernel/abi/src/lib.rs"),
        ];
        let tested = member("kernel/abi/Cargo.toml", &targets);
        assert_eq!(
            metadata_problems(KERNEL, &[local(), tested]),
            Vec::<String>::new()
        );
    }

    #[test]
    fn metadata_rejects_a_registry_package() {
        let registry = json!("registry+https://github.com/rust-lang/crates.io-index");
        let problem = only_problem(package("x", registry, "kernel/abi/Cargo.toml", &LIB));
        assert!(
            problem.contains("package \"x\" is not a member"),
            "{problem}"
        );
    }

    #[test]
    fn metadata_rejects_a_git_package() {
        let git = json!("git+https://example.com/x.git#0123abc");
        let problem = only_problem(package("x", git, "kernel/abi/Cargo.toml", &LIB));
        assert!(
            problem.contains("package \"x\" is not a member"),
            "{problem}"
        );
    }

    #[test]
    fn metadata_rejects_a_local_package_that_is_not_a_member() {
        let problem = only_problem(package("x", Json::Null, "kernel/abi/Cargo.toml", &LIB));
        assert!(
            problem.contains("package \"x\" is not a member"),
            "{problem}"
        );
    }

    #[test]
    fn metadata_rejects_a_manifest_outside_kernel() {
        let problem = only_problem(member("xtask/Cargo.toml", &LIB));
        assert!(problem.contains("has a manifest"), "{problem}");
    }

    #[test]
    fn metadata_rejects_a_build_script_outside_kernel() {
        let targets = [("custom-build", "xtask/src/main.rs")];
        let problem = only_problem(member("kernel/abi/Cargo.toml", &targets));
        assert!(problem.contains("xtask/src/main.rs"), "{problem}");
    }

    #[test]
    fn metadata_rejects_a_library_outside_kernel() {
        let targets = [("lib", "xtask/src/main.rs")];
        let problem = only_problem(member("kernel/abi/Cargo.toml", &targets));
        assert!(problem.contains("target \"lib\""), "{problem}");
    }

    #[test]
    fn metadata_rejects_a_workspace_root_other_than_kernel() {
        for root in ["", "kernel/abi"] {
            let problems = metadata_problems(root, &[local()]);
            assert_eq!(problems.len(), 1, "{problems:?}");
            assert!(problems[0].contains("the root"), "{problems:?}");
        }
    }

    #[test]
    fn metadata_rejects_a_path_that_does_not_exist() {
        let missing = [("lib", "kernel/abi/src/missing.rs")];
        let problem = only_problem(member("kernel/abi/Cargo.toml", &missing));
        assert!(problem.contains("missing.rs"), "{problem}");
    }

    #[test]
    fn metadata_without_packages_fails() {
        let metadata = json!({ "workspace_root": at(KERNEL), "workspace_members": [] });
        let problems = check_kernel_metadata(
            &metadata,
            &repo::root().join(KERNEL),
            [KERNEL, KERNEL_PACKAGE],
        );
        assert_eq!(problems.len(), 1, "{problems:?}");
    }

    /// A kernel workspace in a scratch directory, with its root package
    /// `krepi-kernel` in `kernel/` in the shape of the source layout and a
    /// manifest and a library in each directory of `dirs` below it, and the
    /// problems of [`check_kernel_metadata`] for it.
    struct Edges(Scratch);

    impl Edges {
        fn new(label: &str, dirs: &[&str]) -> Edges {
            let scratch = Scratch::new(label);
            scratch.write(
                "kernel/Cargo.toml",
                "[package]\nname = \"krepi-kernel\"\nversion = \"0.0.0\"\n\n\
                 [workspace]\nresolver = \"3\"\n\n[lints.rust]\nunsafe_code = \"forbid\"\n",
            );
            scratch.write("kernel/src/lib.rs", "#![no_std]\n");
            for dir in dirs {
                scratch.write(&format!("kernel/{dir}/Cargo.toml"), "");
                scratch.write(&format!("kernel/{dir}/src/lib.rs"), "");
            }
            Edges(scratch)
        }

        /// The kernel workspace in the scratch directory.
        fn kernel(&self) -> std::path::PathBuf {
            self.0.0.join(KERNEL)
        }

        /// The library package `name`, which is its id, in the directory
        /// `dir` below `kernel/`, empty for the root package.
        fn package(&self, name: &str, dir: &str) -> Json {
            let dir = self.kernel().join(dir);
            let path = |file: &str| Json::from(dir.join(file).to_string_lossy().into_owned());
            let lib = json!({ "name": name, "kind": ["lib"], "src_path": path("src/lib.rs") });
            json!({ "name": name, "id": name, "source": null, "manifest_path": path("Cargo.toml"), "targets": [lib] })
        }

        /// The problems of the workspace whose members are `packages`, the
        /// pairs of name and directory of [`Edges::package`], with the
        /// dependencies `deps`, each from a member on a member, of the kind
        /// that Cargo names (`null` for a normal one) and for the target.
        fn problems(
            &self,
            packages: &[(&str, &str)],
            deps: &[(&str, &str, Json, Json)],
        ) -> Vec<String> {
            let members: Vec<&str> = packages.iter().map(|(name, _)| *name).collect();
            let nodes: Vec<Json> = (members.iter())
                .map(|name| {
                    let deps: Vec<Json> = (deps.iter())
                        .filter(|(from, ..)| from == name)
                        .map(|(_, to, kind, target)| {
                            json!({ "name": to, "pkg": to, "dep_kinds": [{ "kind": kind, "target": target }] })
                        })
                        .collect();
                    json!({ "id": name, "deps": deps })
                })
                .collect();
            let packages: Vec<Json> = (packages.iter())
                .map(|(name, dir)| self.package(name, dir))
                .collect();
            let metadata = json!({
                "workspace_root": self.kernel().to_string_lossy(),
                "workspace_members": members,
                "packages": packages,
                "resolve": { "nodes": nodes },
            });
            check_kernel_metadata(&metadata, &self.kernel(), [KERNEL, KERNEL_PACKAGE])
        }
    }

    /// The crates of the source layout, two boards among them, by name and
    /// directory below `kernel/`.
    const CRATES: [(&str, &str); 5] = [
        ("krepi-kernel", ""),
        ("krepi-abi", "abi"),
        ("krepi-arch", "arch"),
        ("krepi-a", "boards/a"),
        ("krepi-b", "boards/b"),
    ];

    /// The one problem of [`CRATES`] with the dependency `dep`.
    fn edge_problem(label: &str, dep: (&str, &str, Json, Json)) -> String {
        let edges = Edges::new(label, &["abi", "arch", "boards/a", "boards/b"]);
        let problems = edges.problems(&CRATES, &[dep]);
        assert_eq!(problems.len(), 1, "{problems:?}");
        problems[0].clone()
    }

    #[test]
    fn edges_of_the_source_layout_pass() {
        let edges = Edges::new("edges", &["abi", "arch", "boards/a", "boards/b"]);
        let null = Json::Null;
        let allowed = [
            ("krepi-arch", "krepi-kernel", null.clone(), null.clone()),
            ("krepi-a", "krepi-arch", null.clone(), null.clone()),
            ("krepi-a", "krepi-kernel", json!("build"), null.clone()),
            ("krepi-b", "krepi-arch", json!("dev"), null.clone()),
            (
                "krepi-b",
                "krepi-kernel",
                null,
                json!("cfg(target_os = \"none\")"),
            ),
        ];
        assert_eq!(edges.problems(&CRATES, &allowed), Vec::<String>::new());
    }

    #[test]
    fn edges_reject_a_dependency_of_the_core() {
        let dep = ("krepi-kernel", "krepi-abi", json!("dev"), Json::Null);
        assert_eq!(
            edge_problem("core", dep),
            "kernel workspace: package \"krepi-kernel\" in kernel/ has a development dependency on \
             package \"krepi-abi\" in kernel/abi; the core depends on no crate"
        );
    }

    #[test]
    fn edges_reject_a_dependency_of_the_abi() {
        let dep = ("krepi-abi", "krepi-kernel", json!("build"), Json::Null);
        assert_eq!(
            edge_problem("abi", dep),
            "kernel workspace: package \"krepi-abi\" in kernel/abi has a build dependency on \
             package \"krepi-kernel\" in kernel/; the ABI crate depends on no crate"
        );
    }

    #[test]
    fn edges_reject_the_architecture_on_the_abi() {
        let dep = ("krepi-arch", "krepi-abi", Json::Null, Json::Null);
        assert_eq!(
            edge_problem("arch-abi", dep),
            "kernel workspace: package \"krepi-arch\" in kernel/arch has a normal dependency on \
             package \"krepi-abi\" in kernel/abi; the architecture crate depends only on the core"
        );
    }

    #[test]
    fn edges_reject_the_architecture_on_a_board() {
        // A normal dependency would make a cycle, which Cargo refuses.
        let dep = ("krepi-arch", "krepi-a", json!("dev"), Json::Null);
        assert_eq!(
            edge_problem("arch-board", dep),
            "kernel workspace: package \"krepi-arch\" in kernel/arch has a development dependency \
             on package \"krepi-a\" in kernel/boards/a; the architecture crate depends only on the \
             core"
        );
    }

    #[test]
    fn edges_reject_a_board_on_another_board() {
        let target = json!("cfg(target_os = \"none\")");
        let dep = ("krepi-a", "krepi-b", Json::Null, target);
        assert_eq!(
            edge_problem("boards", dep),
            "kernel workspace: package \"krepi-a\" in kernel/boards/a has a normal dependency on \
             package \"krepi-b\" in kernel/boards/b for `cfg(target_os = \"none\")`; a board crate \
             depends only on the architecture crate and the core"
        );
    }

    #[test]
    fn edges_reject_a_board_on_the_abi() {
        let dep = ("krepi-b", "krepi-abi", Json::Null, Json::Null);
        assert_eq!(
            edge_problem("board-abi", dep),
            "kernel workspace: package \"krepi-b\" in kernel/boards/b has a normal dependency on \
             package \"krepi-abi\" in kernel/abi; a board crate depends only on the architecture \
             crate and the core"
        );
    }

    #[test]
    fn edges_reject_a_package_outside_the_four_kinds() {
        let edges = Edges::new("kinds", &["tools", "boards/x/y"]);
        let packages = [
            ("krepi-kernel", ""),
            ("tools", "tools"),
            ("y", "boards/x/y"),
        ];
        let problem = |name: &str, dir: &str| {
            format!(
                "kernel workspace: package \"{name}\" is in kernel/{dir}, which is not the core \
                 (kernel/), the ABI crate (kernel/abi), the architecture crate (kernel/arch) or a \
                 board crate (a directory directly below kernel/boards/)"
            )
        };
        assert_eq!(
            edges.problems(&packages, &[]),
            [problem("tools", "tools"), problem("y", "boards/x/y")]
        );
    }

    /// The root package of the calibration workspace of this repository,
    /// in `dir`.
    fn calibration(dir: &str) -> Json {
        let lib = format!("{dir}/src/lib.rs");
        let manifest = format!("{dir}/Cargo.toml");
        package(
            "formal-calibration",
            Json::Null,
            &manifest,
            &[("lib", &lib)],
        )
    }

    #[test]
    fn edges_are_not_checked_in_the_calibration_layout() {
        // The calibration workspace: its root package depends on its member,
        // which is none of the four kinds of crate.
        let dir = "verification/qualification/calibration";
        let (member, lib) = (
            format!("{dir}/member/Cargo.toml"),
            format!("{dir}/member/src/lib.rs"),
        );
        let packages = [
            calibration(dir),
            package(
                "formal-calibration-member",
                Json::Null,
                &member,
                &[("lib", &lib)],
            ),
        ];
        let dep = json!({ "name": "formal_calibration_member", "pkg": "formal-calibration-member", "dep_kinds": [{ "kind": null, "target": null }] });
        let metadata = json!({
            "workspace_root": at(dir),
            "workspace_members": ["formal-calibration", "formal-calibration-member"],
            "packages": packages,
            "resolve": { "nodes": [
                { "id": "formal-calibration", "deps": [dep] },
                { "id": "formal-calibration-member", "deps": [] },
            ] },
        });
        let layout = [dir, "formal-calibration"];
        assert_eq!(
            check_kernel_metadata(&metadata, &repo::root().join(dir), layout),
            Vec::<String>::new()
        );
        // The same shape fails in the kernel workspace.
        let edges = Edges::new("calibration", &["member"]);
        let packages = [("krepi-kernel", ""), ("member", "member")];
        let dep = ("krepi-kernel", "member", Json::Null, Json::Null);
        assert_eq!(edges.problems(&packages, &[dep]).len(), 2);
    }

    #[test]
    fn the_path_dependencies_of_each_workspace_stay_inside_it() {
        let calibration = "verification/qualification/calibration";
        let scratch = Scratch::new("workspaces");
        // In each workspace, a path to a crate of its own and one to the other.
        let workspaces = [
            (KERNEL, format!("../../{calibration}/c")),
            (calibration, format!("../../../../{KERNEL}/c")),
        ];
        let paths = workspaces.each_ref().map(|(own, outside)| {
            let path = format!("{own}/a/Cargo.toml");
            let patch = format!("[patch.crates-io]\nc.path = \"{outside}\"\n");
            scratch.write(
                &path,
                &format!("[dependencies]\nb.path = \"../b\"\n\n{patch}"),
            );
            path
        });
        for (own, outside) in &workspaces {
            assert_eq!(
                kernel_dependency_problems(&scratch.0, &paths, own),
                Ok(vec![format!(
                    "{own}/a/Cargo.toml: [patch.crates-io] c has path `{outside}`; crates of the \
                     workspace {own}/ may only depend on paths inside it"
                )])
            );
        }
    }

    #[test]
    fn metadata_problems_name_the_workspace_that_they_check() {
        let dir = "verification/qualification/calibration";
        let outside = package("m", Json::Null, "kernel/abi/Cargo.toml", &LIB);
        let metadata = json!({
            "workspace_root": at(KERNEL),
            "workspace_members": ["formal-calibration", "m"],
            "packages": [calibration(dir), outside],
        });
        let layout = [dir, "formal-calibration"];
        assert_eq!(
            check_kernel_metadata(&metadata, &repo::root().join(dir), layout),
            [
                format!(
                    "{dir} workspace: the root {} does not resolve to {dir}/",
                    at(KERNEL)
                ),
                format!(
                    "{dir} workspace: package \"m\" has a manifest that does not resolve inside \
                     {dir}/: {}",
                    at("kernel/abi/Cargo.toml")
                ),
                format!(
                    "{dir} workspace: target \"lib\" of package \"m\" has a source that does not \
                     resolve inside {dir}/: {}",
                    at("kernel/abi/src/lib.rs")
                ),
            ]
        );
    }

    /// A root manifest of the kernel workspace in its shape.
    const ROOT: &str = "[package]\nname = \"krepi-kernel\"\nversion = \"0.1.0\"\nedition = \"2024\"\nlicense.workspace = true\npublish = false\ndescription = \"The core.\"\nrust-version = \"1.99\"\n\n[workspace]\nresolver = \"3\"\nmembers = [\"abi\"]\n\n[workspace.package]\nlicense = \"MIT\"\n\n[lib]\npath = \"src/lib.rs\"\n\n[lints.rust]\nunsafe_code = \"forbid\"\n\n[profile.release]\noverflow-checks = true\n";

    /// The library of the root package.
    const ROOT_LIB: &str = "//! The core.\n#![no_std]\n#![forbid(unsafe_code)]\n\npub fn f() {}\n";

    /// The problems of the shape of the root manifest `manifest`, whose
    /// package has the library [`ROOT_LIB`] and the further targets
    /// `kinds`.
    fn shape(manifest: &str, kinds: &[(&str, &str)]) -> Vec<String> {
        shape_with(manifest, kinds, ROOT_LIB)
    }

    fn shape_with(manifest: &str, kinds: &[(&str, &str)], lib: &str) -> Vec<String> {
        let kinds: Vec<(String, String)> =
            [("lib", "kernel/src/lib.rs"), ("test", "kernel/tests/t.rs")]
                .iter()
                .chain(kinds)
                .map(|(kind, source)| (kind.to_string(), source.to_string()))
                .collect();
        root_shape(
            [KERNEL, KERNEL_PACKAGE],
            manifest,
            &kinds,
            Some(("kernel/src/lib.rs", lib)),
        )
    }

    /// The problems of [`ROOT`] followed by `extra`.
    fn shape_after(extra: &str) -> Vec<String> {
        shape(&format!("{ROOT}\n{extra}"), &[])
    }

    #[test]
    fn a_root_manifest_in_its_shape_passes() {
        assert_eq!(shape(ROOT, &[]), Vec::<String>::new());
        // The root manifest and the library of this repository.
        let (manifest, lib) = (
            include_str!("../../kernel/Cargo.toml"),
            include_str!("../../kernel/src/lib.rs"),
        );
        assert_eq!(root_package(manifest), Ok(Some(KERNEL_PACKAGE.to_string())));
        let kinds = [("lib".to_string(), "kernel/src/lib.rs".to_string())];
        assert_eq!(
            root_shape(
                [KERNEL, KERNEL_PACKAGE],
                manifest,
                &kinds,
                Some(("kernel/src/lib.rs", lib))
            ),
            Vec::<String>::new()
        );
        // A virtual workspace has no root package, whatever it holds.
        let virtual_workspace = "[workspace]\nresolver = \"3\"\nmembers = [\"abi\"]\n\n\
                                 [profile.release]\noverflow-checks = true\n";
        assert_eq!(root_package(virtual_workspace), Ok(None));
        assert_eq!(
            root_shape([KERNEL, KERNEL_PACKAGE], virtual_workspace, &[], None),
            Vec::<String>::new()
        );
        assert_eq!(
            root_shape(
                [KERNEL, KERNEL_PACKAGE],
                "[workspace]\n\n[features]\nx = []\n",
                &[],
                None
            ),
            Vec::<String>::new()
        );
        assert_eq!(root_package(ROOT), Ok(Some(KERNEL_PACKAGE.to_string())));
    }

    #[test]
    fn a_root_package_of_another_name_fails() {
        let renamed = ROOT.replace("name = \"krepi-kernel\"", "name = \"kernel\"");
        assert_eq!(
            shape(&renamed, &[]),
            ["kernel/Cargo.toml: the root package is named `kernel`, not `krepi-kernel`"]
        );
        assert_eq!(root_package(&renamed), Ok(Some("kernel".to_string())));
    }

    #[test]
    fn a_root_manifest_with_a_dependency_table_fails() {
        assert_eq!(
            shape_after("[workspace.dependencies]\nkrepi-abi = { path = \"abi\" }\n"),
            ["kernel/Cargo.toml: the root manifest may not have workspace.dependencies"]
        );
        for table in ["dependencies", "dev-dependencies", "build-dependencies"] {
            assert_eq!(
                shape_after(&format!("[{table}]\nkrepi-abi = {{ path = \"abi\" }}\n")),
                [format!(
                    "kernel/Cargo.toml: the root manifest may not have [{table}]"
                )],
                "{table}"
            );
        }
    }

    #[test]
    fn a_root_manifest_with_target_tables_fails() {
        assert_eq!(
            shape_after("[target.'cfg(unix)'.dependencies]\nkrepi-abi = { path = \"abi\" }\n"),
            ["kernel/Cargo.toml: the root manifest may not have [target]"]
        );
    }

    #[test]
    fn a_root_manifest_with_features_fails() {
        assert_eq!(
            shape_after("[features]\ndefault = []\n"),
            ["kernel/Cargo.toml: the root manifest may not have [features]"]
        );
    }

    #[test]
    fn a_root_manifest_with_patches_fails() {
        assert_eq!(
            shape_after("[patch.crates-io]\nkrepi-abi = { path = \"abi\" }\n"),
            ["kernel/Cargo.toml: the root manifest may not have [patch]"]
        );
    }

    #[test]
    fn a_root_manifest_with_replacements_fails() {
        assert_eq!(
            shape_after("[replace]\n\"krepi-abi:0.1.0\" = { path = \"abi\" }\n"),
            ["kernel/Cargo.toml: the root manifest may not have [replace]"]
        );
    }

    #[test]
    fn a_root_package_with_a_binary_fails() {
        // Cargo finds `src/main.rs` by itself, and `cargo metadata` reports it.
        assert_eq!(
            shape(ROOT, &[("bin", "kernel/src/main.rs")]),
            [
                "kernel/Cargo.toml: the root package may not have a target of the kind bin, kernel/src/main.rs"
            ]
        );
        assert_eq!(
            shape_after("[[bin]]\nname = \"tool\"\npath = \"src/tool.rs\"\n"),
            ["kernel/Cargo.toml: the root manifest may not have [bin]"]
        );
    }

    #[test]
    fn a_root_package_with_an_example_fails() {
        assert_eq!(
            shape(ROOT, &[("example", "kernel/examples/e.rs")]),
            [
                "kernel/Cargo.toml: the root package may not have a target of the kind example, kernel/examples/e.rs"
            ]
        );
        assert_eq!(
            shape_after("[[example]]\nname = \"e\"\n"),
            ["kernel/Cargo.toml: the root manifest may not have [example]"]
        );
    }

    #[test]
    fn a_root_package_with_a_benchmark_fails() {
        assert_eq!(
            shape(ROOT, &[("bench", "kernel/benches/b.rs")]),
            [
                "kernel/Cargo.toml: the root package may not have a target of the kind bench, kernel/benches/b.rs"
            ]
        );
        assert_eq!(
            shape_after("[[bench]]\nname = \"b\"\n"),
            ["kernel/Cargo.toml: the root manifest may not have [bench]"]
        );
    }

    #[test]
    fn a_root_manifest_with_package_metadata_fails() {
        // Charon reads `[package.metadata.charon]`.
        assert_eq!(
            shape_after("[package.metadata.charon]\nextract_opaque_bodies = true\n"),
            ["kernel/Cargo.toml: the root manifest may not have package.metadata"]
        );
    }

    #[test]
    fn a_root_manifest_with_default_members_fails() {
        let manifest = ROOT.replace(
            "members = [\"abi\"]\n",
            "members = [\"abi\"]\ndefault-members = [\".\"]\n",
        );
        assert_eq!(
            shape(&manifest, &[]),
            ["kernel/Cargo.toml: the root manifest may not have workspace.default-members"]
        );
    }

    #[test]
    fn a_root_manifest_with_a_dev_profile_fails() {
        assert_eq!(
            shape_after("[profile.dev]\noverflow-checks = false\n"),
            ["kernel/Cargo.toml: the root manifest may not have profile.dev"]
        );
    }

    #[test]
    fn a_root_package_with_a_build_script_fails() {
        assert_eq!(
            shape(ROOT, &[("custom-build", "kernel/build.rs")]),
            ["kernel/Cargo.toml: the root package may not have a build script, kernel/build.rs"]
        );
    }

    #[test]
    fn a_root_manifest_that_does_not_forbid_unsafe_code_fails() {
        let manifest = ROOT.replace("unsafe_code = \"forbid\"", "unsafe_code = \"deny\"");
        let problem =
            "kernel/Cargo.toml: the root manifest must set lints.rust.unsafe_code = \"forbid\"";
        assert_eq!(shape(&manifest, &[]), [problem]);
        let manifest = ROOT.replace("[lints.rust]\nunsafe_code = \"forbid\"\n", "");
        assert_eq!(shape(&manifest, &[]), [problem]);
    }

    #[test]
    fn a_root_library_without_an_unconditional_no_std_fails() {
        let lib = ROOT_LIB.replace("#![no_std]", "#![cfg_attr(not(test), no_std)]");
        assert_eq!(
            shape_with(ROOT, &[], &lib),
            [
                "kernel/src/lib.rs: the library of the root package must have an unconditional #![no_std]"
            ]
        );
        let kinds = [("test".to_string(), "kernel/tests/t.rs".to_string())];
        assert_eq!(
            root_shape([KERNEL, KERNEL_PACKAGE], ROOT, &kinds, None),
            ["kernel/Cargo.toml: the root package has no library"]
        );
    }

    #[test]
    fn cargo_reports_the_targets_of_the_root_package_that_it_finds_by_itself() {
        let scratch = repository("root-package");
        scratch.write(
            "kernel/Cargo.toml",
            "[package]\nname = \"krepi-kernel\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n\
             [workspace]\nresolver = \"3\"\nmembers = [\"arch\", \"boards/a\"]\n\n\
             [lints.rust]\nunsafe_code = \"forbid\"\n",
        );
        scratch.write("kernel/src/lib.rs", "#![no_std]\n");
        scratch.lock();
        assert_eq!(check_kernel_workspace(&scratch.0), Vec::<String>::new());
        scratch.write("kernel/src/main.rs", "fn main() {}\n");
        scratch.write("kernel/build.rs", "fn main() {}\n");
        assert_eq!(
            check_kernel_workspace(&scratch.0),
            [
                "kernel/Cargo.toml: the root package may not have a target of the kind bin, kernel/src/main.rs",
                "kernel/Cargo.toml: the root package may not have a build script, kernel/build.rs"
            ]
        );
    }

    const MEMBER: &str = "[package]\nname = \"a\"\nedition = \"2024\"\n\n[dependencies]\nb = { path = \"../../arch\" }\n";

    /// A repository whose kernel workspace holds the board crate `a`, which
    /// depends on the architecture crate `b`, with the crate `outside` next
    /// to `kernel/`.
    fn repository(label: &str) -> Scratch {
        let scratch = Scratch::new(label);
        scratch.write(
            "kernel/Cargo.toml",
            "[workspace]\nresolver = \"3\"\nmembers = [\"arch\", \"boards/a\"]\n",
        );
        scratch.write("kernel/boards/a/Cargo.toml", MEMBER);
        scratch.write("kernel/boards/a/src/lib.rs", "");
        scratch.write(
            "kernel/arch/Cargo.toml",
            "[package]\nname = \"b\"\nedition = \"2024\"\n",
        );
        scratch.write("kernel/arch/src/lib.rs", "");
        // A workspace of its own, so that Cargo does not look for one in the
        // directories that hold the scratch directory.
        scratch.write(
            "outside/Cargo.toml",
            "[package]\nname = \"outside\"\nedition = \"2024\"\n\n[workspace]\n",
        );
        scratch.write("outside/src/lib.rs", "");
        scratch
    }

    #[test]
    fn cargo_accepts_a_kernel_workspace_of_its_own_crates() {
        let scratch = repository("local");
        scratch.lock();
        assert_eq!(check_kernel_workspace(&scratch.0), Vec::<String>::new());
    }

    #[test]
    fn cargo_accepts_the_kernel_workspace_through_a_symbolic_link() {
        let scratch = repository("linked");
        scratch.lock();
        let links = Scratch::new("links");
        let link = links.0.join("repository");
        std::os::unix::fs::symlink(&scratch.0, &link).expect("create a symbolic link");
        assert_eq!(check_kernel_workspace(&link), Vec::<String>::new());
    }

    #[test]
    fn cargo_finds_a_path_dependency_outside_kernel() {
        let scratch = repository("path");
        let text = format!("{MEMBER}outside = {{ path = \"../../../outside\" }}\n");
        scratch.write("kernel/boards/a/Cargo.toml", &text);
        scratch.lock();
        let problems = check_kernel_workspace(&scratch.0);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("package \"outside\" is not a member"),
            "{problems:?}"
        );
    }

    #[test]
    fn cargo_finds_a_member_outside_kernel() {
        let scratch = repository("member");
        scratch.write(
            "kernel/Cargo.toml",
            "[workspace]\nresolver = \"3\"\nmembers = [\"arch\", \"boards/a\", \"../outside\"]\n",
        );
        scratch.write(
            "outside/Cargo.toml",
            "[package]\nname = \"outside\"\nedition = \"2024\"\nworkspace = \"../kernel\"\n",
        );
        scratch.lock();
        let problems = check_kernel_workspace(&scratch.0);
        assert_eq!(problems.len(), 2, "{problems:?}");
        assert!(problems[0].contains("package \"outside\""), "{problems:?}");
    }

    #[test]
    fn cargo_finds_a_patch_from_outside_kernel() {
        let scratch = repository("patch");
        scratch.write(
            "kernel/Cargo.toml",
            "[workspace]\nresolver = \"3\"\nmembers = [\"arch\", \"boards/a\"]\n\n[patch.crates-io]\noutside = { path = \"../outside\" }\n",
        );
        scratch.write(
            "kernel/boards/a/Cargo.toml",
            &format!("{MEMBER}outside = \"0.0.0\"\n"),
        );
        scratch.lock();
        let problems = check_kernel_workspace(&scratch.0);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("package \"outside\" is not a member"),
            "{problems:?}"
        );
    }

    #[test]
    fn cargo_finds_a_crate_excluded_from_the_kernel_workspace() {
        let scratch = repository("excluded");
        scratch.write(
            "kernel/Cargo.toml",
            "[workspace]\nresolver = \"3\"\nmembers = [\"boards/a\"]\nexclude = [\"arch\"]\n",
        );
        scratch.lock();
        let problems = check_kernel_workspace(&scratch.0);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("package \"b\" is not a member"),
            "{problems:?}"
        );
    }

    #[test]
    fn cargo_finds_a_kernel_manifest_that_joins_another_workspace() {
        let scratch = repository("redirect");
        scratch.write(
            "kernel/Cargo.toml",
            "[package]\nname = \"k\"\nedition = \"2024\"\nworkspace = \"../other\"\n",
        );
        scratch.write("kernel/src/lib.rs", "");
        scratch.write(
            "other/Cargo.toml",
            "[workspace]\nresolver = \"3\"\nmembers = [\"../kernel\"]\n",
        );
        scratch.lock();
        let problems = check_kernel_workspace(&scratch.0);
        assert!(problems[0].contains("the root"), "{problems:?}");
        // The root manifest is a package's, out of its shape.
        assert_eq!(
            problems[1..],
            [
                "kernel/Cargo.toml: the root package is named `k`, not `krepi-kernel`",
                "kernel/Cargo.toml: the root manifest may not have package.workspace",
                "kernel/Cargo.toml: the root manifest must set lints.rust.unsafe_code = \"forbid\"",
                "kernel/src/lib.rs: the library of the root package must have an unconditional #![no_std]"
            ]
        );
    }

    #[test]
    fn cargo_accepts_a_build_script_inside_kernel() {
        let scratch = repository("build");
        scratch.write("kernel/arch/build.rs", "fn main() {}\n");
        scratch.lock();
        assert_eq!(check_kernel_workspace(&scratch.0), Vec::<String>::new());
    }

    #[test]
    fn cargo_finds_a_library_that_leaves_kernel_through_dot_dot() {
        let scratch = repository("dot-dot");
        let text = MEMBER.replace(
            "edition = \"2024\"\n",
            "edition = \"2024\"\n\n[lib]\npath = \"../../../outside/src/lib.rs\"\n",
        );
        scratch.write("kernel/boards/a/Cargo.toml", &text);
        scratch.lock();
        let problems = check_kernel_workspace(&scratch.0);
        assert_eq!(problems.len(), 1, "{problems:?}");
        // Cargo prints the path below kernel/boards/a, so only the resolved
        // path shows that it leaves kernel/.
        assert!(
            problems[0].contains("kernel/boards/a/../../../outside/src/lib.rs"),
            "{problems:?}"
        );
    }

    #[test]
    fn cargo_fails_closed_on_a_registry_crate_it_cannot_resolve_offline() {
        let scratch = repository("registry");
        scratch.lock();
        let text = format!("{MEMBER}krepi-no-such-crate = \"1\"\n");
        scratch.write("kernel/boards/a/Cargo.toml", &text);
        let problems = check_kernel_workspace(&scratch.0);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("no matching package named `krepi-no-such-crate`"),
            "{problems:?}"
        );
    }

    #[test]
    fn cargo_fails_closed_on_a_stale_lock_file() {
        let scratch = repository("stale");
        scratch.lock();
        scratch.write(
            "kernel/arch/Cargo.toml",
            "[package]\nname = \"b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        );
        let problems = check_kernel_workspace(&scratch.0);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].contains("cannot update the lock file"),
            "{problems:?}"
        );
    }
}
