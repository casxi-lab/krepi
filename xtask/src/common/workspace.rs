//! The rules of the dependencies and of the root package of a kernel
//! workspace, which the `manifests` step checks in the checkout and the proof
//! gate in its export. The caller names the workspace.

use std::fs;
use std::path::Path;
use std::process::Command;

use serde_json::Value as Json;
use toml::{Table, Value};

use super::command::cargo;
use super::repo;

/// The dependency edges that a source layout forbids: their problems in what
/// `cargo metadata` reports, with the members among its packages, the
/// resolved directory of the workspace, and the workspace with its root
/// package.
pub type Edges = fn(&Json, &[Json], &Path, [&str; 2]) -> Vec<String>;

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
/// workspace `kernel` depends on paths inside it alone.
pub(crate) fn check_dependencies(
    path: &str,
    table: &Table,
    kernel: &str,
    problems: &mut Vec<String>,
) {
    let dir = repo::parent(path);
    if !repo::is_within(dir, kernel) {
        return;
    }
    for (entry, relative) in dependency_paths(table) {
        let resolved = repo::join(dir, &relative);
        if !resolved.is_some_and(|target| repo::is_within(&target, kernel)) {
            problems.push(format!(
                "{path}: {entry} has path `{relative}`; crates of the workspace {kernel}/ may only \
                 depend on paths inside it"
            ));
        }
    }
}

/// The problems of the path dependencies of the manifests of the kernel
/// workspace `kernel` of a layout among `paths`, read below `root`, as
/// the `manifests` step finds those of the checkout.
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
    let program = cargo();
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

/// Problems in what `cargo metadata` reports for the kernel workspace in
/// `kernel`, `workspace` with its root package: its root must be `kernel`,
/// and every package must be a member of it, with its manifest and the
/// sources of its targets inside `kernel`; and the problems of
/// [`root_shape`] in its root manifest, and then those of `edges`. Paths
/// are compared with symbolic links resolved; a path that cannot be resolved
/// is a problem. Each problem names the directory of the workspace.
pub fn check_kernel_metadata(
    metadata: &Json,
    kernel: &Path,
    workspace: [&str; 2],
    edges: Edges,
) -> Vec<String> {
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
    problems.extend(edges(metadata, members, &kernel, workspace));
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
