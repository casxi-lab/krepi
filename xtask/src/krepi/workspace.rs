//! The workspaces of krepi: their names, and the crates of the kernel
//! workspace with the dependencies that each kind of them may have, which the
//! `manifests` step checks in the checkout and the proof gate in its export.

use std::fs;
use std::path::Path;

use serde_json::Value as Json;

use crate::common::workspace::{check_kernel_metadata, kernel_metadata};

/// The kernel workspace. Its crates may only reach paths inside it.
pub const KERNEL: &str = "kernel";

/// The root package of the kernel workspace, which its root manifest
/// declares once the workspace has one.
pub const KERNEL_PACKAGE: &str = "krepi-kernel";

/// The user-space workspace.
pub const USER: &str = "user";

/// The ABI crate: the only kernel-workspace crate that user space may use.
pub const ABI: &str = "kernel/abi";

/// Resolves the kernel workspace below `root` with [`kernel_metadata`] and
/// checks what Cargo reports.
pub fn check_kernel_workspace(root: &Path) -> Vec<String> {
    let workspace = [KERNEL, KERNEL_PACKAGE];
    match kernel_metadata(root, KERNEL) {
        Ok(metadata) => {
            check_kernel_metadata(&metadata, &root.join(KERNEL), workspace, edge_problems)
        }
        Err(problem) => vec![problem],
    }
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
/// or a renaming leads to a member is seen as well. Another `workspace`,
/// that of the calibration, has no such layout and no such problem.
pub fn edge_problems(
    metadata: &Json,
    members: &[Json],
    kernel: &Path,
    workspace: [&str; 2],
) -> Vec<String> {
    let mut problems = Vec::new();
    if workspace != [KERNEL, KERNEL_PACKAGE] {
        return problems;
    }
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

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;
    use crate::common::repo;
    use crate::common::scratch::Scratch;
    use crate::common::workspace::{kernel_dependency_problems, root_package, root_shape};
    use crate::krepi::PROJECT;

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
            edge_problems,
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
            edge_problems,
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
            check_kernel_metadata(
                &metadata,
                &self.kernel(),
                [KERNEL, KERNEL_PACKAGE],
                PROJECT.edges,
            )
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
    fn the_production_layout_of_the_gate_has_the_names_of_krepi() {
        let layout = crate::formal::Layout::PRODUCTION;
        let names = [layout.kernel, layout.package, layout.user];
        assert_eq!(names, [KERNEL, KERNEL_PACKAGE, USER]);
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
            check_kernel_metadata(&metadata, &repo::root().join(dir), layout, PROJECT.edges),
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
            check_kernel_metadata(&metadata, &repo::root().join(dir), layout, edge_problems),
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
            include_str!("../../../kernel/Cargo.toml"),
            include_str!("../../../kernel/src/lib.rs"),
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
    fn cargo_finds_an_edge_that_the_source_layout_forbids() {
        let scratch = repository("edge");
        let arch = "[package]\nname = \"b\"\nedition = \"2024\"\n\n[dev-dependencies]\na = { path = \"../boards/a\" }\n";
        scratch.write("kernel/arch/Cargo.toml", arch);
        scratch.lock();
        let edge = "kernel workspace: package \"b\" in kernel/arch has a development dependency on \
                    package \"a\" in kernel/boards/a; the architecture crate depends only on the core";
        assert_eq!(check_kernel_workspace(&scratch.0), [edge]);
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
