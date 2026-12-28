//! `cargo xtask formal check`: the inventory of the production functions of
//! the kernel workspace against the proof targets and `verification/open.json`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::ExitCode;

use clap::{Arg, ArgAction};
use serde_json::{Value as Json, json};

use super::lanes::{self, Home, Homes};
use super::registry::Target;
use super::{Layout, classify, guard, lean, mutants, premises, registry, storage, waiver};
use crate::common::repo::{self, Tree};
use crate::common::sources::{Inventory, Problems, inventory, roots};
use crate::common::workspace;

/// The columns and kinds of open obligations and the words of verified states.
const COLUMNS: [&str; 5] = ["Obligation", "Kind", "Verified state", "Carrier", "Stage"];
const KINDS: [&str; 5] = ["code", "unsafe", "assembly", "mmio", "register-state"];
const STATES: [&str; 4] = ["Reads and writes", "Reads", "Writes", "Neither"];

/// The entry of `open.json` that the cells of a row of `contract` give.
fn obligation(cells: &[&str], kernel: &str, contract: &str) -> Result<Json, String> {
    let [item, kind, state, carrier, stage, ..] = cells[..] else {
        return Err(format!("{} cells", cells.len()));
    };
    let code = |cell: &str| Some(cell.strip_prefix('`')?.split_once('`')?.0.to_owned());
    let [item, kind] = [item, kind].map(|cell| code(cell).unwrap_or_default());
    let stage = stage.trim_matches('`');
    let leads = |word: &&str| state == *word || state.starts_with(&format!("{word} "));
    let verified_state = STATES.into_iter().find(leads).map(str::to_lowercase);
    let entry = json!({"item": item, "kind": kind, "verified_state": verified_state, "carrier": carrier, "stage": stage, "contract": contract});
    let (blank, file) = (["", "-"], item.split('#').next().unwrap_or_default());
    let column = match () {
        _ if file == kernel || !repo::is_within(file, kernel) => "obligation",
        _ if !KINDS.contains(&kind.as_str()) => "kind",
        _ if verified_state.is_none() && !blank.contains(&state) => "verified state",
        _ if blank.contains(&carrier) => "carrier",
        _ if version(stage).is_none() => "stage",
        _ => return Ok(entry),
    };
    Err(format!("the {column} cell is malformed"))
}

/// The release `MAJOR.MINOR` that `text` names.
fn version(text: &str) -> Option<(u32, u32)> {
    let (major, minor) = text.split_once('.')?;
    let digits = (major.bytes().chain(minor.bytes())).all(|b| b.is_ascii_digit());
    digits.then_some((major.parse().ok()?, minor.parse().ok()?))
}

/// The entries of `open.json` from the `Open obligations` of the contracts.
pub fn obligations(tree: &Tree, layout: &Layout) -> (Vec<Json>, Problems) {
    let (mut obligations, mut problems) = (Vec::new(), BTreeSet::new());
    for (path, text) in tree.texts() {
        let below = path.strip_prefix(layout.contracts).unwrap_or_default();
        let parts: Vec<&str> = below.split('/').collect();
        if !matches!(parts[..], ["", _, _, "contract.md"]) {
            continue;
        }
        let mut sections = text.split("\n## ");
        let section = sections.find_map(|s| s.strip_prefix("Open obligations\n"));
        let (lines, mut width) = (section.into_iter().flat_map(str::lines), None);
        for (row, line) in lines.filter(|line| line.starts_with('|')).enumerate() {
            let cells: Vec<&str> = line.trim_matches('|').split('|').map(str::trim).collect();
            let header = *width.get_or_insert(cells.len());
            let entry = match row {
                0 if !cells.starts_with(&COLUMNS) => Err("wrong columns".into()),
                _ if cells.len() != header => Err(format!("{} cells", cells.len())),
                0 | 1 => continue,
                _ => obligation(&cells, layout.kernel, path),
            };
            match entry {
                Ok(entry) => obligations.push(entry),
                Err(problem) => _ = problems.insert(format!("{path}: row {}: {problem}", row + 1)),
            }
        }
    }
    obligations.sort_by(|a, b| a["item"].as_str().cmp(&b["item"].as_str()));
    let pairs = obligations.windows(2);
    let twice = pairs.filter(|pair| pair[0]["item"] == pair[1]["item"]);
    problems.extend(twice.map(|pair| format!("{}: listed twice", pair[0]["item"])));
    (obligations, problems)
}

/// The text of `verification/open.json` for the entries `obligations`, with
/// its `description`.
pub fn open_json(description: &str, obligations: &[Json]) -> String {
    let open = json!({"schema": 1, "description": description, "entries": obligations});
    serde_json::to_string_pretty(&open).expect("JSON") + "\n"
}

/// The hand-written modules of the Lake project of `layout` that `tree`
/// tracks, the Lean files below its namespace, by name, each with its home:
/// the qualification job below `<namespace>/Qualification/`, the component
/// `<component>` in a directory `<namespace>/<layer>/<component>/` of a
/// layer of [`lanes::LAYERS`], and otherwise the lane of the shared modules.
pub fn homes(tree: &Tree, layout: &Layout) -> Homes {
    let below = format!("{}/{}/", layout.project, layout.namespace);
    let lean = |path: &str| {
        Some(
            path.strip_prefix(&below)?
                .strip_suffix(".lean")?
                .to_string(),
        )
    };
    let files = tree.entries().filter_map(|(path, _)| lean(path));
    let home = |file: &str| match file.split('/').collect::<Vec<_>>()[..] {
        ["Qualification", _, ..] => Home::Qualification,
        [layer, component, _, ..] if lanes::LAYERS.split(' ').any(|l| l == layer) => {
            Home::Component(component.to_string())
        }
        _ => Home::Shared,
    };
    let module = |file: &str| format!("{}.{}", layout.namespace, file.replace('/', "."));
    files.map(|file| (module(&file), home(&file))).collect()
}

/// The hand-written `modules` that hold no planned statement of `statements`
/// and reach the module of one through their imports, each with a shortest
/// path: the base round builds them with `--wfail`, and so refuses the
/// `sorry` of the planned module.
fn planned_imports(modules: &premises::Modules, statements: &[guard::Statement]) -> Vec<String> {
    let planned = (statements.iter()).filter(|s| s.state == guard::State::Planned);
    let planned = BTreeSet::from_iter(planned.map(|s| s.module.as_str()));
    if planned.is_empty() {
        return Vec::new();
    }
    let others = modules
        .iter()
        .filter(|(m, _)| !planned.contains(m.as_str()));
    let imports = |text: &str| guard::header_imports(&lean::tokens(text)).1;
    let others = Vec::from_iter(others.map(|(m, text)| (m.as_str(), imports(text))));
    // The import by which each module reaches a planned one. Each pass adds
    // the modules that are one import further away, until none is added.
    let mut next: BTreeMap<&str, &str> = BTreeMap::new();
    loop {
        let reaches = |m: &&str| planned.contains(m) || next.contains_key(m);
        let new = others
            .iter()
            .filter(|(module, _)| !next.contains_key(module));
        let new = new.filter_map(|(module, imports)| {
            Some((*module, imports.iter().map(String::as_str).find(reaches)?))
        });
        let new = Vec::from_iter(new);
        if new.is_empty() {
            break;
        }
        next.extend(new);
    }
    let path = |module: &&str| {
        let path = std::iter::successors(Some(*module), |module| next.get(module).copied());
        let path = Vec::from_iter(path).join(" imports ");
        format!("{path}, the module of a planned statement")
    };
    next.keys().map(path).collect()
}

/// Checks the tracked files of `tree` with the `roots` of the kernel targets,
/// with the shard plan, the budget of each shard and the lanes.
pub fn check(tree: &Tree, roots: &[(String, bool)], layout: &Layout) -> (String, Problems) {
    let (inventory, mut problems) = inventory(tree, roots, layout.kernel);
    let text = |path: &str| tree.text(path).ok_or(format!("{path} is not tracked"));
    let registries = text(layout.registry).and_then(|t| registry::check(t, text(layout.models)?));
    let (targets, refused) = match registries {
        Ok((registry, refused)) => (registry.targets, refused),
        Err(problem) => (Vec::new(), vec![problem]),
    };
    let (plan_problems, missing) = match text(layout.shards) {
        Ok(plan) => storage::check(layout.shards, plan, &targets, text(layout.lanes).ok()),
        Err(problem) => (vec![problem], Vec::new()),
    };
    problems.extend(plan_problems);
    let homes = homes(tree, layout);
    let lanes = text(layout.lanes).map(|t| lanes::check(layout.lanes, t, &homes, &targets));
    problems.extend(lanes.unwrap_or_else(|problem| vec![problem]));
    let mut modules = premises::Modules::new();
    for module in homes.keys() {
        let path = format!("{}/{}", layout.project, lean::module_file(module));
        match tree.text(&path) {
            Some(text) => modules.extend([(module.clone(), text.to_string())]),
            None => problems.extend([format!("{path}: not a UTF-8 regular file")]),
        }
    }
    match text(layout.statements).and_then(|t| guard::load_statements(t, layout)) {
        Ok(file) => {
            let statements = &file.statements;
            problems.extend(premises::problems(layout, &modules, &targets, statements));
            problems.extend(planned_imports(&modules, statements));
        }
        Err(problem) => problems.extend([problem]),
    }
    let axioms = text(layout.axioms).and_then(registry::axiom_rules);
    let axioms = axioms.unwrap_or_else(|problem| vec![problem]);
    problems.extend(
        axioms
            .into_iter()
            .map(|problem| format!("{}: {problem}", layout.axioms)),
    );
    let waivers = waiver::parse(tree.text(layout.waivers), &targets).err();
    problems.extend(waivers.map(|problem| format!("{}: {problem}", layout.waivers)));
    let mut keys = BTreeSet::new();
    for target in &targets {
        let lists = [("proves", &target.proves), ("unclosed", &target.unclosed)];
        for (list, entries) in lists {
            for key in entries {
                keys.insert(key.clone());
                let stale = !inventory.functions.contains(key);
                let name = &target.name;
                problems.extend(
                    stale.then(|| {
                        format!("target {name}: {key} of {list} is no production function")
                    }),
                );
            }
        }
        problems.extend(classify::derived_problems(target, &inventory));
    }
    let (lists, uncovered, untried) = mutants::list_problems(tree, layout, &targets);
    problems.extend(lists);
    // A layout without open obligations reads no contract.
    let (obligations, tables) = match layout.open {
        "" => (Vec::new(), Problems::new()),
        _ => obligations(tree, layout),
    };
    problems.extend(refused.into_iter().chain(tables));
    let mut items = Vec::new();
    for entry in &obligations {
        let field = |name: &str| entry[name].as_str().unwrap_or_default();
        let (item, stage) = (field("item"), field("stage"));
        let limit = layout.stage_limit;
        let late = version(stage) > version(limit);
        problems.extend(late.then(|| format!("{item}: stage {stage}, later than {limit}")));
        let silent = field("kind") == "unsafe" && entry["verified_state"].is_null();
        problems.extend(silent.then(|| format!("{item}: unsafe without a verified state")));
        items.push(item);
    }
    let open = || open_json(layout.open_description, &obligations);
    if !layout.open.is_empty() && tree.text(layout.open) != Some(open().as_str()) {
        problems.insert(format!("{}: not what the contracts give", layout.open));
    }
    for key in &inventory.functions {
        let file = key.split('#').next().unwrap_or_default();
        let has = |item: &&str| *item == key || !item.contains('#') && repo::is_within(file, item);
        let open = !keys.contains(key) && !items.iter().any(has);
        problems.extend(open.then(|| format!("{key}: no target and no open obligation")));
    }
    let (files, functions) = (inventory.reached.len(), inventory.functions.len());
    let (derived, open) = (inventory.derived.len(), obligations.len());
    let mut read = unclosed(&targets, &inventory);
    read.push_str(&format!(
        "{files} files, {functions} functions, {derived} derived, {open} open"
    ));
    if !uncovered.is_empty() {
        let uncovered = Vec::from_iter(uncovered).join(", ");
        read.push_str(&format!(
            "; survivors that no theorem covers in {uncovered}"
        ));
    }
    if !missing.is_empty() {
        let missing = missing.join(", ");
        read.push_str(&format!("; the shard plan has no entry for {missing}"));
    }
    for left in untried {
        read.push_str(&format!("; {left}"));
    }
    (read, problems)
}

/// A line for each formal target of `targets` with functions in `unclosed`:
/// those whose bodies it translates and those that it cuts, about none of
/// which it has a theorem.
fn unclosed(targets: &[Target], inventory: &Inventory) -> String {
    let formal = |target: &&Target| target.state == registry::State::Formal;
    let line = |target: &Target| {
        let cut = |key: &&String| classify::is_cut(target, key, inventory);
        let (cut, translated): (Vec<_>, Vec<_>) = target.unclosed.iter().partition(cut);
        let listed = [("translated", translated), ("cut", cut)].into_iter();
        let listed = listed
            .filter(|(_, keys)| !keys.is_empty())
            .map(|(how, keys)| {
                let keys = Vec::from_iter(keys.into_iter().map(String::as_str));
                format!("{how}: {}", keys.join(", "))
            });
        let listed = Vec::from_iter(listed).join("; ");
        format!("target {} has no theorem about: {listed}\n", target.name)
    };
    let left = targets.iter().filter(formal);
    left.filter(|t| !t.unclosed.is_empty()).map(line).collect()
}

/// The command line of `cargo xtask formal check`, with the text `about`.
pub fn cli(about: &'static str) -> clap::Command {
    let write = Arg::new("write").long("write").action(ArgAction::SetTrue);
    let write = write.help("First write verification/open.json, unless a table is malformed");
    let calibration = clap::arg!(--calibration "Check the calibration target");
    clap::Command::new("check")
        .about(about)
        .args([write, calibration])
}

/// `cargo xtask formal check` in `root`; with `write`, it first writes
/// `open.json` unless a table is malformed. It exits with 1 on any problem,
/// and lists the formal targets that the shard plan has no entry for, which
/// are no problem.
pub fn command(root: &Path, layout: &Layout, write: bool) -> ExitCode {
    let checked = || -> Result<_, String> {
        let (mut tree, open) = (Tree::load(root)?, root.join(layout.open));
        let (obligations, tables) = obligations(&tree, layout);
        if write && tables.is_empty() && !layout.open.is_empty() {
            let written = fs::write(&open, open_json(layout.open_description, &obligations));
            written.map_err(|error| format!("{}: {error}", open.display()))?;
            tree = Tree::load(root)?;
        }
        let roots = roots(
            &workspace::kernel_metadata(root, layout.kernel)?,
            layout.kernel,
        )?;
        Ok(check(&tree, &roots, layout))
    };
    let (read, problems) = checked().unwrap_or_else(|e| (String::new(), BTreeSet::from([e])));
    for problem in &problems {
        println!("FAILED {problem}");
    }
    println!("{read}; {} problems", problems.len());
    ExitCode::from(u8::from(!problems.is_empty()))
}

/// The problems of the runs of the list of survivors `list`, which `cargo
/// xtask formal check` reports with it: runs of other than one CI run, and
/// an operator that is neither in one run without a part nor alone in the
/// `k` runs of its parts `1/k` to `k/k`.
pub fn runs_problems(list: &mutants::List) -> Vec<String> {
    let ids = BTreeSet::from_iter(list.runs.iter().map(|run| &run.run_id));
    let count = ids.len();
    let mut problems =
        Vec::from_iter((count != 1).then(|| format!("its runs are of {count} CI runs, not one")));
    for operator in BTreeSet::from_iter(list.runs.iter().flat_map(|run| &run.operators)) {
        let runs =
            Vec::from_iter((list.runs.iter()).filter(|run| run.operators.contains(operator)));
        let mut parts = Vec::from_iter(runs.iter().map(|run| run.part.clone()));
        parts.sort();
        let k = runs.len();
        let split = Vec::from_iter((1..=k).map(|i| Some(format!("{i}/{k}"))));
        let alone = runs.iter().all(|run| run.operators.len() == 1);
        if parts != [None] && (parts != split || !alone) {
            let parts = Vec::from_iter(parts.iter().map(|part| part.as_deref().unwrap_or("none")));
            let (parts, whole) = (parts.join(", "), format!("1/{k} to {k}/{k}"));
            problems.push(format!(
                "the runs of the operator {operator} are neither one without a part nor its parts {whole} alone: {parts}"
            ));
        }
    }
    problems
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;
    use crate::common::sources::tests::{DERIVES, LIB, roots};

    const LAYOUT: Layout = Layout::PRODUCTION;

    /// The contract of the fixture component.
    const CONTRACT: &str = "docs/domains/memory/demo/contract.md";

    const NO_TARGETS: &str = "{\"schema\": 3, \"specifications\": [], \"targets\": []}\n";

    const NO_AXIOMS: &str = "{\"schema\": 1, \"axioms\": []}\n";

    const NO_MODELS: &str = "{\"schema\": 1, \"models\": []}\n";

    const NO_PARTS: &str = "{\"schema\": 1, \"parts\": []}\n";

    const NO_STATEMENTS: &str = "{\"schema\": 1, \"hash\": \"0000000000000000000000000000000000000000\", \"statements\": []}\n";

    /// The lanes of the fixture: the lane `a` of the component `A`, the
    /// module of its formal targets.
    const LANES: &str =
        "{\"schema\": 1, \"lanes\": [{\"name\": \"a\", \"components\": [\"A\"]}]}\n";

    /// A tree of `files` with empty registries and shard plan, the lanes
    /// [`LANES`] and, unless `files` holds one, the `verification/open.json`
    /// that its contracts give.
    fn tree(files: &[(&str, &str)]) -> Tree {
        let mut tree = Tree::from_files(&[
            (LAYOUT.registry, NO_TARGETS),
            (LAYOUT.models, NO_MODELS),
            (LAYOUT.shards, NO_PARTS),
            (LAYOUT.lanes, LANES),
            (LAYOUT.statements, NO_STATEMENTS),
        ]);
        tree.insert(
            LAYOUT.axioms,
            repo::Entry::File(NO_AXIOMS.as_bytes().to_vec()),
        );
        for (path, text) in files {
            tree.insert(path, repo::Entry::File(text.as_bytes().to_vec()));
        }
        if !tree.exists(LAYOUT.open) {
            let open = open_json(LAYOUT.open_description, &obligations(&tree, &LAYOUT).0);
            tree.insert(LAYOUT.open, repo::Entry::File(open.into_bytes()));
        }
        tree
    }

    /// The problems of the check of [`tree`] of `files`, with the root
    /// [`LIB`].
    fn problems(files: &[(&str, &str)]) -> Vec<String> {
        check(&tree(files), &roots(&[]), &LAYOUT)
            .1
            .into_iter()
            .collect()
    }

    /// A contract whose table of open obligations has `rows`, followed by
    /// another section with a table.
    fn contract(rows: &[&str]) -> String {
        format!(
            "# Demo\n\n## Open obligations\n\n| Obligation | Kind | Verified state | Carrier | Stage |\n| --- | --- | --- | --- | --- |\n{}\n\n## References\n\n| Not | An | Obligation |\n| --- | --- | --- |\n| a | b | c |\n",
            rows.join("\n")
        )
    }

    /// The open obligations of the contracts in `files`, and their problems.
    fn obligations_of(files: &[(&str, &str)]) -> (Vec<Json>, Vec<String>) {
        let (obligations, problems) = obligations(&Tree::from_files(files), &LAYOUT);
        (obligations, problems.into_iter().collect())
    }

    #[test]
    fn a_file_that_does_not_parse_fails() {
        let problems = problems(&[(LIB, DERIVES)]);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0].starts_with("kernel/demo/src/lib.rs: does not parse: "),
            "{problems:?}"
        );
    }

    #[test]
    fn a_production_function_outside_targets_and_open_json_fails() {
        let lib = (LIB, "pub fn f() {}\n");
        assert_eq!(
            problems(&[lib]),
            ["kernel/demo/src/lib.rs#f: no target and no open obligation"]
        );
        for list in ["proves", "unclosed"] {
            let targets = format!(
                r#"{{"schema": 3, "targets": [{{"name": "a", "state": "planned", "{list}": ["kernel/demo/src/lib.rs#f"]}}]}}"#
            );
            assert_eq!(
                problems(&[lib, (LAYOUT.registry, &targets)]),
                Vec::<String>::new(),
                "{list}"
            );
        }
        let row =
            |item: &str| format!("| `{item}` | `code` | - | The planned target demo-entry | 0.2 |");
        for item in [
            "kernel/demo/src/lib.rs#f",
            "kernel/demo/src",
            "kernel/demo/src/lib.rs",
        ] {
            assert_eq!(
                problems(&[lib, (CONTRACT, &contract(&[&row(item)]))]),
                Vec::<String>::new(),
                "{item}"
            );
        }
        for item in ["kernel/demo/src/lib.rs#g", "kernel/demo/sr"] {
            assert_eq!(
                problems(&[lib, (CONTRACT, &contract(&[&row(item)]))]).len(),
                1,
                "{item}"
            );
        }
    }

    #[test]
    fn the_rules_and_the_stale_entries_of_the_registries_fail_the_check() {
        let lib = (
            LIB,
            "#[derive(Clone)]\npub struct S;\npub fn f() {}\npub fn g() {}\n",
        );
        let targets = r#"{"schema": 3, "targets": [{"name": "a", "state": "planned",
            "proves": ["kernel/demo/src/lib.rs#f", "kernel/demo/src/lib.rs#gone"],
            "unclosed": ["kernel/demo/src/lib.rs#g", "kernel/demo/src/lib.rs#f"],
            "derived": ["kernel/demo/src/lib.rs#S::clone", "kernel/demo/src/lib.rs#S::eq"]}]}"#;
        let axioms = r#"{"schema": 1, "axioms": [{"name": "Aeneas.ax", "source": "Aeneas.Std"}]}"#;
        assert_eq!(
            problems(&[lib, (LAYOUT.registry, targets), (LAYOUT.axioms, axioms)]),
            [
                "target a: derived entry kernel/demo/src/lib.rs#S::eq matches no #[derive] attribute in kernel/demo/src/lib.rs",
                "target a: kernel/demo/src/lib.rs#f is in proves and in unclosed",
                "target a: kernel/demo/src/lib.rs#gone of proves is no production function",
                "verification/axioms.json: axiom Aeneas.ax has no reason",
            ]
        );
        // A formal target with the obligation, theorem and mutant that it
        // needs.
        let targets = r#"{"schema": 3, "targets": [{"name": "a", "module": "A", "start_from": ["f"],
            "proves": ["kernel/demo/src/lib.rs#f"], "unclosed": ["kernel/demo/src/lib.rs#g"],
            "obligations": [{"id": "o", "theorems": ["T.t"]}],
            "mutants": [{"name": "m", "file": "kernel/demo/src/lib.rs", "find": "f", "replace": "f", "fails": ["T.t"]}]}]}"#;
        assert_eq!(
            problems(&[lib, (LAYOUT.registry, targets)]),
            Vec::<String>::new()
        );
        let error = problems(&[lib, (LAYOUT.registry, r#"{"schema": 1, "targets": []}"#)]);
        assert!(
            error.contains(&"schema 1 where 3 is expected".to_string()),
            "{error:?}"
        );
    }

    #[test]
    fn a_waiver_record_that_breaks_its_rules_fails_the_check_of_production_only() {
        let lib = (LIB, "");
        let waivers = r#"{"schema": 1, "waivers": [{"reason": "r", "scope": ["x"],
            "expires": "2026-01-01", "author": "a"}]}"#;
        let problem = r#"verification/waivers.json: waiver 0: "x" is no registered target"#;
        assert_eq!(problems(&[lib, (LAYOUT.waivers, waivers)]), [problem]);
        // No waiver applies to the calibration, whose layout has no record.
        let layout = Layout::CALIBRATION;
        let tree = Tree::from_files(&[
            (layout.registry, NO_TARGETS),
            (layout.models, NO_MODELS),
            (layout.axioms, NO_AXIOMS),
            (layout.shards, NO_PARTS),
            (LAYOUT.waivers, waivers),
        ]);
        let found = check(&tree, &roots(&[]), &layout).1;
        assert!(
            !found.iter().any(|p| p.contains(LAYOUT.waivers)),
            "{found:?}"
        );
    }

    /// A registry with the formal target `a` of the module `A`, of `budget`,
    /// which proves `f` of [`LIB`], and the planned target `b`, of 7,200 s.
    fn shard_of(budget: u64) -> String {
        format!(
            r#"{{"schema": 3, "targets": [{{"name": "a", "module": "A", "start_from": ["f"], "budget": {budget},
            "proves": ["kernel/demo/src/lib.rs#f"],
            "obligations": [{{"id": "o", "theorems": ["T.t"]}}],
            "mutants": [{{"name": "m", "file": "kernel/demo/src/lib.rs", "find": "f", "replace": "f", "fails": ["T.t"]}}]}},
            {{"name": "b", "state": "planned", "budget": 7200}}]}}"#
        )
    }

    /// The problem of a shard of 3,301 s.
    const OVER: &str =
        "part target/a/1: its registered budget of 3301 s is more than the shard limit of 3300 s";

    #[test]
    fn a_shard_whose_registered_budget_exceeds_the_shard_limit_fails_the_check() {
        let lib = (LIB, "pub fn f() {}\n");
        // The planned target is no shard.
        let within = problems(&[lib, (LAYOUT.registry, &shard_of(3_300))]);
        assert_eq!(within, Vec::<String>::new());
        let over = problems(&[lib, (LAYOUT.registry, &shard_of(3_301))]);
        assert_eq!(over, [OVER]);
    }

    #[test]
    fn the_shard_limit_applies_in_the_calibration_layout() {
        let layout = Layout::CALIBRATION;
        let tree = Tree::from_files(&[
            (layout.registry, &shard_of(3_301)),
            (layout.models, NO_MODELS),
            (layout.axioms, NO_AXIOMS),
            (layout.shards, NO_PARTS),
        ]);
        // The tree has no kernel sources for the inventory.
        let problems = check(&tree, &roots(&[]), &layout).1;
        assert!(problems.contains(OVER), "{problems:?}");
    }

    #[test]
    fn the_shard_plan_is_checked_and_formal_targets_without_an_entry_are_listed() {
        let lib = (LIB, "pub fn f() {}\n");
        let registry = shard_of(1_800);
        let checked = |plan: &str| {
            let tree = tree(&[lib, (LAYOUT.registry, &registry), (LAYOUT.shards, plan)]);
            check(&tree, &roots(&[]), &LAYOUT)
        };
        let (read, problems) = checked(NO_PARTS);
        assert_eq!(problems, Problems::new());
        assert!(
            read.ends_with("; the shard plan has no entry for target/a/1"),
            "{read}"
        );
        let entry = |part: &str| {
            let entry = json!({"part": part, "disk_peak": 1, "seconds": 1.0,
                "cgroup_memory_peak": 1, "run_id": "1", "commit": "c"});
            json!({"schema": 1, "parts": [entry]}).to_string()
        };
        let (read, problems) = checked(&entry("target/a/1"));
        assert_eq!(problems, Problems::new());
        assert!(!read.contains("shard plan"), "{read}");
        let problems = Vec::from_iter(checked(&entry("target/x/1")).1);
        assert_eq!(
            problems,
            [
                "verification/shards.json: part target/x/1 is neither the qualification, a registered lane nor the part of a registered target"
            ]
        );
        // A plan that is not a tracked file.
        let mut tree = tree(&[lib, (LAYOUT.registry, &registry)]);
        tree.insert(LAYOUT.shards, repo::Entry::Submodule);
        let problems = Vec::from_iter(check(&tree, &roots(&[]), &LAYOUT).1);
        assert_eq!(problems, ["verification/shards.json is not tracked"]);
    }

    #[test]
    fn hand_written_modules_have_the_home_of_their_directory() {
        let tree = Tree::from_files(&[
            ("verification/Krepi/Proofs/Fdt/Refinement/Lemmas.lean", ""),
            ("verification/Krepi/SpecTests/PageTables/Vectors.lean", ""),
            ("verification/Krepi/Statements/Basic.lean", ""),
            ("verification/Krepi/Proofs/Calibration.lean", ""),
            ("verification/Krepi/Qualification.lean", ""),
            ("verification/Krepi/Qualification/Models/Arc.lean", ""),
            ("verification/Krepi/Spec/Fdt/notes.md", ""),
            ("verification/externals/Qual/X/FunsExternal.lean", ""),
            (
                "verification/qualification/calibration/Krepi/Calibration/Statements.lean",
                "",
            ),
        ]);
        let component = |name: &str| Home::Component(name.to_string());
        let production = Vec::from_iter(homes(&tree, &LAYOUT));
        let expected = [
            ("Krepi.Proofs.Calibration", Home::Shared),
            ("Krepi.Proofs.Fdt.Refinement.Lemmas", component("Fdt")),
            ("Krepi.Qualification", Home::Shared),
            ("Krepi.Qualification.Models.Arc", Home::Qualification),
            (
                "Krepi.SpecTests.PageTables.Vectors",
                component("PageTables"),
            ),
            ("Krepi.Statements.Basic", Home::Shared),
        ];
        assert_eq!(
            production,
            expected.map(|(module, home)| (module.to_string(), home))
        );
        // The calibration layout reads the files of its own project alone.
        let calibration = Vec::from_iter(homes(&tree, &Layout::CALIBRATION));
        let statements = "Krepi.Calibration.Statements".to_string();
        assert_eq!(calibration, [(statements, Home::Shared)]);
    }

    /// The module `Krepi.Statements.Basic`, outside the directories of the
    /// components and the qualification.
    const BASIC: (&str, &str) = ("verification/Krepi/Statements/Basic.lean", "module\n");

    #[test]
    fn a_hand_written_module_in_no_component_and_no_lane_is_one_problem_of_the_check() {
        let lib = (LIB, "");
        let problem = "verification/lanes.json: shared module Krepi.Statements.Basic is in no lane";
        assert_eq!(problems(&[lib, BASIC]), [problem]);
        // Listed by a lane, it is in that lane.
        let lanes = r#"{"schema": 1, "lanes": [{"name": "a", "components": ["A"],
            "modules": ["Krepi.Statements.Basic"]}]}"#;
        assert_eq!(
            problems(&[lib, BASIC, (LAYOUT.lanes, lanes)]),
            Vec::<String>::new()
        );
        // Lanes that are not a tracked file.
        let mut tree = tree(&[lib]);
        tree.insert(LAYOUT.lanes, repo::Entry::Submodule);
        let problems = Vec::from_iter(check(&tree, &roots(&[]), &LAYOUT).1);
        assert_eq!(problems, ["verification/lanes.json is not tracked"]);
    }

    #[test]
    fn shared_modules_in_two_lanes_fail_the_check() {
        let lib = (LIB, "");
        let common = ("verification/Krepi/Proofs/Common.lean", "module\n");
        let lanes = |a: &str, b: &str| {
            format!(
                r#"{{"schema": 1, "lanes": [{{"name": "a", "components": ["A"], "modules": [{a}]}},
                {{"name": "b", "components": ["B"], "modules": [{b}]}}]}}"#
            )
        };
        let (basic, common_name) = (r#""Krepi.Statements.Basic""#, r#""Krepi.Proofs.Common""#);
        // The shared modules are one component, which is in one lane.
        let split = lanes(basic, common_name);
        let problem = "verification/lanes.json: the shared modules are in more than one lane: a, b";
        let files = |lanes| [lib, BASIC, common, (LAYOUT.lanes, lanes)];
        assert_eq!(problems(&files(&split)), [problem]);
        let together = lanes(&format!("{basic}, {common_name}"), "");
        assert_eq!(problems(&files(&together)), Vec::<String>::new());
    }

    #[test]
    fn a_lane_whose_budget_and_the_extraction_margin_exceed_the_shard_limit_fails_the_check() {
        let lib = (LIB, "");
        let lanes = |budget: u64| {
            format!(
                r#"{{"schema": 1, "lanes": [{{"name": "a", "components": ["A"], "budget": {budget}}}]}}"#
            )
        };
        assert_eq!(
            problems(&[lib, (LAYOUT.lanes, &lanes(2_700))]),
            Vec::<String>::new()
        );
        let over = "verification/lanes.json: lane a: its registered budget of 2701 s and the \
                    extraction margin of 600 s are more than the shard limit of 3300 s";
        assert_eq!(problems(&[lib, (LAYOUT.lanes, &lanes(2_701))]), [over]);
        // The same in the layout of the calibration.
        let layout = Layout::CALIBRATION;
        let tree = Tree::from_files(&[
            (layout.registry, NO_TARGETS),
            (layout.models, NO_MODELS),
            (layout.axioms, NO_AXIOMS),
            (layout.shards, NO_PARTS),
            (layout.lanes, &lanes(2_701)),
        ]);
        let found = check(&tree, &roots(&[]), &layout).1;
        assert!(
            found.contains(&over.replace(LAYOUT.lanes, layout.lanes)),
            "{found:?}"
        );
    }

    #[test]
    fn the_report_names_what_the_formal_targets_leave_without_a_theorem() {
        let lib = (LIB, "pub fn f() {}\npub fn g() {}\npub mod m;\n");
        let m = ("kernel/demo/src/m.rs", "pub fn h() {}\n");
        let report = |state: &str| {
            let target = json!({"name": "a", "state": state, "module": "A", "start_from": ["f"],
                "proves": [format!("{LIB}#f")],
                "unclosed": [format!("{LIB}#g"), "kernel/demo/src/m.rs#h"],
                "opaque": [{"pattern": "crate::m::h", "source": "src/m.rs", "reason": "A test."}],
                "obligations": [{"id": "o", "theorems": ["T.t"]}],
                "mutants": [{"name": "m", "file": LIB, "find": "f", "replace": "f", "fails": ["T.t"]}]});
            let targets = json!({"schema": 3, "targets": [target]}).to_string();
            let files = tree(&[lib, m, (LAYOUT.registry, &targets)]);
            let (read, problems) = check(&files, &roots(&[]), &LAYOUT);
            assert_eq!(problems, Problems::new());
            read
        };
        let named = "target a has no theorem about: translated: kernel/demo/src/lib.rs#g; \
                     cut: kernel/demo/src/m.rs#h\n2 files, 3 functions";
        assert!(report("formal").starts_with(named), "{}", report("formal"));
        assert!(report("planned").starts_with("2 files, 3 functions"));
    }

    #[test]
    fn the_lists_of_survivors_fail_the_check_and_name_what_no_theorem_covers() {
        let lib = (LIB, "pub fn f() {}\npub fn g() {}\n");
        let targets = r#"{"schema": 3, "targets": [{"name": "a", "state": "planned",
            "proves": ["kernel/demo/src/lib.rs#f"], "unclosed": ["kernel/demo/src/lib.rs#g"]}]}"#;
        let survivor = |function: &str, class: Option<mutants::Category>| mutants::Survivor {
            point: format!("{LIB}:1:1"),
            operator: "literal".into(),
            find: "f()".into(),
            replace: "f( )".into(),
            function: format!("{LIB}#{function}"),
            receipt_sha256: "e".repeat(64),
            class,
            reason: Some("No theorem is about it.".into()),
        };
        let path = mutants::list_path(&LAYOUT, "a");
        let checked = |survivors: Vec<mutants::Survivor>| {
            let run = mutants::Run {
                run: "r".into(),
                operators: vec!["literal".into()],
                generated: survivors.len(),
                receipt_sha256: "e".repeat(64),
                ..mutants::Run::default()
            };
            let list = mutants::List {
                schema: mutants::SCHEMA,
                target: "a".into(),
                operators: vec!["literal".into()],
                runs: vec![run],
                generated: survivors.len(),
                survivors,
                ..mutants::List::default()
            };
            let text = serde_json::to_string(&list).expect("JSON");
            let files = [lib, (LAYOUT.registry, targets), (path.as_str(), &text)];
            let (read, problems) = check(&tree(&files), &roots(&[]), &LAYOUT);
            (read, Vec::from_iter(problems))
        };
        let (read, problems) = checked(vec![survivor("f", None)]);
        let no_class = format!("{path}: the survivor at {LIB}:1:1 has no class");
        assert_eq!(problems, [no_class]);
        let untried = "the list of a does not record which functions it tried";
        let counts = "1 files, 2 functions, 0 derived, 0 open";
        assert_eq!(read, format!("{counts}; {untried}"));
        let no_theorem = Some(mutants::Category::NoTheorem);
        let (read, problems) = checked(vec![survivor("f", no_theorem), survivor("g", no_theorem)]);
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(
            read,
            format!("{counts}; survivors that no theorem covers in {LIB}#f, {LIB}#g; {untried}")
        );
    }

    #[test]
    fn the_refusals_of_the_registries_fail_the_check() {
        let targets =
            r#"{"schema": 3, "targets": [{"name": "a", "state": "planned", "exclude": ["k::f"]}]}"#;
        assert_eq!(
            problems(&[(LIB, ""), (LAYOUT.registry, targets)]),
            ["target a: exclude is not supported yet"]
        );
        let models = r#"{"schema": 1, "models": [{}]}"#;
        assert_eq!(problems(&[(LIB, ""), (LAYOUT.models, models)]).len(), 1);
    }

    #[test]
    fn the_text_of_a_premise_is_compared_in_the_check() {
        let side = |side: &str, law: &str| {
            let namespace = format!("Krepi.Statements.{side}");
            format!(
                "module\n\npublic import KrepiGen.{side}.Funs\n\nnamespace {namespace}\n\n\
                 def Law : Prop := ∀ x, charge x = {law}\n\nend {namespace}\n"
            )
        };
        let (theorem, function) = ("Krepi.Proofs.P.law", "kernel/demo/src/lib.rs#charge");
        let premise = json!({"definition": "Krepi.Statements.Q.Law", "restates": theorem,
            "function": function, "copies": []});
        let targets = json!({"schema": 3, "targets": [
            {"name": "p", "module": "P", "start_from": ["demo::f"], "proves": [function],
             "proof_modules": ["Krepi.Proofs.P.Law"],
             "obligations": [{"id": "law", "theorems": [theorem]}]},
            {"name": "q", "module": "Q", "start_from": ["demo::f"], "unclosed": [function],
             "proof_modules": ["Krepi.Proofs.Q.Law"], "premises": [premise]},
        ]});
        let statement = json!({"name": "Krepi.Statements.P.Law", "theorem": theorem,
            "module": "Krepi.Proofs.P.Law", "state": "proved"});
        let statements = json!({"schema": 1, "hash": "0".repeat(40), "statements": [statement]});
        // The theorem of a planned target, and of the target `q` itself.
        let (mut planned, mut own) = (targets.clone(), targets.clone());
        planned["targets"][0]["state"] = json!("planned");
        own["targets"][1]["obligations"] = own["targets"][0]["obligations"].take();
        own["targets"][0]["obligations"] = json!([]);
        let (targets, statements) = (targets.to_string(), statements.to_string());
        // The problems of the premise when the law of `Q` is `law`.
        let found = |law: &str, statements: &[(&str, &str)]| {
            let (p, q) = (side("P", "x"), side("Q", law));
            let proof = "module\n\nimport Krepi.Statements.Q.Law\n";
            let files = [
                (LIB, "pub fn charge() {}\n"),
                (LAYOUT.registry, targets.as_str()),
                ("verification/Krepi/Statements/P/Law.lean", p.as_str()),
                ("verification/Krepi/Statements/Q/Law.lean", q.as_str()),
                ("verification/Krepi/Proofs/Q/Law.lean", proof),
            ];
            let of = |problem: &String| {
                ["premise", "statements"]
                    .iter()
                    .any(|word| problem.contains(word))
            };
            Vec::from_iter(
                problems(&[&files, statements].concat())
                    .into_iter()
                    .filter(of),
            )
        };
        let registry = [(LAYOUT.statements, statements.as_str())];
        assert_eq!(found("x", &registry), Vec::<String>::new());
        let differs = "target q: premise Krepi.Statements.Q.Law: its body is not that of the statement Krepi.Statements.P.Law";
        assert_eq!(found("0", &registry), [differs]);
        for targets in [planned, own].map(|targets| targets.to_string()) {
            let none = "no other formal target registers the theorem Krepi.Proofs.P.law";
            let none = format!("target q: premise Krepi.Statements.Q.Law: {none}");
            let files = [registry[0], (LAYOUT.registry, targets.as_str())];
            assert_eq!(found("x", &files), [none]);
        }
    }

    #[test]
    fn a_module_that_reaches_the_module_of_a_planned_statement_fails_the_check() {
        // The problems of the imports in `layout`, with the statements of the
        // modules `P` and `S` in the states `p` and `s`.
        let found = |layout: &Layout, p: &str, s: &str| {
            let statement = |name: &str, state: &str| {
                let module = format!("Krepi.Proofs.A.{name}");
                json!({"name": format!("Krepi.Statements.A.{name}"),
                    "theorem": format!("{module}.t"), "module": module, "state": state})
            };
            let statements = json!({"schema": 1, "hash": "0".repeat(40),
                "statements": [statement("P", p), statement("Q", "proved"), statement("S", s)]});
            let mut tree = tree(&[(LIB, ""), (layout.statements, &statements.to_string())]);
            for (name, header) in [
                ("P", "public import Krepi.Proofs.A.S"),
                ("Q", "import Krepi.Proofs.A.P"),
                (
                    "R",
                    "public import Krepi.Proofs.A.T\nimport Krepi.Proofs.A.Q",
                ),
                ("S", "import Krepi.Proofs.A.P"),
                (
                    "T",
                    "-- import Krepi.Proofs.A.S\n/- import Krepi.Proofs.A.P -/",
                ),
            ] {
                let file = format!("{}/Krepi/Proofs/A/{name}.lean", layout.project);
                let text = format!("module\n\n{header}\n");
                tree.insert(&file, repo::Entry::File(text.into_bytes()));
            }
            let problems = check(&tree, &roots(&[]), layout).1.into_iter();
            let short = |problem: String| problem.replace("Krepi.Proofs.A.", "");
            let found = problems.filter(|problem| problem.contains("planned statement"));
            Vec::from_iter(found.map(short))
        };
        for layout in [Layout::PRODUCTION, Layout::CALIBRATION] {
            // The planned `P` and `S` may import each other, and `T` has the
            // imports in comments alone.
            let planned = [
                "Q imports P, the module of a planned statement",
                "R imports Q imports P, the module of a planned statement",
            ];
            assert_eq!(found(&layout, "planned", "planned"), planned);
            let proved = [
                "P imports S, the module of a planned statement",
                "Q imports P imports S, the module of a planned statement",
                "R imports Q imports P imports S, the module of a planned statement",
            ];
            assert_eq!(found(&layout, "proved", "planned"), proved);
            let none = found(&layout, "proved", "proved");
            assert_eq!(none, Vec::<String>::new());
        }
        let untracked = check(&Tree::default(), &roots(&[]), &LAYOUT).1;
        assert!(untracked.contains("verification/statements.json is not tracked"));
        // The imports of a module that cannot be read are not known.
        let path = "verification/Krepi/Proofs/A/P.lean";
        for entry in [
            repo::Entry::Symlink("Q.lean".into()),
            repo::Entry::File(vec![0xff]),
        ] {
            let mut tree = tree(&[]);
            tree.insert(path, entry);
            let unread = check(&tree, &roots(&[]), &LAYOUT).1;
            assert!(unread.contains(&format!("{path}: not a UTF-8 regular file")));
        }
    }

    #[test]
    fn an_open_obligation_later_than_the_stage_limit_fails() {
        let lib = (LIB, "pub fn f() {}\n");
        let with = |stage: &str| {
            let row = format!(
                "| `kernel/demo/src/lib.rs#f` | `code` | - | The planned target demo-entry | {stage} |"
            );
            problems(&[lib, (CONTRACT, &contract(&[&row]))])
        };
        assert_eq!(
            with("0.3"),
            ["kernel/demo/src/lib.rs#f: stage 0.3, later than 0.2"]
        );
        for stage in ["0.1", "0.2", "`0.2`"] {
            assert_eq!(with(stage), Vec::<String>::new(), "{stage}");
        }
        for stage in ["0.10", "1.0"] {
            assert_eq!(with(stage).len(), 1, "{stage}");
        }
    }

    #[test]
    fn the_layout_gives_the_contracts_and_the_latest_stage() {
        let layout = Layout {
            contracts: "specs",
            stage_limit: "0.1",
            ..LAYOUT
        };
        let contract = contract(&[
            "| `kernel/demo/src/lib.rs#f` | `code` | - | The planned target demo-entry | 0.2 |",
        ]);
        let tree = tree(&[("specs/memory/demo/contract.md", &contract)]);
        let problems = check(&tree, &roots(&[]), &layout).1;
        let late = "kernel/demo/src/lib.rs#f: stage 0.2, later than 0.1";
        assert!(problems.contains(late), "{problems:?}");
    }

    #[test]
    fn an_open_json_that_differs_from_the_contracts_fails() {
        let contract = contract(&[
            "| `kernel/demo/src/lib.rs#f` | `code` | - | The planned target demo-entry | 0.2 |",
        ]);
        let files = [(LIB, "pub fn f() {}\n"), (CONTRACT, contract.as_str())];
        let generated = open_json(
            LAYOUT.open_description,
            &obligations(&tree(&files), &LAYOUT).0,
        );
        assert!(
            generated.contains("\"The planned target demo-entry\""),
            "{generated}"
        );
        let edited = generated.replace("demo-entry", "demo-exit");
        for text in [edited.as_str(), generated.trim_end()] {
            let problems = problems(&[files[0], files[1], (LAYOUT.open, text)]);
            assert_eq!(
                problems,
                ["verification/open.json: not what the contracts give"]
            );
        }
        assert_eq!(
            problems(&[files[0], files[1], (LAYOUT.open, &generated)]),
            Vec::<String>::new()
        );
    }

    #[test]
    fn an_unsafe_obligation_without_its_verified_state_fails() {
        let lib = (LIB, "pub fn f() {}\n");
        let with = |kind: &str, state: &str| {
            let row = format!(
                "| `kernel/demo/src/lib.rs#f` | `{kind}` volatile write | {state} | Lifted when the architecture layer proves translation-table stores | 0.2 |"
            );
            problems(&[lib, (CONTRACT, &contract(&[&row]))])
        };
        let missing = "kernel/demo/src/lib.rs#f: unsafe without a verified state";
        assert_eq!(with("unsafe", "-"), [missing]);
        assert_eq!(with("unsafe", ""), [missing]);
        let writes = "Writes the translation tables that the page-table logic describes";
        assert_eq!(with("unsafe", writes), Vec::<String>::new());
        assert_eq!(with("code", "-"), Vec::<String>::new());
    }

    #[test]
    fn open_json_is_generated_from_the_open_obligations_tables() {
        let channel = "# Channel\n\n## Open obligations\n\n\
            | Obligation | Kind | Verified state | Carrier | Stage | Test |\n| --- | --- | --- | --- | --- | --- |\n\
            | `kernel/ipc/src/send.rs#Channel::send` | `unsafe` | Reads and writes the queue | The planned obligation send-commits of the target ipc-send | `0.2` | `send_commits` |\n\
            | `kernel/ipc/src/entry.S` and its callers | `assembly` | Neither of them; it saves registers only | Lifted when the architecture layer proves exception entry | 0.1 | none |\n";
        let demo = contract(&[
            "| `kernel/demo/src/lib.rs#f` | `mmio` | Reads | The planned target demo-timer | 0.2 |",
        ]);
        let tree = tree(&[
            ("docs/domains/ipc/channel/contract.md", channel),
            (CONTRACT, &demo),
        ]);
        let (obligations, problems) = obligations(&tree, &LAYOUT);
        assert_eq!(problems, BTreeSet::new());
        let expected = json!({
            "schema": 1,
            "description": LAYOUT.open_description,
            "entries": [
                {
                    "item": "kernel/demo/src/lib.rs#f",
                    "kind": "mmio",
                    "verified_state": "reads",
                    "carrier": "The planned target demo-timer",
                    "stage": "0.2",
                    "contract": "docs/domains/memory/demo/contract.md"
                },
                {
                    "item": "kernel/ipc/src/entry.S",
                    "kind": "assembly",
                    "verified_state": "neither",
                    "carrier": "Lifted when the architecture layer proves exception entry",
                    "stage": "0.1",
                    "contract": "docs/domains/ipc/channel/contract.md"
                },
                {
                    "item": "kernel/ipc/src/send.rs#Channel::send",
                    "kind": "unsafe",
                    "verified_state": "reads and writes",
                    "carrier": "The planned obligation send-commits of the target ipc-send",
                    "stage": "0.2",
                    "contract": "docs/domains/ipc/channel/contract.md"
                }
            ]
        });
        let text = open_json(LAYOUT.open_description, &obligations);
        assert_eq!(
            text,
            serde_json::to_string_pretty(&expected).expect("JSON") + "\n"
        );
        assert!(
            text.starts_with("{\n  \"schema\": 1,\n  \"description\": "),
            "{text}"
        );
        assert_eq!(
            open_json("The description.", &[]),
            "{\n  \"schema\": 1,\n  \"description\": \"The description.\",\n  \"entries\": []\n}\n"
        );
        // Only the contracts of the components count.
        for path in [
            "docs/domains/contract.md",
            "docs/domains/ipc/contract.md",
            "docs/domains/ipc/channel/x/contract.md",
            "docs/domains-old/ipc/channel/contract.md",
        ] {
            assert_eq!(
                obligations_of(&[(path, &demo)]).0,
                Vec::<Json>::new(),
                "{path}"
            );
        }
    }

    #[test]
    fn a_malformed_open_obligations_table_fails() {
        let header = "# Demo\n\n## Open obligations\n\n| Obligation | Kind | State | Carrier | Stage |\n| --- | --- | --- | --- | --- |\n";
        assert_eq!(
            obligations_of(&[(CONTRACT, header)]).1,
            ["docs/domains/memory/demo/contract.md: row 1: wrong columns"]
        );
        let rows = [
            "| kernel/demo/src/lib.rs#a | `code` | - | Carrier | 0.2 |",
            "| `user/sdk/src/lib.rs#b` | `code` | - | Carrier | 0.2 |",
            "| `kernel/demo/src/lib.rs#c` | code | - | Carrier | 0.2 |",
            "| `kernel/demo/src/lib.rs#d` | `rust` | - | Carrier | 0.2 |",
            "| `kernel/demo/src/lib.rs#e` | `code` | Readsome | Carrier | 0.2 |",
            "| `kernel/demo/src/lib.rs#f` | `code` | - | - | 0.2 |",
            "| `kernel/demo/src/lib.rs#g` | `code` | - | Carrier | next |",
            "| `kernel/demo/src/lib.rs#h` | `code` | - | Carrier |",
            "| `kernel` | `code` | - | Carrier | 0.2 |",
            "| `kernel#i` | `code` | - | Carrier | 0.2 |",
            // An escaped pipe would move the stage that the table shows.
            "| `kernel/demo/src/lib.rs#j` | `code` | - | Closed \\| 0.1 | 0.3 |",
        ];
        let (obligations, problems) = obligations_of(&[(CONTRACT, &contract(&rows))]);
        assert_eq!(obligations, Vec::<Json>::new());
        let problem = |row: usize, text: &str| {
            format!("docs/domains/memory/demo/contract.md: row {row}: {text}")
        };
        assert_eq!(
            problems,
            [
                problem(10, "4 cells"),
                problem(11, "the obligation cell is malformed"),
                problem(12, "the obligation cell is malformed"),
                problem(13, "6 cells"),
                problem(3, "the obligation cell is malformed"),
                problem(4, "the obligation cell is malformed"),
                problem(5, "the kind cell is malformed"),
                problem(6, "the kind cell is malformed"),
                problem(7, "the verified state cell is malformed"),
                problem(8, "the carrier cell is malformed"),
                problem(9, "the stage cell is malformed"),
            ]
        );
        // The same item in two contracts fails.
        let row = contract(&["| `kernel/demo/src` | `code` | - | Carrier | 0.2 |"]);
        let (obligations, problems) = obligations_of(&[
            (CONTRACT, &row),
            ("docs/domains/memory/other/contract.md", &row),
        ]);
        assert_eq!(obligations.len(), 2);
        assert_eq!(problems, ["\"kernel/demo/src\": listed twice"]);
    }

    #[test]
    fn the_committed_calibration_passes_the_check() {
        let (root, layout) = (crate::common::repo::root(), Layout::CALIBRATION);
        let tree = Tree::load(&root).expect("the repository");
        let read =
            crate::common::workspace::kernel_metadata(&root, layout.kernel).expect("the workspace");
        let roots = super::roots(&read, layout.kernel).expect("the roots");
        let (_, problems) = super::check(&tree, &roots, &layout);
        assert!(problems.is_empty(), "{problems:#?}");
    }
}
