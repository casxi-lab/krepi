//! Tests of the committed workflows: those of the CI lines, the pull request
//! line and the main line in `check.yml`, the full line, the nightly line
//! and the weekly line, of the record workflow, the retention of the
//! artifacts of every workflow, and the uploads of the jobs of the gate in
//! the formal workflows, the names of their parts and the steps that the two
//! workflows share, and the sentence of the documentation that names the
//! required checks of `main`. They run in the `test` step; the rules hold
//! for these files only and are not part of the workflows step.

use yaml_rust2::{Yaml, YamlLoader};

use super::Lane;
use crate::common::repo::Tree;
use crate::common::scratch::Scratch;

/// The workflow files of the lines and of the record workflow.
const LINES: [&str; 5] = [
    ".github/workflows/check.yml",
    ".github/workflows/full.yml",
    ".github/workflows/nightly.yml",
    ".github/workflows/weekly.yml",
    ".github/workflows/run-record.yml",
];
/// The longest chain of jobs of the pull request line, in minutes.
const PULL_REQUEST_LIMIT: i64 = 20;
/// The longest chain of jobs of the full line, in minutes.
const FULL_LIMIT: i64 = 60;
/// The label that starts the full line.
const FULL_LABEL: &str = "full-check";
/// The check of the pull request line that the rules of `main` require,
/// beside its summary and the six checks of the gate.
const REQUIRED: &str = "cargo xtask check";
/// The summary of the pull request line, which the rules of `main` require.
const SUMMARY: &str = "check summary";

/// The tracked workflow files with their YAML documents.
fn workflows() -> Vec<(String, Yaml)> {
    let tree = Tree::load(&crate::common::repo::root()).expect("the tracked files");
    (tree.texts())
        .filter(|(path, _)| crate::workflows::is_workflow(path))
        .map(|(path, text)| (path.to_string(), parse(text)))
        .collect()
}

fn parse(text: &str) -> Yaml {
    let mut documents = YamlLoader::load_from_str(text).expect("a workflow is YAML");
    documents.remove(0)
}

/// The document of the workflow file `path`.
fn workflow(path: &str) -> Yaml {
    let all = workflows();
    let found = all.into_iter().find(|(file, _)| file == path);
    found.unwrap_or_else(|| panic!("{path} is tracked")).1
}

/// The jobs of `document` by their keys.
fn jobs(document: &Yaml) -> Vec<(&str, &Yaml)> {
    let jobs = document["jobs"].as_hash().expect("the jobs");
    (jobs.iter())
        .map(|(key, job)| (key.as_str().expect("a job key"), job))
        .collect()
}

/// The keys of the jobs that `job` needs.
fn needs(job: &Yaml) -> Vec<&str> {
    match &job["needs"] {
        Yaml::String(one) => vec![one.as_str()],
        Yaml::Array(many) => many.iter().filter_map(Yaml::as_str).collect(),
        _ => Vec::new(),
    }
}

/// The sum of the `timeout-minutes` along the longest chain of `needs` in
/// `document`, or why there is none.
fn longest_chain(document: &Yaml) -> Result<i64, String> {
    let all = jobs(document);
    fn chain(all: &[(&str, &Yaml)], key: &str, depth: usize) -> Result<i64, String> {
        let (_, job) = (all.iter())
            .find(|(other, _)| *other == key)
            .ok_or_else(|| format!("no job {key}"))?;
        if depth > all.len() {
            return Err(format!("the needs of {key} form a cycle"));
        }
        let own = (job["timeout-minutes"].as_i64())
            .ok_or_else(|| format!("job {key} has no timeout-minutes"))?;
        let mut longest = 0;
        for need in needs(job) {
            longest = longest.max(chain(all, need, depth + 1)?);
        }
        Ok(own + longest)
    }
    let mut longest = 0;
    for (key, _) in &all {
        longest = longest.max(chain(&all, key, 0)?);
    }
    Ok(longest)
}

/// The steps of every job of `document`.
fn steps(document: &Yaml) -> Vec<&Yaml> {
    (jobs(document).into_iter())
        .flat_map(|(_, job)| job["steps"].as_vec().into_iter().flatten())
        .collect()
}

/// The scripts of the steps of `document`.
fn scripts(document: &Yaml) -> Vec<&str> {
    (steps(document).into_iter())
        .filter_map(|step| step["run"].as_str())
        .collect()
}

#[test]
fn every_job_of_the_lines_has_a_limit_and_the_chains_keep_theirs() {
    for path in LINES {
        let document = workflow(path);
        for (key, job) in jobs(&document) {
            let minutes = job["timeout-minutes"].as_i64();
            assert!(
                minutes.is_some_and(|minutes| minutes > 0),
                "{path}: job {key}"
            );
        }
    }
    let pull_request = longest_chain(&workflow(LINES[0])).expect("the pull request line");
    assert!(pull_request <= PULL_REQUEST_LIMIT, "{pull_request} minutes");
    let full = longest_chain(&workflow(LINES[1])).expect("the full line");
    assert!(full <= FULL_LIMIT, "{full} minutes");
    // The chain follows `needs`, through a list and through a single job.
    let chained = parse(
        "jobs:\n  a:\n    timeout-minutes: 15\n  b:\n    timeout-minutes: 5\n  \
         c:\n    needs: b\n    timeout-minutes: 12\n  d:\n    needs: [a, c]\n    \
         timeout-minutes: 3\n",
    );
    assert_eq!(longest_chain(&chained), Ok(20));
    let missing = parse("jobs:\n  a:\n    timeout-minutes: 1\n  b:\n    needs: a\n");
    assert_eq!(
        longest_chain(&missing),
        Err("job b has no timeout-minutes".to_string())
    );
    let unknown = parse("jobs:\n  a:\n    needs: z\n    timeout-minutes: 1\n");
    assert_eq!(longest_chain(&unknown), Err("no job z".to_string()));
}

/// The problems of the full line in `document`: its only trigger must be
/// `pull_request` of the type `labeled`, and every job must require the
/// label [`FULL_LABEL`].
fn full_line_problems(document: &Yaml) -> Vec<String> {
    let mut problems = Vec::new();
    let on = document["on"].as_hash();
    let events: Vec<&str> = (on.into_iter().flatten())
        .filter_map(|(event, _)| event.as_str())
        .collect();
    if events != ["pull_request"] {
        problems.push(format!(
            "the triggers are {events:?}, not pull_request alone"
        ));
    }
    let types = &document["on"]["pull_request"]["types"];
    if types
        .as_vec()
        .map(|types| types.iter().filter_map(Yaml::as_str).collect::<Vec<_>>())
        != Some(vec!["labeled"])
    {
        problems.push("the pull request types are not labeled alone".to_string());
    }
    let condition = format!("github.event.label.name == '{FULL_LABEL}'");
    for (key, job) in jobs(document) {
        let holds = job["if"].as_str().is_some_and(|text| {
            let text = text.trim();
            let text = (text.strip_prefix("${{"))
                .and_then(|text| text.strip_suffix("}}"))
                .unwrap_or(text);
            text.trim() == condition
        });
        if !holds {
            problems.push(format!("job {key} does not require the label {FULL_LABEL}"));
        }
    }
    problems
}

#[test]
fn the_full_line_runs_only_on_its_label() {
    assert_eq!(
        full_line_problems(&workflow(LINES[1])),
        Vec::<String>::new()
    );
    let good = "on:\n  pull_request:\n    types: [labeled]\njobs:\n  a:\n    \
                if: github.event.label.name == 'full-check'\n  b:\n    \
                if: ${{ github.event.label.name == 'full-check' }}\n";
    assert_eq!(full_line_problems(&parse(good)), Vec::<String>::new());
    let cases = [
        (
            good.replace("[labeled]", "[labeled, synchronize]"),
            "the pull request types are not labeled alone",
        ),
        (
            good.replace("    types: [labeled]\n", ""),
            "the pull request types are not labeled alone",
        ),
        (
            good.replace("on:\n", "on:\n  workflow_dispatch:\n"),
            "the triggers are [\"workflow_dispatch\", \"pull_request\"], not pull_request alone",
        ),
        (
            good.replace(
                "    if: github.event.label.name == 'full-check'\n",
                "    runs-on: x\n",
            ),
            "job a does not require the label full-check",
        ),
        (
            good.replace("== 'full-check' }}", "== 'other' }}"),
            "job b does not require the label full-check",
        ),
        (
            good.replace(
                "if: github.event.label.name == 'full-check'\n",
                "if: github.event.label.name == 'full-check' || always()\n",
            ),
            "job a does not require the label full-check",
        ),
    ];
    for (text, problem) in cases {
        assert_eq!(full_line_problems(&parse(&text)), [problem], "{text}");
    }
}

#[test]
fn only_the_full_and_nightly_lines_run_the_slow_tests() {
    let mut slow = Vec::new();
    for (path, document) in workflows() {
        if scripts(&document)
            .iter()
            .any(|script| script.contains("--slow"))
        {
            slow.push(path);
        }
    }
    assert_eq!(slow, [LINES[1], LINES[2]]);
    for path in [LINES[1], LINES[2]] {
        let all = scripts(&workflow(path)).join("\n");
        assert!(all.contains("cargo xtask check --slow"), "{path}");
        assert!(all.contains("cargo xtask suite --slow"), "{path}");
    }
    // The pull request line selects its suites by the merge base; the
    // weekly line runs every suite.
    let check = scripts(&workflow(LINES[0])).join("\n");
    assert!(
        check.contains("cargo xtask suite \"${args[@]}\""),
        "{check}"
    );
    assert!(check.contains("args+=(--base \"$BASE_SHA\")"), "{check}");
    let weekly = scripts(&workflow(LINES[3])).join("\n");
    assert!(weekly.contains("cargo xtask suite --images"), "{weekly}");
    // The nightly and weekly lines run on main only.
    for path in [LINES[2], LINES[3]] {
        for (key, job) in jobs(&workflow(path)) {
            let condition = job["if"].as_str();
            assert_eq!(
                condition,
                Some("github.ref == 'refs/heads/main'"),
                "{path}: {key}"
            );
        }
    }
}

#[test]
fn every_line_takes_each_image_by_its_digest() {
    for path in &LINES[..4] {
        let document = workflow(path);
        let image = &document["jobs"]["image"];
        assert_eq!(
            image["outputs"]["digests"].as_str(),
            Some("${{ steps.image.outputs.digests }}"),
            "{path}"
        );
        let written = script_with_id(image, "image");
        let list = r#"digests=$(jq -c '[.images[] | "\(.name)=\(.sha256)"]' "#;
        assert!(written.contains(list), "{path}: {written}");
        // The suite step passes an --expect for each entry of that list.
        let steps = document["jobs"]["suite"]["steps"].as_vec().into_iter();
        let mut steps = steps
            .flatten()
            .filter(|step| !step["env"]["DIGESTS"].is_badvalue());
        let step = steps.next().expect("the step of the suite");
        assert_eq!(
            step["env"]["DIGESTS"].as_str(),
            Some("${{ needs.image.outputs.digests }}"),
            "{path}"
        );
        let script = step["run"].as_str().expect("a script");
        let expect = r#"mapfile -t expect < <(jq -r '.[] | "--expect", .' <<< "$DIGESTS")"#;
        assert!(script.starts_with(expect), "{path}: {script}");
        assert!(script.contains("\"${expect[@]}\""), "{path}: {script}");
        assert!(
            !scripts(&document).join("\n").contains("test-elf="),
            "{path}"
        );
    }
}

#[test]
fn the_record_workflow_lists_every_other_workflow() {
    let all = workflows();
    let record = &all
        .iter()
        .find(|(path, _)| path == LINES[4])
        .expect("tracked")
        .1;
    let mut listed: Vec<&str> = (record["on"]["workflow_run"]["workflows"].as_vec())
        .expect("the workflows")
        .iter()
        .filter_map(Yaml::as_str)
        .collect();
    listed.sort_unstable();
    let mut names: Vec<&str> = (all.iter())
        .filter(|(path, _)| path != LINES[4])
        .map(|(path, document)| {
            document["name"]
                .as_str()
                .unwrap_or_else(|| panic!("{path}"))
        })
        .collect();
    names.sort_unstable();
    assert_eq!(listed, names);
    assert_eq!(record["name"].as_str(), Some("run record"));
    let types = record["on"]["workflow_run"]["types"]
        .as_vec()
        .expect("types");
    assert_eq!(types, &[Yaml::String("completed".to_string())]);
    // A manual run takes the ID of the run to record, on main only.
    let input = &record["on"]["workflow_dispatch"]["inputs"]["run"];
    assert_eq!(input["required"].as_bool(), Some(true));
    let (_, job) = jobs(record)[0];
    assert_eq!(
        job["if"].as_str(),
        Some("github.event_name == 'workflow_run' || github.ref == 'refs/heads/main'")
    );
    let permissions = job["permissions"].as_hash().expect("the permissions");
    for (scope, level) in permissions {
        assert_eq!(level.as_str(), Some("read"), "{scope:?}");
    }
    assert!(
        scripts(record)
            .iter()
            .any(|script| script.contains("cargo xtask run-record --id \"$INPUT_RUN\""))
    );
}

#[test]
fn the_pull_request_line_keeps_its_required_check_and_its_summary() {
    let all = workflows();
    let named: Vec<(&str, &str)> = (all.iter())
        .flat_map(|(path, document)| {
            (jobs(document).into_iter())
                .filter(|(_, job)| job["name"].as_str() == Some(REQUIRED))
                .map(move |(key, _)| (path.as_str(), key))
        })
        .collect();
    assert_eq!(named, [(LINES[0], "check")]);
    let check = workflow(LINES[0]);
    assert!(check["on"]["pull_request"].as_hash().is_some());
    let summary = &check["jobs"]["summary"];
    assert_eq!(summary["name"].as_str(), Some(SUMMARY));
    assert_eq!(
        needs(summary),
        ["check", "formal", "qemu-boot", "image", "suite"]
    );
    assert_eq!(summary["if"].as_str(), Some("always()"));
    assert_eq!(needs(&check["jobs"]["suite"]), ["image"]);
    let group = check["concurrency"]["group"].as_str().expect("the group");
    assert!(
        group.contains("github.event.pull_request.number"),
        "{group}"
    );
    assert_eq!(
        check["concurrency"]["cancel-in-progress"].as_str(),
        Some("${{ github.event_name == 'pull_request' }}")
    );
    let full = workflow(LINES[1]);
    let group = full["concurrency"]["group"].as_str().expect("the group");
    assert!(group.contains("github.event.label.name"), "{group}");
    for path in [LINES[2], LINES[3]] {
        let document = workflow(path);
        assert_eq!(
            document["concurrency"]["cancel-in-progress"].as_bool(),
            Some(false)
        );
    }
}

/// The job of the pull request line that runs the QEMU boot suite, with
/// its name, its limit in minutes and its command.
const QEMU_BOOT: (&str, &str, i64, &str) = (
    "qemu-boot",
    "qemu boot suite",
    14,
    "cargo xtask qemu-boot --output-dir artifacts/qemu-boot",
);

/// The problems of the QEMU boot suite in the pull request line `document`:
/// the job [`QEMU_BOOT`] runs it with its name and limit, no other job runs
/// it, and the summary waits for that job.
fn qemu_boot_problems(document: &Yaml) -> Vec<String> {
    let (key, name, limit, command) = QEMU_BOOT;
    let mut problems = Vec::new();
    let job = &document["jobs"][key];
    if job["name"].as_str() != Some(name) || job["timeout-minutes"].as_i64() != Some(limit) {
        problems.push(format!(
            "no job {key} named {name} with a limit of {limit} minutes"
        ));
    }
    for (other, job) in jobs(document) {
        let scripts = scripts_of(job).join("\n");
        if other == key && !scripts.contains(command) {
            problems.push(format!("job {key} does not run {command}"));
        } else if other != key && scripts.contains("cargo xtask qemu-boot") {
            problems.push(format!("job {other} runs the QEMU boot suite"));
        }
    }
    if !needs(&document["jobs"]["summary"]).contains(&key) {
        problems.push(format!("{SUMMARY} does not wait for job {key}"));
    }
    problems
}

#[test]
fn the_qemu_boot_suite_runs_in_a_job_of_its_own_that_the_summary_waits_for() {
    let tree = Tree::load(&crate::common::repo::root()).expect("the tracked files");
    let text = tree.text(LINES[0]).expect("tracked");
    assert_eq!(qemu_boot_problems(&parse(text)), Vec::<String>::new());
    // A summary that does not wait for the job.
    let unwaited = text.replace(
        "needs: [check, formal, qemu-boot, image, suite]",
        "needs: [check, formal, image, suite]",
    );
    assert_ne!(unwaited, text);
    assert_eq!(
        qemu_boot_problems(&parse(&unwaited)),
        ["check summary does not wait for job qemu-boot"]
    );
}

/// The job of the pull request line that runs the formal lane of the check,
/// with its name and its limit in minutes.
const FORMAL_JOB: (&str, &str, i64) = ("formal", "formal step", 17);

/// The names of the lanes that the check of `job` runs: those of its
/// `--lanes`, every lane without it, and none when no step runs the check.
fn check_lanes(job: &Yaml) -> Vec<String> {
    let lines = scripts_of(job).into_iter().flat_map(logical_lines);
    let Some(line) = lines
        .into_iter()
        .find(|line| main_command(line) == Some("check"))
    else {
        return Vec::new();
    };
    let words = Vec::from_iter(line.split_whitespace());
    match words.iter().position(|word| *word == "--lanes") {
        Some(at) => (words.get(at + 1).into_iter())
            .flat_map(|list| list.split(','))
            .map(str::to_string)
            .collect(),
        None => Lane::ALL.map(|lane| lane.name().to_string()).into(),
    }
}

/// The problems of the formal step in the pull request line `document`: the
/// job [`FORMAL_JOB`] pulls the image, runs the check and requires its formal
/// step ([`formal_step_problems`]), the summary waits for it, no other job
/// pulls the image, and each lane of the check runs in one job.
fn formal_job_problems(document: &Yaml) -> Vec<String> {
    let (key, name, limit) = FORMAL_JOB;
    let job = &document["jobs"][key];
    let mut problems = Vec::new();
    if job["name"].as_str() != Some(name) || job["timeout-minutes"].as_i64() != Some(limit) {
        problems.push(format!(
            "no job {key} named {name} with a limit of {limit} minutes"
        ));
    }
    let formal = formal_step_problems(job).into_iter();
    problems.extend(formal.map(|problem| format!("job {key}: {problem}")));
    if !needs(&document["jobs"]["summary"]).contains(&key) {
        problems.push(format!("{SUMMARY} does not wait for job {key}"));
    }
    let mut runs = Vec::new();
    for (other, job) in jobs(document) {
        if other != key && scripts_of(job).contains(&PULL) {
            problems.push(format!("job {other} pulls the proof-tool image"));
        }
        runs.extend(check_lanes(job).into_iter().map(|lane| (lane, other)));
    }
    for lane in Lane::ALL.map(Lane::name) {
        let by = Vec::from_iter(
            runs.iter()
                .filter(|(name, _)| name == lane)
                .map(|run| run.1),
        );
        match by.len() {
            0 => problems.push(format!("the lane {lane} runs in no job")),
            1 => {}
            _ => problems.push(format!("the lane {lane} runs in jobs {}", by.join(" and "))),
        }
    }
    problems
}

#[test]
fn the_formal_step_runs_in_a_job_of_its_own_and_each_lane_in_one_job() {
    let tree = Tree::load(&crate::common::repo::root()).expect("the tracked files");
    let text = tree.text(LINES[0]).expect("tracked");
    assert_eq!(formal_job_problems(&parse(text)), Vec::<String>::new());
    // The job uploads its receipt and its ledger by the names that the
    // workflow release and the documentation give.
    let document = parse(text);
    let uploads = steps_using(&document["jobs"]["formal"], "actions/upload-artifact");
    let names = Vec::from_iter(uploads.iter().map(|step| step["with"]["name"].as_str()));
    let commit = "${{ github.event.pull_request.head.sha || github.sha }}";
    let named = |kind| format!("{kind}-formal-{commit}-${{{{ github.run_attempt }}}}");
    let expected = ["check-receipt", "known-failures"].map(named);
    assert_eq!(names, expected.each_ref().map(|name| Some(name.as_str())));
    // It runs the formal lane alone, as the workflow release requires of the
    // receipt of this job.
    assert_eq!(check_lanes(&document["jobs"]["formal"]), ["formal"]);
    let require =
        format!("      - name: Require the formal step to have passed\n        run: {REQUIRE}\n\n");
    let check = "      - name: Run cargo xtask check\n        run: exec bash .github/scripts/deadline.sh 15m";
    let pull = format!("      - name: Pull\n        run: {PULL}\n\n{check}");
    let cases = [
        (
            text.replace("name: formal step", "name: formal"),
            "no job formal named formal step with a limit of 17 minutes",
        ),
        (
            text.replace(&require, ""),
            "job formal: the check is not next to the step `Require the formal step to have \
             passed` as it should be",
        ),
        (
            text.replace(", formal, qemu-boot", ", qemu-boot"),
            "check summary does not wait for job formal",
        ),
        (
            text.replace("--lanes lint,debug,release", "--lanes lint,debug"),
            "the lane release runs in no job",
        ),
        (
            text.replace("--lanes formal", "--lanes release,formal"),
            "the lane release runs in jobs check and formal",
        ),
        (
            text.replace(check, &pull),
            "job check pulls the proof-tool image",
        ),
    ];
    for (changed, problem) in cases {
        assert_ne!(changed, text, "{problem}");
        assert_eq!(formal_job_problems(&parse(&changed)), [problem]);
    }
}

/// The retention of the artifacts of a job that runs on `main` and
/// elsewhere: 90 days for a run on `main`, 30 days for the others.
const BY_REF: &str = "${{ github.ref == 'refs/heads/main' && 90 || 30 }}";
/// The retention that the record workflow takes from the record of the run
/// that it records.
const BY_RECORD: &str = "${{ steps.record.outputs.retention }}";

/// Every upload step of the tracked workflows: the file, the key of the
/// job, the name of the step and its `retention-days` as written.
const RETENTION: [(&str, &str, &str, &str); 37] = [
    (
        ".github/workflows/check.yml",
        "check",
        "Upload the receipt",
        BY_REF,
    ),
    (
        ".github/workflows/check.yml",
        "check",
        "Upload the known-failures ledger",
        BY_REF,
    ),
    (
        ".github/workflows/check.yml",
        "formal",
        "Upload the receipt",
        BY_REF,
    ),
    (
        ".github/workflows/check.yml",
        "formal",
        "Upload the known-failures ledger",
        BY_REF,
    ),
    (
        ".github/workflows/check.yml",
        "qemu-boot",
        "Upload the QEMU boot suite receipts",
        BY_REF,
    ),
    (
        ".github/workflows/check.yml",
        "image",
        "Upload the images",
        BY_REF,
    ),
    (
        ".github/workflows/check.yml",
        "suite",
        "Upload the suite report",
        BY_REF,
    ),
    (
        ".github/workflows/formal-calibration.yml",
        "calibration",
        "Upload the receipt, the summary and the logs",
        BY_REF,
    ),
    (
        ".github/workflows/formal-calibration.yml",
        "lane",
        "Upload the receipt, the summary and the logs of the lane",
        BY_REF,
    ),
    (
        ".github/workflows/formal-calibration.yml",
        "shard",
        "Upload the receipt, the summary and the logs of the shard",
        BY_REF,
    ),
    (
        ".github/workflows/formal-calibration.yml",
        "merge",
        "Upload the merge record",
        BY_REF,
    ),
    (
        ".github/workflows/formal-calibration.yml",
        "mutants",
        "Upload the list of survivors, the receipt and the logs",
        BY_REF,
    ),
    (
        ".github/workflows/formal-canary.yml",
        "canary",
        "Upload the record of the part",
        "90",
    ),
    (
        ".github/workflows/formal-canary.yml",
        "verdict",
        "Upload the canary record",
        BY_REF,
    ),
    (
        ".github/workflows/formal-image-build.yml",
        "build",
        "Upload the build record",
        "30",
    ),
    (
        ".github/workflows/formal-image-publish.yml",
        "publish",
        "Upload the build record",
        "90",
    ),
    (
        ".github/workflows/formal-measure.yml",
        "leanchecker",
        "Upload the measurement",
        BY_REF,
    ),
    (
        ".github/workflows/formal-measure.yml",
        "comparator",
        "Upload the results",
        BY_REF,
    ),
    (
        ".github/workflows/formal.yml",
        "gate",
        "Upload the receipt and the logs",
        BY_REF,
    ),
    (
        ".github/workflows/formal.yml",
        "lane",
        "Upload the receipt, the summary and the logs of the lane",
        BY_REF,
    ),
    (
        ".github/workflows/formal.yml",
        "shard",
        "Upload the receipt, the summary and the logs of the shard",
        BY_REF,
    ),
    (
        ".github/workflows/formal.yml",
        "parts",
        "Upload the merge record",
        BY_REF,
    ),
    (
        ".github/workflows/formal.yml",
        "scoped",
        "Upload the receipt, the summary and the logs of the planned target",
        BY_REF,
    ),
    (
        ".github/workflows/formal.yml",
        "fast",
        "Upload the list of the changed paths",
        BY_REF,
    ),
    (
        ".github/workflows/formal.yml",
        "mutants",
        "Upload the list of survivors, the receipt and the logs",
        BY_REF,
    ),
    (
        ".github/workflows/full.yml",
        "check",
        "Upload the receipt",
        BY_REF,
    ),
    (
        ".github/workflows/full.yml",
        "image",
        "Upload the images",
        BY_REF,
    ),
    (
        ".github/workflows/full.yml",
        "suite",
        "Upload the suite report",
        BY_REF,
    ),
    (
        ".github/workflows/nightly.yml",
        "check",
        "Upload the receipt",
        BY_REF,
    ),
    (
        ".github/workflows/nightly.yml",
        "image",
        "Upload the images",
        BY_REF,
    ),
    (
        ".github/workflows/nightly.yml",
        "suite",
        "Upload the suite report",
        BY_REF,
    ),
    (
        ".github/workflows/nightly.yml",
        "drt",
        "Upload the receipt",
        BY_REF,
    ),
    (
        ".github/workflows/release.yml",
        "assets",
        "Upload the assets",
        BY_REF,
    ),
    (
        ".github/workflows/run-record.yml",
        "record",
        "Upload the record",
        BY_RECORD,
    ),
    (
        ".github/workflows/usage.yml",
        "summary",
        "Upload the summary and its data",
        BY_REF,
    ),
    (
        ".github/workflows/weekly.yml",
        "image",
        "Upload the images",
        BY_REF,
    ),
    (
        ".github/workflows/weekly.yml",
        "suite",
        "Upload the suite report",
        BY_REF,
    ),
];

/// The events of the `on` of `document`, whether it is one event, a list
/// or a mapping.
fn events(document: &Yaml) -> Vec<&str> {
    match &document["on"] {
        Yaml::String(event) => vec![event.as_str()],
        Yaml::Array(events) => events.iter().filter_map(Yaml::as_str).collect(),
        Yaml::Hash(events) => events.keys().filter_map(Yaml::as_str).collect(),
        _ => Vec::new(),
    }
}

/// Whether the condition `if` of `job` is `github.ref == 'refs/heads/main'`,
/// written with or without `${{ }}`.
fn on_main(job: &Yaml) -> bool {
    job["if"].as_str().is_some_and(|text| {
        let text = text.trim();
        let text = (text.strip_prefix("${{"))
            .and_then(|text| text.strip_suffix("}}"))
            .unwrap_or(text);
        text.trim() == "github.ref == 'refs/heads/main'"
    })
}

/// Whether `job` of `document` runs on `main` only: the workflow runs on
/// pushes to `main`, on a schedule, which runs the default branch, or on a
/// manual run, and then the job requires `main`.
fn main_only(document: &Yaml, job: &Yaml) -> bool {
    let events = events(document);
    let known = |event: &&str| ["push", "schedule", "workflow_dispatch"].contains(event);
    let push = &document["on"]["push"];
    let branches = push["branches"]
        .as_vec()
        .map(|branches| branches.iter().filter_map(Yaml::as_str).collect::<Vec<_>>());
    !events.is_empty()
        && events.iter().all(known)
        && (!events.contains(&"push") || branches == Some(vec!["main"]))
        && (!events.contains(&"workflow_dispatch") || on_main(job))
}

/// The values of `retention-days` that the rule allows for an upload of
/// `job` in `document`: in the record workflow, the retention of the
/// recorded run alone; elsewhere [`BY_REF`], 90 for a job that runs on
/// `main` only and 30 in a workflow that runs on pull requests only.
fn allowed_retention(document: &Yaml, job: &Yaml) -> Vec<&'static str> {
    let events = events(document);
    if events.contains(&"workflow_run") {
        return vec![BY_RECORD];
    }
    let mut allowed = vec![BY_REF];
    if main_only(document, job) {
        allowed.push("90");
    }
    if events == ["pull_request"] {
        allowed.push("30");
    }
    allowed
}

/// The upload steps of `document`: the key of the job, the name of the
/// step and its `retention-days` as text, if it has one.
fn uploads(document: &Yaml) -> Vec<(&str, &Yaml, &str, Option<String>)> {
    let mut found = Vec::new();
    for (key, job) in jobs(document) {
        for step in job["steps"].as_vec().into_iter().flatten() {
            if !uses(step, "actions/upload-artifact") {
                continue;
            }
            let days = match &step["with"]["retention-days"] {
                Yaml::String(text) => Some(text.clone()),
                Yaml::Integer(days) => Some(days.to_string()),
                _ => None,
            };
            let name = step["name"].as_str().unwrap_or("(unnamed)");
            found.push((key, job, name, days));
        }
    }
    found
}

/// The problems of the retention of the uploads of `document`: each upload
/// writes a `retention-days` that the rule allows.
fn retention_problems(document: &Yaml) -> Vec<String> {
    let mut problems = Vec::new();
    for (key, job, name, days) in uploads(document) {
        match days {
            None => problems.push(format!("job {key}, step {name}: no retention-days")),
            Some(days) if !allowed_retention(document, job).contains(&days.as_str()) => {
                problems.push(format!(
                    "job {key}, step {name}: retention-days {days} does not follow the rule"
                ));
            }
            Some(_) => {}
        }
    }
    problems
}

#[test]
fn every_upload_keeps_its_artifact_by_the_retention_rule() {
    let mut found = Vec::new();
    for (path, document) in workflows() {
        assert_eq!(
            retention_problems(&document),
            Vec::<String>::new(),
            "{path}"
        );
        for (key, _, name, days) in uploads(&document) {
            found.push((path.clone(), key.to_string(), name.to_string(), days));
        }
    }
    found.sort();
    let mut expected: Vec<_> = (RETENTION.iter())
        .map(|(path, key, name, days)| {
            let days = Some(days.to_string());
            (path.to_string(), key.to_string(), name.to_string(), days)
        })
        .collect();
    expected.sort();
    assert_eq!(found, expected);
    // Each row of the table keeps to the rule of its workflow.
    let pull_request = "on:\n  pull_request:\n    branches: [main]\n";
    let both = "on:\n  pull_request:\n  push:\n    branches: [main]\n";
    let main = "on:\n  push:\n    branches: [main]\n  schedule:\n    - cron: \"1 2 * * *\"\n";
    let manual = "on:\n  workflow_dispatch:\n";
    let record = "on:\n  workflow_run:\n    workflows: [a]\n  workflow_dispatch:\n";
    let upload = |on: &str, condition: &str, days: &str| {
        parse(&format!(
            "{on}jobs:\n  a:\n{condition}    steps:\n      - name: Upload\n        \
             uses: actions/upload-artifact@1\n        with:\n          name: a\n{days}"
        ))
    };
    let days = |value: &str| format!("          retention-days: {value}\n");
    let main_job = "    if: github.ref == 'refs/heads/main'\n";
    for (on, condition, value) in [
        (both, "", BY_REF),
        (pull_request, "", BY_REF),
        (pull_request, "", "30"),
        (main, "", "90"),
        (main, "", BY_REF),
        (manual, main_job, "90"),
        (
            manual,
            "    if: ${{ github.ref == 'refs/heads/main' }}\n",
            "90",
        ),
        (record, "", BY_RECORD),
    ] {
        let document = upload(on, condition, &days(value));
        assert_eq!(
            retention_problems(&document),
            Vec::<String>::new(),
            "{on}{value}"
        );
    }
    let wrong = |value: &str| {
        format!("job a, step Upload: retention-days {value} does not follow the rule")
    };
    for (on, condition, value, problem) in [
        (
            both,
            "",
            None,
            "job a, step Upload: no retention-days".to_string(),
        ),
        (both, "", Some("30"), wrong("30")),
        (main, "", Some("30"), wrong("30")),
        (both, "", Some("90"), wrong("90")),
        (pull_request, "", Some("90"), wrong("90")),
        (manual, "", Some("90"), wrong("90")),
        ("on:\n  push:\n", "", Some("90"), wrong("90")),
        ("on: push\n", "", Some("90"), wrong("90")),
        (both, "", Some(BY_RECORD), wrong(BY_RECORD)),
        (record, "", Some(BY_REF), wrong(BY_REF)),
        (record, "", Some("90"), wrong("90")),
    ] {
        let document = upload(on, condition, &value.map(days).unwrap_or_default());
        assert_eq!(retention_problems(&document), [problem], "{on}{value:?}");
    }
}

/// Whether `step` uses the action `action`, such as
/// `actions/upload-artifact`, pinned to some commit.
fn uses(step: &Yaml, action: &str) -> bool {
    (step["uses"].as_str()).is_some_and(|uses| {
        uses.strip_prefix(action)
            .is_some_and(|rest| rest.starts_with('@'))
    })
}

/// The problems of the downloads of `document`: each takes the name of its
/// artifact from an output of a job that its job needs, and that output is
/// the name of an upload of that job, so that a rerun of the downloading
/// job alone finds the artifact of the attempt that wrote it.
fn download_problems(document: &Yaml) -> Vec<String> {
    let all = jobs(document);
    let mut problems = Vec::new();
    for (key, job) in &all {
        let downloads = (job["steps"].as_vec().into_iter().flatten())
            .filter(|step| uses(step, "actions/download-artifact"));
        for step in downloads {
            let name = step["with"]["name"].as_str().unwrap_or_default();
            let output = (name.strip_prefix("${{ needs."))
                .and_then(|rest| rest.strip_suffix(" }}"))
                .and_then(|rest| rest.split_once(".outputs."));
            let Some((from, output)) = output else {
                problems.push(format!(
                    "job {key} downloads {name:?}, not an output of a job that it needs"
                ));
                continue;
            };
            if !needs(job).contains(&from) {
                problems.push(format!("job {key} does not need job {from}"));
                continue;
            }
            let upstream = (all.iter())
                .find(|(other, _)| *other == from)
                .map(|(_, job)| *job);
            let value = upstream.and_then(|job| job["outputs"][output].as_str());
            let uploaded = (upstream.into_iter())
                .flat_map(|job| job["steps"].as_vec().into_iter().flatten())
                .filter(|step| uses(step, "actions/upload-artifact"))
                .any(|step| value.is_some() && step["with"]["name"].as_str() == value);
            if !uploaded {
                problems.push(format!(
                    "the output {output} of job {from} is not the name of one of its uploads"
                ));
            }
        }
    }
    problems
}

#[test]
fn a_download_takes_the_name_of_its_artifact_from_the_job_that_uploaded_it() {
    let mut downloads = 0;
    for path in LINES {
        let document = workflow(path);
        assert_eq!(download_problems(&document), Vec::<String>::new(), "{path}");
        downloads += (steps(&document).into_iter())
            .filter(|step| uses(step, "actions/download-artifact"))
            .count();
    }
    assert_eq!(downloads, 4);
    let good = "jobs:\n  image:\n    outputs:\n      artifact: images-${{ github.run_attempt }}\n    \
                steps:\n      - uses: actions/upload-artifact@1\n        with:\n          \
                name: images-${{ github.run_attempt }}\n  suite:\n    needs: image\n    steps:\n      \
                - uses: actions/download-artifact@2\n        with:\n          \
                name: ${{ needs.image.outputs.artifact }}\n";
    assert_eq!(download_problems(&parse(good)), Vec::<String>::new());
    let cases = [
        (
            good.replace(
                "name: ${{ needs.image.outputs.artifact }}",
                "name: images-${{ github.run_attempt }}",
            ),
            "job suite downloads \"images-${{ github.run_attempt }}\", not an output of a job that \
             it needs",
        ),
        (
            good.replace("    needs: image\n", ""),
            "job suite does not need job image",
        ),
        (
            good.replace("artifact: images-", "artifact: other-"),
            "the output artifact of job image is not the name of one of its uploads",
        ),
        (
            good.replace("outputs.artifact }}", "outputs.missing }}"),
            "the output missing of job image is not the name of one of its uploads",
        ),
    ];
    for (text, problem) in cases {
        assert_eq!(download_problems(&parse(&text)), [problem], "{text}");
    }
}

/// The workflow of the gate.
const FORMAL: &str = ".github/workflows/formal.yml";
/// The workflow of the measurement jobs of the gate.
const MEASURE: &str = ".github/workflows/formal-measure.yml";
/// The workflow of the calibration target.
const CALIBRATION: &str = ".github/workflows/formal-calibration.yml";
/// The jobs of the gate in the formal workflows: the file and the key.
const GATE_JOBS: [(&str, &str); 9] = [
    (FORMAL, "gate"),
    (FORMAL, "lane"),
    (FORMAL, "shard"),
    (FORMAL, "parts"),
    (FORMAL, "scoped"),
    (CALIBRATION, "calibration"),
    (CALIBRATION, "lane"),
    (CALIBRATION, "shard"),
    (CALIBRATION, "merge"),
];
/// What their uploads may hold: receipts and the base records of the lanes,
/// summaries, the records of the run and the logs of the run packed into
/// `logs.tar.gz`.
const GATE_UPLOADS: [&str; 8] = [
    "artifacts/formal/runs/*/receipt.json",
    "artifacts/formal/runs/*/base.json",
    "artifacts/formal/summary.md",
    "artifacts/formal/merge/record.json",
    "artifacts/formal/merge/summary.md",
    "artifacts/formal/logs.tar.gz",
    "artifacts/formal/job.txt",
    "artifacts/formal/event.json",
];
/// The archive of the logs of a run.
const PACKED_LOGS: &str = "artifacts/formal/logs.tar.gz";

/// The paths that the upload `step` names, one on each line.
fn upload_paths(step: &Yaml) -> Vec<&str> {
    let paths = step["with"]["path"].as_str().unwrap_or_default();
    (paths.lines().map(str::trim))
        .filter(|path| !path.is_empty())
        .collect()
}

/// The problems of the uploads of `job`: a path that [`GATE_UPLOADS`] does
/// not list, and an archive of logs that no step of the job writes.
fn gate_upload_problems(job: &Yaml) -> Vec<String> {
    let written = (scripts_of(job).into_iter())
        .any(|script| script.contains(&format!("tar -czf {PACKED_LOGS}")));
    let mut problems = Vec::new();
    for step in steps_using(job, "actions/upload-artifact") {
        let paths = upload_paths(step);
        for path in &paths {
            if !GATE_UPLOADS.contains(path) {
                problems.push(format!("uploads {path}"));
            }
        }
        if paths.contains(&PACKED_LOGS) && !written {
            problems.push("uploads logs.tar.gz, which no step writes".to_string());
        }
    }
    problems
}

/// The artifact that the first upload of `job` names.
fn upload_name(job: &Yaml) -> &str {
    let uploads = steps_using(job, "actions/upload-artifact");
    let name = (uploads.first().copied()).and_then(|step| step["with"]["name"].as_str());
    name.expect("an upload with a name")
}

/// The script of the step of `job` with the id `id`.
fn script_with_id<'a>(job: &'a Yaml, id: &str) -> &'a str {
    let mut steps = job["steps"].as_vec().into_iter().flatten();
    let found = steps.find(|step| step["id"].as_str() == Some(id));
    let script = found.and_then(|step| step["run"].as_str());
    script.unwrap_or_else(|| panic!("a step {id} with a script"))
}

#[test]
fn the_jobs_of_the_gate_upload_receipts_summaries_records_and_packed_logs() {
    let documents = [FORMAL, CALIBRATION].map(|path| (path, workflow(path)));
    for (path, key) in GATE_JOBS {
        let (_, document) = (documents.iter())
            .find(|(file, _)| *file == path)
            .expect("a formal workflow");
        let job = &document["jobs"][key];
        let uploads = steps_using(job, "actions/upload-artifact");
        assert_eq!(uploads.len(), 1, "{path}: {key}");
        assert_eq!(
            gate_upload_problems(job),
            Vec::<String>::new(),
            "{path}: {key}"
        );
        // Every job but the merge of the parts runs the gate and uploads its
        // logs packed.
        let packed = upload_paths(uploads[0]).contains(&PACKED_LOGS);
        assert_eq!(packed, !["parts", "merge"].contains(&key), "{path}: {key}");
    }
    // The logs of a run are not uploaded as they are.
    let logs = parse(
        "steps:\n  - uses: actions/upload-artifact@1\n    with:\n      path: |\n        \
         artifacts/formal/runs/*/receipt.json\n        artifacts/formal/runs/*/logs/\n",
    );
    assert_eq!(
        gate_upload_problems(&logs),
        ["uploads artifacts/formal/runs/*/logs/"]
    );
    // An archive needs a step that writes it.
    let unwritten = format!(
        "steps:\n  - run: tar -czf other.tar.gz logs\n  - uses: actions/upload-artifact@1\n    \
         with:\n      path: {PACKED_LOGS}\n"
    );
    assert_eq!(
        gate_upload_problems(&parse(&unwritten)),
        ["uploads logs.tar.gz, which no step writes"]
    );
    let written = unwritten.replace("other.tar.gz", PACKED_LOGS);
    assert_eq!(gate_upload_problems(&parse(&written)), Vec::<String>::new());
}

/// Runs the step that computes the limits of `formal` in a new directory
/// with the registry `registry`, on the event `event` with the input
/// `mutants`: its exit status, its standard error and its outputs.
fn limits_step(registry: &str, event: &str, mutants: &str) -> (Option<i32>, String, String) {
    let formal = workflow(FORMAL);
    let step = step_named(
        &formal["jobs"]["limits"],
        "Compute the limits from the registered budgets",
    );
    let script = step["run"].as_str().expect("a script");
    let scratch = crate::common::scratch::Scratch::temporary("limits");
    scratch.write("verification/targets.json", registry);
    scratch.write("verification/lanes.json", r#"{"schema": 1, "lanes": []}"#);
    scratch.write("step.sh", script);
    let output = std::process::Command::new("bash")
        .args(["--noprofile", "--norc", "-eo", "pipefail", "step.sh"])
        .current_dir(&scratch.0)
        .env_clear()
        .env("PATH", std::env::var_os("PATH").unwrap_or_default())
        .env("GITHUB_OUTPUT", scratch.0.join("output"))
        .envs([
            ("GITHUB_EVENT_NAME", event),
            ("MUTANTS", mutants),
            ("SCOPED", "[]"),
        ])
        .output()
        .expect("run the step");
    let outputs = std::fs::read_to_string(scratch.0.join("output")).unwrap_or_default();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    (output.status.code(), stderr, outputs)
}

#[test]
fn the_source_mutants_of_a_manual_run_follow_its_qualification_job() {
    let formal = workflow(FORMAL);
    let jobs = &formal["jobs"];
    let job = &jobs["mutants"];
    // Each item of the input is a job of the matrix that `formal limits`
    // gives, after the qualification job of the run, also when that failed.
    let condition = "${{ !cancelled() && needs.limits.result == 'success' && \
                     needs.limits.outputs.mutants != '[]' }}";
    assert_eq!(
        (needs(job), job["if"].as_str()),
        (vec!["limits", "gate"], Some(condition))
    );
    assert_eq!(
        job["strategy"]["matrix"]["include"].as_str(),
        Some("${{ fromJSON(needs.limits.outputs.mutants) }}")
    );
    assert_eq!(job["strategy"]["fail-fast"].as_bool(), Some(false));
    assert_eq!(
        jobs["limits"]["outputs"]["mutants"].as_str(),
        Some("${{ steps.limits.outputs.mutants }}")
    );
    let step = step_named(
        &jobs["limits"],
        "Compute the limits from the registered budgets",
    );
    assert_eq!(
        step["env"]["MUTANTS"].as_str(),
        Some("${{ inputs.mutants }}")
    );
    let operators = format!("case \" {} \" in", crate::formal::mutants::OPERATORS);
    assert!(
        step["run"].as_str().is_some_and(|s| s.contains(&operators)),
        "the operators of formal mutants"
    );
    // It downloads the qualification receipt of the run, of any attempt,
    // into the directory that it gives the run.
    let downloads = steps_using(job, "actions/download-artifact");
    assert_eq!(downloads.len(), 1);
    let with = &downloads[0]["with"];
    let head = "${{ github.event.pull_request.head.sha || github.sha }}";
    let pattern = format!("formal-part-qualification-{head}-*");
    assert_eq!(with["pattern"].as_str(), Some(pattern.as_str()));
    assert_eq!(
        with["path"].as_str(),
        Some("artifacts/formal/qualification")
    );
    assert_eq!(with["merge-multiple"].as_bool(), Some(true));
    let run = script_with_id(job, "mutants");
    let variable = format!(
        "--env {}=\"$GITHUB_WORKSPACE/artifacts/formal/qualification\"",
        crate::formal::mutants::QUALIFICATION
    );
    assert!(run.contains(&variable), "{run}");
    assert!(
        run.ends_with("formal mutants \"$TARGET\" \"${arguments[@]}\"\n"),
        "{run}"
    );
    let attempt = "${{ github.run_attempt }}";
    let name = format!("formal-mutants-${{{{ matrix.key }}}}-{head}-{attempt}");
    assert_eq!(upload_name(job), name);
    // Each job is named by its target and its number among the items of
    // that target, and so is that of the calibration, after the
    // qualification job of the calibration on the events that run it.
    let named = "mutants ${{ matrix.target }} ${{ matrix.n }}";
    assert_eq!(
        job["name"].as_str(),
        Some(format!("formal {named}").as_str())
    );
    let calibration = workflow(CALIBRATION);
    let copy = &calibration["jobs"]["mutants"];
    let copied = format!("calibration {named}");
    assert_eq!(copy["name"].as_str(), Some(copied.as_str()));
    let events = "(github.event_name == 'pull_request' || \
                  (github.event_name == 'workflow_dispatch' && inputs.mutants))";
    let condition =
        format!("${{{{ !cancelled() && needs.calibration.result != 'skipped' && {events} }}}}");
    assert_eq!(
        (needs(copy), copy["if"].as_str()),
        (vec!["calibration"], Some(condition.as_str()))
    );
    let parts = steps_using(&jobs["parts"], "actions/download-artifact");
    let pattern = parts[0]["with"]["pattern"].as_str().unwrap_or_default();
    assert!(!name.starts_with(pattern.split('*').next().unwrap_or(pattern)));
    // The items of a manual run, two of one target and one of another, each
    // with its arguments and an artifact of its own; where jq is on the path,
    // as on the runners.
    if !has_jq() {
        eprintln!("skipped: jq is not on the path");
        return;
    }
    let registry = r#"{"schema": 3, "targets": [{"name": "a"}, {"name": "b-2", "state": "formal"},
        {"name": "p", "state": "planned"}]}"#;
    let (code, stderr, outputs) = limits_step(
        registry,
        "workflow_dispatch",
        "b-2:literal@1/2  a b-2:literal@2/2",
    );
    assert_eq!(code, Some(0), "{stderr}");
    let line = (outputs.lines()).find_map(|line| line.strip_prefix("mutants="));
    let rows: serde_json::Value = serde_json::from_str(line.expect("the output")).expect("JSON");
    let rows = rows.as_array().expect("the rows");
    let field = |key: &str| Vec::from_iter(rows.iter().map(|row| row[key].clone()));
    let strings = |values: &[&str]| Vec::from_iter(values.iter().map(|v| serde_json::json!(v)));
    assert_eq!(field("target"), strings(&["b-2", "a", "b-2"]));
    assert_eq!(field("key"), strings(&["b-2-1", "a-1", "b-2-2"]));
    assert_eq!(
        field("args"),
        strings(&[
            "--operator literal --part 1/2",
            "",
            "--operator literal --part 2/2"
        ])
    );
    assert_eq!(field("n"), [1, 1, 2].map(|n| serde_json::json!(n)));
    let keys = std::collections::BTreeSet::from_iter(field("key").iter().map(ToString::to_string));
    assert_eq!(keys.len(), rows.len());
    let (code, _, outputs) = limits_step(registry, "workflow_dispatch", "a:ordering+equality");
    assert_eq!(code, Some(0));
    assert!(
        outputs.contains(r#""args":"--operator ordering --operator equality""#),
        "{outputs}"
    );
    // As many items as may name one target.
    let twelve = "a:condition@1/4 a:condition@2/4 a:condition@3/4 a:condition@4/4 a:literal@1/3 \
                  a:literal@2/3 a:literal@3/3 a:ordering@1/2 a:ordering@2/2 a:arithmetic \
                  a:logical+negation a:equality+bitwise+method";
    let (code, stderr, outputs) = limits_step(registry, "workflow_dispatch", twelve);
    assert_eq!(code, Some(0), "{stderr}");
    let line = (outputs.lines()).find_map(|line| line.strip_prefix("mutants="));
    let rows: Vec<serde_json::Value> =
        serde_json::from_str(line.expect("the output")).expect("JSON");
    let keys = Vec::from_iter(
        rows.iter()
            .map(|row| row["key"].as_str().unwrap_or_default()),
    );
    assert_eq!(keys, Vec::from_iter((1..=12).map(|n| format!("a-{n}"))));
    // No job of source mutants on another event, or without an item.
    for (event, input) in [
        ("workflow_dispatch", ""),
        ("schedule", "a"),
        ("pull_request", "a"),
    ] {
        let (code, _, outputs) = limits_step(registry, event, input);
        assert_eq!(code, Some(0), "{event}");
        assert!(outputs.contains("mutants=[]\n"), "{event}: {outputs}");
    }
    // Items that the job refuses before any job runs.
    for (input, refusal) in [
        ("p", "p is not a formal target"),
        ("c", "c is not a formal target"),
        ("a:loops", "loops is not an operator of formal mutants"),
        (
            "a:literal@3/2",
            "is not the interval i of k of one operator",
        ),
        (
            "a:literal+method@1/2",
            "is not the interval i of k of one operator",
        ),
        ("a:literal@1/5", "is not <target>"),
        ("a@1/2", "is not <target>"),
        ("A", "is not <target>"),
        ("a:literal;id", "is not <target>"),
        (
            "a a a a a a a a a a a a a",
            "more than 12 items name the target a",
        ),
    ] {
        let (code, stderr, _) = limits_step(registry, "workflow_dispatch", input);
        assert_eq!(code, Some(1), "{input}");
        assert!(stderr.contains(refusal), "{input}: {stderr}");
    }
}

#[test]
fn the_parts_of_a_run_are_named_for_the_merge_that_downloads_them() {
    let head = "${{ github.event.pull_request.head.sha || github.sha }}";
    let attempt = "${{ github.run_attempt }}";
    let formal = workflow(FORMAL);
    let calibration = workflow(CALIBRATION);
    let (gate, lane, shard, merge) = (
        &formal["jobs"]["gate"],
        &formal["jobs"]["lane"],
        &formal["jobs"]["shard"],
        &formal["jobs"]["parts"],
    );
    // Each part names its artifact by the part, with `-` for `/`, the commit
    // and the attempt: a lane and the part of a target by the key that the
    // job `formal limits` gives its row.
    let qualification = format!("formal-part-qualification-{head}-{attempt}");
    assert_eq!(upload_name(gate), qualification);
    let keyed = format!("formal-part-${{{{ matrix.key }}}}-{head}-{attempt}");
    assert_eq!(
        (upload_name(lane), upload_name(shard)),
        (keyed.as_str(), keyed.as_str())
    );
    for (job, id) in [
        (gate, "gate"),
        (lane, "lane"),
        (lane, "comparator"),
        (shard, "shard"),
    ] {
        assert!(
            script_with_id(job, id).contains("--env GITHUB_RUN_ATTEMPT"),
            "{id}"
        );
    }
    // The merge runs after them when the gate ran, unless the run was
    // cancelled, on the runner, with a limit that the record of the run
    // reads; its output names the artifact of its record for the verdicts.
    assert_eq!(merge["name"].as_str(), Some("formal parts"));
    assert_eq!(needs(merge), ["gate", "lane", "shard"]);
    assert_eq!(
        merge["if"].as_str(),
        Some("${{ !cancelled() && needs.gate.result != 'skipped' }}")
    );
    assert!(merge["timeout-minutes"].as_i64().is_some());
    assert_eq!(
        merge["outputs"]["record"].as_str(),
        Some(upload_name(merge))
    );
    let record = format!("formal-merge-{head}-{attempt}");
    assert_eq!(upload_name(merge), record);
    assert!(
        scripts_of(merge)
            .iter()
            .all(|script| !script.contains("docker"))
    );
    // It downloads every attempt of every part of the run below one path,
    // without merging them: a single artifact into the path itself, several
    // each into a directory of its own, where the merge step finds the
    // receipts at any depth.
    let downloads = steps_using(merge, "actions/download-artifact");
    assert_eq!(downloads.len(), 1);
    let with = &downloads[0]["with"];
    let pattern = format!("formal-part-*-{head}-*");
    assert_eq!(with["pattern"].as_str(), Some(pattern.as_str()));
    assert_eq!(with["path"].as_str(), Some("artifacts/formal/parts"));
    assert!(with["name"].is_badvalue() && with["merge-multiple"].is_badvalue());
    // Its first step records the start of the job for the merge.
    let steps = merge["steps"].as_vec().expect("the steps");
    let first = steps[0]["run"].as_str().unwrap_or_default();
    let started = format!("{}=", crate::formal::merge::STARTED);
    assert!(
        first.contains(&started) && first.contains("\"$GITHUB_ENV\""),
        "{first}"
    );
    let merged = script_with_id(merge, "merge");
    assert!(merged.contains("deadline.sh --stop-commands"), "{merged}");
    assert!(
        merged.contains("formal merge \"${receipts[@]}\""),
        "{merged}"
    );
    // The calibration names the part of its qualification job with its own
    // prefix, which the artifact of the planned example does not have.
    let job = &calibration["jobs"]["calibration"];
    let rows = job["strategy"]["matrix"]["include"]
        .as_vec()
        .expect("the matrix");
    let prefix = "calibration-formal-part-";
    assert_eq!(
        rows[0]["artifact"].as_str(),
        Some("calibration-formal-part-qualification")
    );
    assert!(
        !rows[1]["artifact"]
            .as_str()
            .expect("an artifact")
            .starts_with(prefix)
    );
    let artifact = format!("${{{{ matrix.artifact }}}}-{head}-{attempt}");
    assert_eq!(upload_name(job), artifact);
    let merge = &calibration["jobs"]["merge"];
    assert_eq!(needs(merge), ["calibration", "lane", "shard"]);
    assert_eq!(
        merge["if"].as_str(),
        Some("${{ !cancelled() && needs.calibration.result != 'skipped' }}")
    );
    // The merge of the calibration has a group of its own. The merge of an
    // older run whose parts a newer event cancelled still runs and fails;
    // only the latest run of a pull request counts. The runs of formal share
    // the group of their pull request, which cancels the whole older run.
    let concurrency = &calibration["jobs"]["merge"]["concurrency"];
    let own = concurrency["group"]
        .as_str()
        .is_some_and(|text| text.starts_with("formal-calibration-merge-"));
    assert!(own);
    assert_eq!(
        concurrency["cancel-in-progress"].as_str(),
        Some("${{ github.event_name == 'pull_request' }}")
    );
    assert!(formal["jobs"]["parts"]["concurrency"].is_badvalue());
}

#[test]
fn the_calibration_shard_and_merge_run_the_steps_of_those_of_formal() {
    let formal = workflow(FORMAL);
    let calibration = workflow(CALIBRATION);
    let emit = |steps: &Yaml| {
        let mut text = String::new();
        let mut emitter = yaml_rust2::YamlEmitter::new(&mut text);
        emitter.dump(steps).expect("the steps");
        text
    };
    // The steps as parsed, so their comments may differ: in the calibration,
    // the flag of its layout and the prefixes of its artifacts, at most once
    // each, as counted below.
    let replaced = [
        (" --calibration", ""),
        ("calibration-formal-part-", "formal-part-"),
        ("formal-calibration-merge-", "formal-merge-"),
        ("formal-calibration-mutants-", "formal-mutants-"),
        (
            "verification/qualification/calibration/mutants/",
            "verification/mutants/",
        ),
    ];
    let pairs = [
        ("lane", "lane"),
        ("shard", "shard"),
        ("parts", "merge"),
        ("mutants", "mutants"),
    ];
    let counts = [
        [2, 1, 0, 0, 0],
        [1, 1, 0, 0, 0],
        [1, 1, 1, 0, 0],
        [1, 1, 0, 1, 1],
    ];
    for ((key, copy), counts) in pairs.into_iter().zip(counts) {
        let own = emit(&formal["jobs"][key]["steps"]);
        // The lane job of the calibration has one step more, on the challenges
        // that its comparator is to reject.
        let mut steps = calibration["jobs"][copy]["steps"].clone();
        if let Yaml::Array(steps) = &mut steps {
            steps.retain(|step| step["name"].as_str() != Some(CHALLENGES_STEP));
        }
        let mut copied = emit(&steps);
        let found = replaced.map(|(from, _)| copied.matches(from).count());
        assert_eq!(found, counts, "{key}");
        for (from, to) in replaced {
            copied = copied.replace(from, to);
        }
        assert_eq!(copied, own, "{key}");
    }
    // The jobs as well, but for their names, their needs and conditions, the
    // matrix of the shards, the concurrency of the calibration and the
    // output of the merge of formal.
    let settings = |job: &Yaml| {
        let mut job = job.as_hash().expect("a job").clone();
        for key in ["name", "needs", "if", "steps", "concurrency", "outputs"] {
            job.remove(&Yaml::String(key.to_string()));
        }
        let strategy = job.get_mut(&Yaml::String("strategy".to_string()));
        if let Some(strategy) = strategy.and_then(Yaml::as_mut_hash) {
            strategy.remove(&Yaml::String("matrix".to_string()));
        }
        job
    };
    for (key, copy) in pairs {
        let (own, copied) = (&formal["jobs"][key], &calibration["jobs"][copy]);
        assert_eq!(settings(copied), settings(own), "{key}");
    }
    // The lanes and the shards run on the events of the qualification job.
    let jobs = &calibration["jobs"];
    for key in ["lane", "shard"] {
        assert_eq!(jobs[key]["if"], jobs["calibration"]["if"]);
        assert!(jobs[key]["if"].as_str().is_some());
    }
}

/// The step of `job` named `name`.
fn step_named<'a>(job: &'a Yaml, name: &str) -> &'a Yaml {
    let mut steps = job["steps"].as_vec().into_iter().flatten();
    let found = steps.find(|step| step["name"].as_str() == Some(name));
    found.unwrap_or_else(|| panic!("a step {name}"))
}

/// The names of the steps of `job`, in their order.
fn step_names(job: &Yaml) -> Vec<&str> {
    (job["steps"].as_vec().into_iter().flatten())
        .map(|step| step["name"].as_str().unwrap_or_default())
        .collect()
}

/// The step that runs the comparator of a lane and those that remove its
/// container and check its challenges, and the step that copies xtask for
/// it before the base run.
const COMPARATOR_STEP: &str = "Run the comparator in its own container";
const XTASK_COPY: &str = "Copy xtask for the comparator";
const COMPARATOR_REMOVAL: &str = "Remove the container of the comparator";
const CHALLENGES_STEP: &str = "Check that the comparator rejects the fixed challenges";
/// The security options that the container of the comparator leaves
/// unconfined, which the sandbox of `lake comparator` needs.
const UNCONFINED: [&str; 3] = [
    "seccomp=unconfined",
    "apparmor=unconfined",
    "systempaths=unconfined",
];

#[test]
fn the_comparator_runs_after_the_base_run_of_a_lane_in_a_container_of_its_own() {
    use crate::formal::{comparator, run::RECEIPT_MARGIN};
    let formal = workflow(FORMAL);
    let calibration = workflow(CALIBRATION);
    let gate = &formal["jobs"]["lane"];
    let run = &calibration["jobs"]["lane"];
    // The qualification job keeps no stage and runs no comparator.
    let job = &formal["jobs"]["gate"];
    let qualification = script_with_id(job, "gate");
    assert!(
        qualification.ends_with("formal run --shard qualification\n"),
        "{qualification}"
    );
    assert!(
        step_names(job)
            .iter()
            .all(|name| *name != COMPARATOR_STEP && *name != XTASK_COPY)
    );
    let rows = calibration["jobs"]["calibration"]["strategy"]["matrix"]["include"]
        .as_vec()
        .expect("the matrix");
    assert_eq!(rows[0]["key"].as_str(), Some("run"));
    assert_eq!(rows[0]["args"].as_str(), Some("--shard qualification"));
    // The base run of a lane keeps its stage, and the comparator runs on it
    // after the container of the base run is removed; its own container is
    // removed after it within a minute.
    assert!(script_with_id(gate, "lane").contains("formal run --shard \"$PART\" --keep"));
    for job in [gate, run] {
        let names = step_names(job);
        let at = |name: &str| names.iter().position(|step| *step == name);
        let gate = names
            .iter()
            .position(|step| step.starts_with("Run the lane"));
        let gate = gate.expect("the step of the base run");
        assert_eq!(at("Remove the container of the gate"), Some(gate + 1));
        assert_eq!(at(COMPARATOR_STEP), Some(gate + 2));
        assert_eq!(at(COMPARATOR_REMOVAL), Some(gate + 3));
        let removal = step_named(job, COMPARATOR_REMOVAL);
        assert_eq!(removal["timeout-minutes"].as_i64(), Some(1));
        let always = removal["if"].as_str().unwrap_or_default();
        assert!(always.contains("always()"), "{always}");
        // Right after xtask is built, before the gate, a copy of it goes
        // outside the checkout, which no container of the gate mounts.
        assert_eq!(at(XTASK_COPY), at("Build xtask").map(|at| at + 1));
        let copy = step_named(job, XTASK_COPY);
        assert_eq!(copy["timeout-minutes"].as_i64(), Some(1));
        assert!(copy["if"].is_badvalue());
        let copied = copy["run"].as_str().unwrap_or_default();
        let line = "cp xtask/target/debug/xtask \"$RUNNER_TEMP/xtask\"";
        assert_eq!(copied.lines().next(), Some(line));
        let script = step_named(job, names[gate])["run"]
            .as_str()
            .unwrap_or_default();
        assert!(!script.contains("RUNNER_TEMP"), "{script}");
    }
    let copy = |job: &Yaml| step_named(job, XTASK_COPY).clone();
    assert_eq!(copy(gate), copy(run));
    // It runs unless the run was cancelled or the probe of the gate failed,
    // under the deadline of the part and its receipt, which `deadline.sh`
    // kills a minute later and the step ends a minute after that.
    let step = step_named(gate, COMPARATOR_STEP);
    assert_eq!(step["id"].as_str(), Some("comparator"));
    assert_eq!(
        step["if"].as_str(),
        Some("${{ !cancelled() && steps.probe.outcome == 'success' }}")
    );
    let deadline = (comparator::BUDGET + RECEIPT_MARGIN).as_secs().div_ceil(60);
    assert_eq!(deadline, 35);
    assert_eq!(step["timeout-minutes"].as_i64(), Some(37));
    let script = step["run"].as_str().expect("a script");
    let lines: Vec<String> = (logical_lines(script).iter())
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect();
    let last = lines.last().expect("a command");
    let start = format!("exec bash {DEADLINE} --stop-commands {deadline}m 1m docker run --rm ");
    assert!(last.starts_with(&start), "{last}");
    assert!(
        last.ends_with("\"$IMAGE\" /krepi-xtask formal run --shard \"$PART\" --comparator"),
        "{last}"
    );
    // Unprivileged user namespaces are allowed on the runner, and the
    // container has the flags of the gate and the unconfined options; the
    // sandbox sees the stage through a second mount of the runs directory,
    // which the variable of the part names, and a read-only system Git
    // configuration that marks the packages of the image as safe; the part
    // runs the copy of xtask, mounted read-only.
    let runs = format!(
        "--volume \"$GITHUB_WORKSPACE/{}:/krepi-runs\" --env {}=/krepi-runs",
        crate::formal::run::RUNS,
        comparator::RUNS
    );
    for text in [
        "\"${gate_flags[@]}\" \"${relaxed[@]}\"",
        "--user \"$(id -u):$(id -g)\"",
        "--volume \"$GITHUB_WORKSPACE:$GITHUB_WORKSPACE\" --workdir \"$GITHUB_WORKSPACE\"",
        &runs,
        "--volume \"$RUNNER_TEMP/gitconfig:/etc/gitconfig:ro\"",
        "--volume \"$RUNNER_TEMP/xtask:/krepi-xtask:ro\"",
        "--env GITHUB_REF --env GITHUB_RUN_ID --env GITHUB_RUN_ATTEMPT",
        "--env KREPI_FORMAL_IMAGE=\"$IMAGE\"",
    ] {
        assert!(last.contains(text), "{text}");
    }
    let trimmed: Vec<&str> = script.lines().map(str::trim).collect();
    let sysctl = "sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0";
    let relaxed = [
        "relaxed=(--security-opt seccomp=unconfined --security-opt apparmor=unconfined",
        "--tmpfs /run/user --security-opt systempaths=unconfined)",
    ];
    let gitconfig = r#"printf '[safe]\n\tdirectory = *\n' > "$RUNNER_TEMP/gitconfig""#;
    for text in [sysctl, relaxed[0], relaxed[1], gitconfig] {
        assert!(trimmed.contains(&text), "{text}");
    }
    // Before it, a probe of the same container fails the step unless the
    // container runs as another user than root, on a read-only root file
    // system, without capabilities, new privileges or a network.
    let probe = (lines.iter()).position(|line| line.contains("<<'PROBE'"));
    let probe = probe.expect("the probe");
    let flags =
        "docker run --rm -i \"${gate_flags[@]}\" \"${relaxed[@]}\" --user \"$(id -u):$(id -g)\"";
    assert!(lines[probe].contains(flags), "{}", lines[probe]);
    let body = &lines[probe + 1..];
    let end = body.iter().position(|line| line.trim() == "PROBE");
    let body = &body[..end.expect("the end of the probe")];
    for check in [
        r#"[ "$(id -u)" != 0 ] || fail "the container runs as root""#,
        r#"*) fail "the root file system is not read-only" ;;"#,
        r#"grep -q '^CapBnd:[[:space:]]*0*$' /proc/self/status || fail "capabilities are left""#,
        r#"grep -q '^NoNewPrivs:[[:space:]]*1$' /proc/self/status || fail "new privileges are allowed""#,
        r#"[ "$(ls /sys/class/net)" = lo ] || fail "the container has a network""#,
    ] {
        assert!(body.iter().any(|line| line.trim() == check), "{check}");
    }
    assert_eq!(
        body.last().map(|line| line.trim()),
        Some("exit \"$status\"")
    );
    // The calibration runs the same steps in its lanes, with the flag of its
    // layout.
    let own = step_named(run, COMPARATOR_STEP);
    assert_eq!(own["if"], step["if"]);
    assert_eq!(own["timeout-minutes"], step["timeout-minutes"]);
    let copied = own["run"].as_str().expect("a script");
    assert_eq!(copied.matches(" --calibration").count(), 1);
    assert_eq!(copied.replace(" --calibration", ""), script);
    assert!(
        copied.contains("/krepi-xtask formal run --calibration --shard \"$PART\" --comparator")
    );
    let removal = |job: &Yaml| step_named(job, COMPARATOR_REMOVAL)["run"].clone();
    assert_eq!(removal(run), removal(gate));
    // The unconfined options are in these steps and in the measurement of
    // the comparator alone.
    let mut unconfined = Vec::new();
    for (path, document) in workflows() {
        for (key, job) in jobs(&document) {
            for step in job["steps"].as_vec().into_iter().flatten() {
                let text = step["run"].as_str().unwrap_or_default();
                if UNCONFINED.iter().any(|option| text.contains(option)) {
                    let name = step["name"].as_str().unwrap_or_default().to_string();
                    unconfined.push((path.clone(), key.to_string(), name));
                }
            }
        }
    }
    unconfined.sort();
    let measured = "Run lake comparator in each mode and container setting";
    assert_eq!(
        unconfined,
        [
            (CALIBRATION, "lane", COMPARATOR_STEP),
            (CANARY, "canary", COMPARATOR_STEP),
            (MEASURE, "comparator", measured),
            (FORMAL, "lane", COMPARATOR_STEP),
        ]
        .map(|(path, key, name)| (path.to_string(), key.to_string(), name.to_string()))
    );
}

/// The messages of Lake for a challenge whose statement is not that of the
/// solution, and for a challenge that does not permit an axiom that the
/// solution uses, `propext`.
const STATEMENT_MISMATCH: &str = "Challenge and solution theorem statement do not match";
const ILLEGAL_AXIOM: &str = "Illegal axiom detected: 'propext'";

#[test]
fn the_calibration_checks_that_the_comparator_rejects_its_fixed_challenges() {
    use crate::formal::comparator::PHASE;
    let calibration = workflow(CALIBRATION);
    let run = &calibration["jobs"]["lane"];
    // In the lane, after the comparator, unless the run was cancelled, and
    // before the summary and the upload.
    let names = step_names(run);
    let at = |name: &str| names.iter().position(|step| *step == name);
    let removal = at(COMPARATOR_REMOVAL).expect("the removal");
    assert_eq!(at(CHALLENGES_STEP), Some(removal + 1));
    let summary = at("Summarize the receipt and compress the logs");
    assert_eq!(summary, Some(removal + 2));
    let step = step_named(run, CHALLENGES_STEP);
    let condition = "${{ !cancelled() && matrix.name == 'calibration' }}";
    assert_eq!(step["if"].as_str(), Some(condition));
    // Without this lane every lane would skip the step.
    let lanes = &run["strategy"]["matrix"]["include"];
    let mut lanes = lanes.as_vec().expect("the lanes").iter();
    assert!(lanes.any(|lane| lane["name"].as_str() == Some("calibration")));
    assert_eq!(step["timeout-minutes"].as_i64(), Some(1));
    let script = step["run"].as_str().expect("a script");
    let units = [
        format!("{PHASE}-negative/axiom"),
        format!("{PHASE}-negative/statement"),
    ];
    let expected = format!("'[\"{}\",\"{}\"]'", units[0], units[1]);
    for text in [
        &expected,
        &format!("{PHASE}/calibration"),
        STATEMENT_MISMATCH,
        ILLEGAL_AXIOM,
        "PROOF_FAILURE",
        "VERIFIED",
        "echo \"::stop-commands::$token\"",
    ] {
        assert!(script.contains(text), "{text}");
    }
    // The script on receipts of the calibration, where jq is on the path as
    // on the runners; elsewhere the rest of the test has nothing to run.
    if !has_jq() {
        eprintln!("skipped: jq is not on the path");
        return;
    }
    let command = |unit: &str, class: &str, log: &str| {
        format!(r#"{{"unit": "{unit}", "class": "{class}", "stderr": {{"path": "logs/{log}"}}}}"#)
    };
    let good = format!(
        r#"{{"shard": "lane/calibration", "units": {{"comparator/calibration": {{"status": "VERIFIED"}}}},
        "commands": [{}, {}, {}]}}"#,
        command("comparator/calibration", "PASSED", "1.stderr"),
        command(&units[1], "PROOF_FAILURE", "2.stderr"),
        command(&units[0], "PROOF_FAILURE", "3.stderr"),
    );
    let logs = [
        ("1.stderr", String::new()),
        ("2.stderr", format!("error: {STATEMENT_MISMATCH}\n")),
        ("3.stderr", format!("note\nerror: {ILLEGAL_AXIOM}\n")),
    ];
    let judge = |receipt: &str, logs: &[(&str, String)]| {
        let scratch = crate::common::scratch::Scratch::temporary("challenges");
        scratch.write("script.sh", script);
        scratch.write(
            "artifacts/formal/runs/q/receipt.json",
            r#"{"shard": "qualification", "commands": []}"#,
        );
        scratch.write("artifacts/formal/runs/c/receipt.json", receipt);
        for (name, text) in logs {
            scratch.write(&format!("artifacts/formal/runs/c/logs/{name}"), text);
        }
        let output = std::process::Command::new("bash")
            .args(["--noprofile", "--norc", "-eo", "pipefail", "script.sh"])
            .current_dir(&scratch.0)
            .env("PART", "lane/calibration")
            .env("GITHUB_STEP_SUMMARY", scratch.0.join("summary.md"))
            .output()
            .expect("run the script");
        let summary = std::fs::read_to_string(scratch.0.join("summary.md")).unwrap_or_default();
        (output.status.code(), summary)
    };
    let (code, summary) = judge(&good, &logs);
    assert_eq!(code, Some(0), "{summary}");
    for line in [
        "- `comparator/calibration`: VERIFIED",
        "- `comparator-negative/statement`: PROOF_FAILURE",
        &format!("    error: {STATEMENT_MISMATCH}"),
        "- `comparator-negative/axiom`: PROOF_FAILURE",
        &format!("    error: {ILLEGAL_AXIOM}"),
    ] {
        assert!(
            summary.lines().any(|found| found == line),
            "{line}: {summary}"
        );
    }
    // Each failure fails the step: another class, a log without the message,
    // another unit of the calibration, another or a missing challenge, and
    // no receipt of the comparator.
    let other_log = [&logs[..2], &[("3.stderr", "error: other\n".to_string())]].concat();
    let failed = [
        (
            good.replacen("\"PROOF_FAILURE\"", "\"TOOL_FAILURE\"", 1),
            &logs[..],
            "- FAILED: comparator-negative/statement is TOOL_FAILURE, not PROOF_FAILURE",
        ),
        (
            good.clone(),
            &other_log[..],
            "- FAILED: the error log of comparator-negative/axiom does not hold: Illegal axiom \
             detected: 'propext'",
        ),
        (
            good.replace("\"VERIFIED\"", "\"REJECTED\""),
            &logs[..],
            "- FAILED: the unit comparator/calibration is not VERIFIED",
        ),
        (
            good.replace(&units[0], "comparator-negative/other"),
            &logs[..],
            "- FAILED: the challenges ran as the commands of \
             [\"comparator-negative/other\",\"comparator-negative/statement\"]",
        ),
        (
            good.replace("\"lane/calibration\"", "\"target/calibration/1\""),
            &logs[..],
            "- FAILED: the comparator left 0 receipts of lane/calibration, not one",
        ),
    ];
    for (receipt, logs, line) in failed {
        let (code, summary) = judge(&receipt, logs);
        assert_eq!(code, Some(1), "{summary}");
        assert!(
            summary.lines().any(|found| found == line),
            "{line}: {summary}"
        );
    }
}

/// The six checks of the gate, by the keys and the names of their jobs.
const GATE_CHECKS: [(&str, &str); 6] = [
    ("fast", "formal fast"),
    ("guard", "formal guard"),
    ("merge", "formal merge"),
    ("axioms", "formal axioms"),
    ("leanchecker", "formal leanchecker"),
    ("comparator", "formal comparator"),
];
/// The jobs of the verdicts of the record of the parts, and the condition
/// of each that the record must meet: the gate passes or a hard gate does.
const VERDICTS: [(&str, &str); 4] = [
    ("merge", ".passes"),
    ("axioms", ".gates.axioms == true"),
    ("leanchecker", ".gates.leanchecker == true"),
    ("comparator", ".gates.comparator == true"),
];
/// The condition of the jobs of the pull requests: they run unless the run
/// was cancelled, also when a job that they need failed or was skipped, and
/// are skipped only on another event than a pull request on main.
const ON_PULL_REQUESTS: &str = "${{ !cancelled() && !(github.event_name != 'pull_request' && github.ref == 'refs/heads/main') }}";
/// The condition of the verdicts: as that of the jobs of the pull requests,
/// but skipped only on a push to main.
const ON_VERDICTS: &str =
    "${{ !cancelled() && !(github.event_name == 'push' && github.ref == 'refs/heads/main') }}";
/// The step that the jobs of the pull requests run first.
const PULL_REQUEST_STEP: &str = "Check that the event is a pull request";
/// The step that the verdicts run first, and the one that judges the record.
const EVENT_STEP: &str = "Judge the event";
const RECORD_STEP: &str = "Judge the record";

#[test]
fn the_six_checks_of_the_gate_are_literal_jobs_of_formal_alone() {
    let names = GATE_CHECKS.map(|(_, name)| name);
    let mut found = Vec::new();
    for (path, document) in workflows() {
        for (key, job) in jobs(&document) {
            let name = job["name"].as_str().unwrap_or_default();
            if names.contains(&name) {
                found.push((path.clone(), key.to_string(), name.to_string()));
            }
            // A name of another job of the formal workflows does not start
            // as one of them, whatever its expressions give.
            if path.starts_with(".github/workflows/formal") && !names.contains(&name) {
                let literal = name.split("${{").next().unwrap_or_default();
                let clash = names.iter().any(|check| check.starts_with(literal));
                assert!(literal.is_empty() || !clash, "{path}: {key}: {name}");
            }
        }
    }
    let expected =
        GATE_CHECKS.map(|(key, name)| (FORMAL.to_string(), key.to_string(), name.to_string()));
    found.sort();
    let mut expected = Vec::from(expected);
    expected.sort();
    assert_eq!(found, expected);
    let formal = workflow(FORMAL);
    for (key, _) in GATE_CHECKS {
        let job = &formal["jobs"][key];
        assert!(job["strategy"].is_badvalue(), "{key} runs no matrix");
    }
}

#[test]
fn the_documentation_names_the_required_checks_of_main() {
    // The rules of main require the check of the pull request line, its
    // summary and the six checks of the gate, which "CI job" lists in one
    // sentence.
    let docs = include_str!("../../../docs/formal-verification.md");
    let (_, section) = docs.split_once("\n### CI job\n").expect("the section");
    let section = section.split("\n## ").next().expect("the section");
    let section = section.replace('\n', " ");
    let (_, sentence) = (section.split_once("The required checks are "))
        .expect("the sentence of the required checks");
    let (sentence, _) = sentence.split_once(". ").expect("its end");
    let names: Vec<&str> = sentence.split('`').skip(1).step_by(2).collect();
    let mut expected = vec![REQUIRED, SUMMARY];
    expected.extend(GATE_CHECKS.map(|(_, name)| name));
    assert_eq!(names, expected);
}

#[test]
fn the_six_checks_run_unless_cancelled_and_are_skipped_on_main_alone() {
    let formal = workflow(FORMAL);
    for (key, _) in GATE_CHECKS {
        let job = &formal["jobs"][key];
        let expected = if ["fast", "guard"].contains(&key) {
            (ON_PULL_REQUESTS, Vec::new())
        } else {
            (ON_VERDICTS, vec!["fast", "parts"])
        };
        assert_eq!(
            (job["if"].as_str(), needs(job)),
            (Some(expected.0), expected.1),
            "{key}"
        );
    }
}

/// Runs `script` with the shell of the steps, in the directory `scratch`,
/// with the variables `vars`. The files `output` and `summary` there take
/// what it writes for the runner.
fn run_step_in(scratch: &Scratch, script: &str, vars: &[(&str, &str)]) -> std::process::Output {
    scratch.write("step.sh", script);
    std::process::Command::new("bash")
        .args(["--noprofile", "--norc", "-eo", "pipefail", "step.sh"])
        .current_dir(&scratch.0)
        .env_clear()
        .env("PATH", std::env::var_os("PATH").unwrap_or_default())
        .env("GITHUB_OUTPUT", scratch.0.join("output"))
        .env("GITHUB_STEP_SUMMARY", scratch.0.join("summary"))
        .envs(vars.iter().copied())
        .output()
        .expect("run the script of the step")
}

/// Runs `script` as [`run_step_in`] does, in a new directory: its exit
/// status, its standard error and the outputs that it wrote.
fn run_step(script: &str, vars: &[(&str, &str)]) -> (Option<i32>, String, String) {
    let scratch = Scratch::temporary("step");
    let output = run_step_in(&scratch, script, vars);
    let outputs = std::fs::read_to_string(scratch.0.join("output")).unwrap_or_default();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    (output.status.code(), stderr, outputs)
}

/// Writes the shell script `text` as the program `file` of `scratch`, and
/// gives a path that finds the programs of its directory `bin` first.
fn stand_in(scratch: &Scratch, file: &str, text: &str) -> String {
    use std::os::unix::fs::PermissionsExt;
    scratch.write(file, &format!("#!/bin/sh\n{text}"));
    let executable = std::fs::Permissions::from_mode(0o755);
    std::fs::set_permissions(scratch.0.join(file), executable).expect("chmod");
    let path = std::env::var("PATH").unwrap_or_default();
    format!("{}:{path}", scratch.0.join("bin").display())
}

/// Whether jq is on the path, as on the runners.
fn has_jq() -> bool {
    let jq = std::process::Command::new("jq")
        .arg("--version")
        .stdout(std::process::Stdio::null())
        .status();
    jq.is_ok_and(|status| status.success())
}

#[test]
fn the_six_checks_fail_on_another_event_or_ref() {
    let formal = workflow(FORMAL);
    let jobs = &formal["jobs"];
    // The jobs of the pull requests fail on any other event.
    let first = |key: &str| jobs[key]["steps"][0].clone();
    assert_eq!(first("fast"), first("guard"));
    assert_eq!(first("fast")["name"].as_str(), Some(PULL_REQUEST_STEP));
    let script = first("fast")["run"].as_str().expect("a script").to_string();
    for (event, code) in [
        ("pull_request", 0),
        ("push", 1),
        ("workflow_dispatch", 1),
        ("schedule", 1),
    ] {
        let vars = [
            ("GITHUB_EVENT_NAME", event),
            ("GITHUB_REF", "refs/heads/topic"),
        ];
        assert_eq!(run_step(&script, &vars).0, Some(code), "{event}");
    }
    // The verdicts judge the event first, with the same step.
    let event = jobs["merge"]["steps"][0].clone();
    assert_eq!(event["name"].as_str(), Some(EVENT_STEP));
    assert_eq!(event["id"].as_str(), Some("event"));
    for (key, _) in VERDICTS {
        assert_eq!(jobs[key]["steps"][0], event, "{key}");
    }
    let inputs = [
        ("FAST", "${{ needs.fast.result }}"),
        ("DECISION", "${{ needs.fast.outputs.decision }}"),
        ("ACTION", "${{ github.event.action }}"),
        ("LABEL", "${{ github.event.label.name }}"),
        ("PARTS", "${{ needs.parts.result }}"),
        ("GH_TOKEN", "${{ github.token }}"),
    ];
    for (name, value) in inputs {
        assert_eq!(event["env"][name].as_str(), Some(value), "{name}");
    }
    assert_eq!(
        event["env"].as_hash().map(|env| env.len()),
        Some(inputs.len())
    );
    // A change that does not affect the gate passes on any event of its pull
    // request; one that affects it only on the event that ran the gate, and
    // only when the merge of the parts ran to its end. A manual or scheduled
    // run of main ran the gate; any other event or ref fails.
    let script = event["run"].as_str().expect("a script").to_string();
    let pull = |action: &str, label: &str, decision: &str, parts: &str| {
        let vars = [
            ("GITHUB_EVENT_NAME", "pull_request"),
            ("GITHUB_REF", "refs/pull/1/merge"),
            ("FAST", "success"),
            ("DECISION", decision),
            ("ACTION", action),
            ("LABEL", label),
            ("PARTS", parts),
        ];
        run_step(&script, &vars)
    };
    let passed = |gate: &str| (Some(0), String::new(), format!("gate={gate}\n"));
    let failed = |why: &str| (Some(1), format!("{why}\n"), String::new());
    assert_eq!(
        pull("synchronize", "", "unaffected", "skipped"),
        passed("unaffected")
    );
    assert_eq!(
        pull("labeled", "full-check", "affected", "success"),
        passed("ran")
    );
    assert_eq!(
        pull("labeled", "full-check", "affected", "failure"),
        passed("ran")
    );
    let not_run = "the change affects the gate, which did not run on this event";
    assert_eq!(
        pull("synchronize", "", "affected", "skipped"),
        failed(not_run)
    );
    assert_eq!(
        pull("unlabeled", "full-check", "affected", "skipped"),
        failed(not_run)
    );
    assert_eq!(
        pull("labeled", "spec", "affected", "skipped"),
        failed(not_run)
    );
    assert_eq!(
        pull("labeled", "full-check", "", "skipped"),
        failed("formal fast made no decision")
    );
    for parts in ["skipped", "cancelled", ""] {
        let unended = format!("formal parts did not run to its end: {parts}");
        assert_eq!(
            pull("labeled", "full-check", "affected", parts),
            failed(&unended)
        );
    }
    let fast_failed = [
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("FAST", "failure"),
        ("DECISION", "unaffected"),
    ];
    assert_eq!(
        run_step(&script, &fast_failed),
        failed("formal fast did not succeed: failure")
    );
    let on = |event: &str, reference: &str, parts: &str| {
        let vars = [
            ("GITHUB_EVENT_NAME", event),
            ("GITHUB_REF", reference),
            ("PARTS", parts),
        ];
        run_step(&script, &vars)
    };
    for event in ["schedule", "workflow_dispatch"] {
        assert_eq!(
            on(event, "refs/heads/main", "success"),
            passed("ran"),
            "{event}"
        );
        let main = format!("the gate runs on a run of {event} of main only");
        assert_eq!(
            on(event, "refs/heads/topic", "success"),
            failed(&main),
            "{event}"
        );
        let unended = "formal parts did not run to its end: skipped";
        assert_eq!(
            on(event, "refs/heads/main", "skipped"),
            failed(unended),
            "{event}"
        );
    }
    let push = on("push", "refs/heads/main", "skipped");
    assert_eq!(push, failed("no verdict of the gate on a run of push"));
    // Then each judges the record of this run, commit and trigger, of the
    // schema of the merge, by its own condition, which is all that differs.
    let judged = |key: &str| step_named(&jobs[key], RECORD_STEP)["run"].clone();
    let schema = crate::formal::receipt::MERGE_SCHEMA;
    let common = format!(
        "'.schema == {schema} and .run_id == $run and .commit == $sha and .trigger == $mode and "
    );
    let arguments = "jq -e --arg run \"$GITHUB_RUN_ID\" --arg sha \"$HEAD_SHA\" --arg mode \
                     \"$KREPI_FORMAL_TRIGGER\"";
    let merge = judged("merge").as_str().expect("a script").to_string();
    for (key, condition) in VERDICTS {
        let text = judged(key).as_str().expect("a script").to_string();
        let full = format!("{common}{condition}' \"$record\"");
        assert!(text.contains(&full), "{key}: {text}");
        assert!(text.contains(arguments), "{key}");
        assert_eq!(text.replace(condition, ".passes"), merge, "{key}");
        let step = step_named(&jobs[key], RECORD_STEP);
        assert_eq!(
            step["if"].as_str(),
            Some("steps.event.outputs.gate == 'ran'")
        );
        // The artifacts that they download are named by the outputs of the
        // jobs that they need, which are the names of the uploads of those
        // jobs, so that a verdict never downloads every artifact of the run.
        for download in steps_using(&jobs[key], "actions/download-artifact") {
            let name = download["with"]["name"].as_str().unwrap_or_default();
            let from = [
                ("${{ needs.parts.outputs.record }}", "parts", "record"),
                ("${{ needs.fast.outputs.impact }}", "fast", "impact"),
            ];
            let (_, job, output) = (from.iter())
                .find(|(written, _, _)| *written == name)
                .unwrap_or_else(|| panic!("{key} downloads {name}"));
            assert!(needs(&jobs[key]).contains(job), "{key}");
            assert_eq!(
                jobs[*job]["outputs"][*output].as_str(),
                Some(upload_name(&jobs[*job]))
            );
        }
    }
    assert!(
        merge.contains("echo \"record=$record\" >> \"$GITHUB_OUTPUT\""),
        "{merge}"
    );
}

/// The first line of the part of the first steps of the six checks that
/// refuses a re-run of an older run of a pull request.
const RE_RUN: &str = "# A re-run judges the event of its run again";

#[test]
fn a_re_run_of_an_older_run_of_a_pull_request_fails_the_six_checks() {
    let formal = workflow(FORMAL);
    let jobs = &formal["jobs"];
    let script = |key: &str| {
        jobs[key]["steps"][0]["run"]
            .as_str()
            .expect("a script")
            .to_string()
    };
    // The first step of each has the same part, with the token of the run,
    // which may read its workflow runs.
    let part = |key: &str| {
        let script = script(key);
        let start = script.find(RE_RUN).unwrap_or_else(|| panic!("{key}"));
        let end = script[start..].find("\nfi\n").expect("its end") + start;
        script[start..end + 4].to_string()
    };
    for (key, _) in GATE_CHECKS {
        assert_eq!(part(key), part("fast"), "{key}");
        let token = jobs[key]["steps"][0]["env"]["GH_TOKEN"].as_str();
        assert_eq!(token, Some("${{ github.token }}"), "{key}");
        let permissions = jobs[key]["permissions"].as_hash().expect("the permissions");
        let grants = Vec::from_iter(
            (permissions.iter()).map(|(scope, level)| (scope.as_str(), level.as_str())),
        );
        // The guard also reads the labels of the pull request.
        let mut scopes = vec!["actions", "contents"];
        if key == "guard" {
            scopes.push("pull-requests");
        }
        let expected = scopes.into_iter().map(|scope| (Some(scope), Some("read")));
        assert_eq!(grants, Vec::from_iter(expected), "{key}");
    }
    // With bash and a stand-in of gh that records its arguments and prints
    // the newest run of the head, or fails.
    let scratch = crate::common::scratch::Scratch::temporary("re-run");
    let gh =
        "printf '%s\\n' \"$*\" > \"$GH_ARGS\"\n[ -z \"$GH_FAIL\" ] || exit 1\necho \"$NEWEST\"\n";
    let path = stand_in(&scratch, "bin/gh", gh);
    let args = scratch.0.join("args");
    let args_text = args.to_str().expect("a UTF-8 path");
    for key in ["fast", "merge"] {
        let script = script(key);
        let run = |attempt: &str, newest: &str, fail: &str| {
            let _ = std::fs::remove_file(&args);
            let vars = [
                ("PATH", path.as_str()),
                ("GITHUB_EVENT_NAME", "pull_request"),
                ("GITHUB_REF", "refs/pull/1/merge"),
                ("GITHUB_REPOSITORY", "casxi-lab/krepi"),
                ("GITHUB_RUN_ID", "12"),
                ("GITHUB_RUN_ATTEMPT", attempt),
                ("HEAD_SHA", "abc"),
                ("FAST", "success"),
                ("DECISION", "unaffected"),
                ("NEWEST", newest),
                ("GH_FAIL", fail),
                ("GH_ARGS", args_text),
            ];
            let (code, stderr, _) = run_step(&script, &vars);
            (code, stderr, std::fs::read_to_string(&args).ok())
        };
        // A first attempt asks nothing; a re-run passes when its run is the
        // newest of the head, and fails when it is not or gh fails.
        assert_eq!(run("1", "13", ""), (Some(0), String::new(), None), "{key}");
        let asked = "api repos/casxi-lab/krepi/actions/workflows/formal.yml/runs\
                     ?event=pull_request&head_sha=abc&per_page=1 --jq .workflow_runs[0].id\n";
        let asked = Some(asked.to_string());
        assert_eq!(
            run("2", "12", ""),
            (Some(0), String::new(), asked.clone()),
            "{key}"
        );
        let older = "a re-run of run 12 judges an older event than run 13 of the head\n";
        assert_eq!(
            run("3", "13", ""),
            (Some(1), older.to_string(), asked.clone()),
            "{key}"
        );
        assert_eq!(run("2", "12", "1").0, Some(1), "{key}");
    }
}

#[test]
fn the_guard_reads_the_labels_of_the_pull_request_as_they_are() {
    let formal = workflow(FORMAL);
    let guard = &formal["jobs"]["guard"];
    let (read, check) = (
        "Read the labels of the pull request",
        "Check the pull request with formal guard",
    );
    let names = step_names(guard);
    let at = names.iter().position(|name| *name == read);
    assert_eq!(names[at.expect("the step") + 1], check);
    let judged = step_named(guard, check)["run"].as_str().expect("a script");
    assert!(judged.contains("formal guard --event artifacts/formal/event.json"));
    assert!(!judged.contains("GITHUB_EVENT_PATH"), "{judged}");
    let step = step_named(guard, read);
    let number = step["env"]["NUMBER"].as_str();
    assert_eq!(number, Some("${{ github.event.pull_request.number }}"));
    let script = step["run"].as_str().expect("a script");
    assert!(!script.contains("${{"), "{script}");
    if !has_jq() {
        eprintln!("skipped: jq is not on the path");
        return;
    }
    // On an event with the action `action` of the label `spec` and the
    // labels `labels`, while the API gives the pull request the head `head`
    // and the labels `now`: whether the step passes, and the event that it
    // writes. An empty head stands for a request that fails.
    let event = |action: &str, labels: &[&str]| {
        let labels = Vec::from_iter(labels.iter().map(|name| serde_json::json!({"name": name})));
        serde_json::json!({
            "action": action,
            "label": {"name": "spec"},
            "pull_request": {
                "body": "b",
                "base": {"sha": "0"},
                "head": {"sha": "abc"},
                "labels": labels,
            },
        })
    };
    let run = |action: &str, labels: &[&str], head: &str, now: &[&str]| {
        let scratch = Scratch::temporary("labels");
        let gh = "[ \"$*\" = \"api repos/casxi-lab/krepi/pulls/7\" ] && cat pull.json\n";
        let path = stand_in(&scratch, "bin/gh", gh);
        scratch.write("event.json", &event(action, labels).to_string());
        if !head.is_empty() {
            let mut pull = event("", now)["pull_request"].clone();
            pull["body"] = "other".into();
            pull["base"]["sha"] = "1".into();
            pull["head"]["sha"] = head.into();
            scratch.write("pull.json", &pull.to_string());
        }
        let vars = [
            ("PATH", path.as_str()),
            ("GITHUB_REPOSITORY", "casxi-lab/krepi"),
            ("GITHUB_EVENT_PATH", "event.json"),
            ("NUMBER", "7"),
        ];
        let passed = run_step_in(&scratch, script, &vars).status.success();
        let written = std::fs::read_to_string(scratch.0.join("artifacts/formal/event.json"));
        let written = serde_json::from_str::<serde_json::Value>(&written.unwrap_or_default());
        (passed, written.ok())
    };
    // The labels are those of the API, whether the event has fewer or more,
    // and everything else is that of the event.
    let hostile = "$(exit 1)`exit 1`'\"::error::x";
    let taken: [(&str, &[&str], &[&str]); 5] = [
        ("opened", &[], &["spec"]),
        ("opened", &["spec"], &[]),
        ("edited", &["spec"], &["proof", hostile]),
        ("labeled", &["spec"], &["proof", "spec"]),
        ("unlabeled", &["proof"], &["proof"]),
    ];
    for (action, labels, now) in taken {
        let expected = (true, Some(event(action, now)));
        assert_eq!(run(action, labels, "abc", now), expected, "{action}");
    }
    // Another head, a request that fails, and labels that lack the one that
    // the event added or hold the one that it removed fail the step, which
    // then leaves no event for the guard.
    let refused: [(&str, &str, &[&str]); 4] = [
        ("opened", "def", &["spec"]),
        ("opened", "", &[]),
        ("labeled", "abc", &["proof"]),
        ("unlabeled", "abc", &["proof", "spec"]),
    ];
    for (action, head, now) in refused {
        assert_eq!(run(action, &["spec"], head, now), (false, None), "{action}");
    }
}

#[test]
fn formal_runs_on_pull_requests_by_hand_and_weekly_in_one_group_for_each_pull_request() {
    let formal = workflow(FORMAL);
    assert_eq!(
        events(&formal),
        ["pull_request", "push", "workflow_dispatch", "schedule"]
    );
    let types = formal["on"]["pull_request"]["types"]
        .as_vec()
        .expect("the types");
    let types: Vec<&str> = types.iter().filter_map(Yaml::as_str).collect();
    let expected = [
        "opened",
        "synchronize",
        "reopened",
        "labeled",
        "unlabeled",
        "edited",
    ];
    assert_eq!(types, expected);
    let branches = |event: &str| {
        let branches = formal["on"][event]["branches"]
            .as_vec()
            .expect("the branches");
        branches.iter().filter_map(Yaml::as_str).collect::<Vec<_>>()
    };
    assert_eq!(
        (branches("pull_request"), branches("push")),
        (vec!["main"], vec!["main"])
    );
    // A manual run is `full` or `weekly`; the schedule runs on Tuesdays.
    let mode = &formal["on"]["workflow_dispatch"]["inputs"]["mode"];
    assert_eq!(mode["type"].as_str(), Some("choice"));
    assert_eq!(mode["required"].as_bool(), Some(true));
    let options = mode["options"].as_vec().expect("the options");
    let options: Vec<&str> = options.iter().filter_map(Yaml::as_str).collect();
    assert_eq!(options, ["full", "weekly"]);
    let schedules = formal["on"]["schedule"].as_vec().expect("the schedule");
    assert_eq!(schedules.len(), 1);
    assert_eq!(schedules[0]["cron"].as_str(), Some("37 12 * * 2"));
    // The runs of a pull request share a group in which a newer run cancels
    // the older; every other run has a group of its own, and no job has a
    // group.
    let concurrency = &formal["concurrency"];
    assert_eq!(
        concurrency["group"].as_str(),
        Some(
            "formal-${{ github.event_name == 'pull_request' && format('pr-{0}', \
             github.event.pull_request.number) || github.run_id }}"
        )
    );
    assert_eq!(
        concurrency["cancel-in-progress"].as_str(),
        Some("${{ github.event_name == 'pull_request' }}")
    );
    for (key, job) in jobs(&formal) {
        assert!(job["concurrency"].is_badvalue(), "{key}");
    }
}

#[test]
fn the_gate_runs_on_the_full_check_label_and_on_main_by_hand_or_weekly() {
    let formal = workflow(FORMAL);
    let jobs = &formal["jobs"];
    let limits = format!(
        "${{{{ !cancelled() && ((github.event_name == 'pull_request' && github.event.action == \
         'labeled' && github.event.label.name == '{FULL_LABEL}' && needs.fast.result == 'success' \
         && needs.fast.outputs.decision == 'affected') || (github.ref == 'refs/heads/main' && \
         (github.event_name == 'schedule' || github.event_name == 'workflow_dispatch'))) }}}}"
    );
    for (key, needed, condition) in [
        ("limits", vec!["fast"], limits.as_str()),
        (
            "gate",
            vec!["limits"],
            "${{ !cancelled() && needs.limits.result == 'success' }}",
        ),
        (
            "lane",
            vec!["limits"],
            "${{ !cancelled() && needs.limits.result == 'success' && needs.limits.outputs.lanes \
             != '[]' }}",
        ),
        (
            "shard",
            vec!["limits"],
            "${{ !cancelled() && needs.limits.result == 'success' && needs.limits.outputs.shards \
             != '[]' }}",
        ),
        (
            "scoped",
            vec!["limits"],
            "${{ !cancelled() && needs.limits.result == 'success' && needs.limits.outputs.scoped \
             != '[]' }}",
        ),
        (
            "parts",
            vec!["gate", "lane", "shard"],
            "${{ !cancelled() && needs.gate.result != 'skipped' }}",
        ),
    ] {
        let job = &jobs[key];
        assert_eq!(
            (needs(job), job["if"].as_str()),
            (needed, Some(condition)),
            "{key}"
        );
    }
}

/// The problems of the conditions of the jobs of `document`: a job that
/// needs another and does not start its condition with `${{ !cancelled()`,
/// so that it would be skipped whenever a job before it was skipped.
fn unless_cancelled_problems(document: &Yaml) -> Vec<String> {
    let mut problems = Vec::new();
    for (key, job) in jobs(document) {
        let condition = job["if"].as_str().unwrap_or_default();
        if !needs(job).is_empty() && !condition.starts_with("${{ !cancelled()") {
            problems.push(format!(
                "job {key} needs another and may be skipped with it"
            ));
        }
    }
    problems
}

#[test]
fn every_job_of_formal_that_needs_another_runs_unless_cancelled() {
    let formal = workflow(FORMAL);
    assert_eq!(unless_cancelled_problems(&formal), Vec::<String>::new());
    let needing = jobs(&formal)
        .into_iter()
        .filter(|(_, job)| !needs(job).is_empty());
    assert_eq!(needing.count(), 11);
    let good = "jobs:\n  a:\n    if: x\n  b:\n    needs: a\n    if: ${{ !cancelled() && y }}\n";
    assert_eq!(
        unless_cancelled_problems(&parse(good)),
        Vec::<String>::new()
    );
    let problem = ["job b needs another and may be skipped with it"];
    for text in [
        good.replace("    if: ${{ !cancelled() && y }}\n", ""),
        good.replace("${{ !cancelled() && y }}", "y && !cancelled()"),
        good.replace("${{ !cancelled() && y }}", "${{ always() }}"),
    ] {
        assert_eq!(unless_cancelled_problems(&parse(&text)), problem, "{text}");
    }
}

#[test]
fn the_trigger_of_a_run_follows_its_event() {
    use crate::formal::outcome::word;
    use crate::formal::receipt::{Mode, TRIGGER};
    let [required, forced, weekly] =
        [Mode::Required, Mode::ForcedFull, Mode::Weekly].map(|mode| word(&mode));
    let formal = workflow(FORMAL);
    let calibration = workflow(CALIBRATION);
    assert_eq!(
        formal["env"][TRIGGER].as_str().map(str::to_string),
        Some(format!(
            "${{{{ github.event_name == 'pull_request' && '{required}' || github.event_name == \
             'schedule' && '{weekly}' || github.event_name == 'workflow_dispatch' && inputs.mode \
             == 'full' && '{forced}' || github.event_name == 'workflow_dispatch' && inputs.mode == \
             'weekly' && '{weekly}' || '' }}}}"
        ))
    );
    assert_eq!(
        calibration["env"][TRIGGER].as_str().map(str::to_string),
        Some(format!(
            "${{{{ github.event_name == 'schedule' && '{weekly}' || '' }}}}"
        ))
    );
    // The containers of the parts of the gate get it, and the run of a
    // planned target alone, which is SCOPED, does not.
    let passed = format!("--env {TRIGGER}");
    let script = |document: &Yaml, key: &str, id: &str| {
        script_with_id(&document["jobs"][key], id).to_string()
    };
    for (document, key, id) in [
        (&formal, "gate", "gate"),
        (&formal, "lane", "lane"),
        (&formal, "lane", "comparator"),
        (&formal, "shard", "shard"),
        (&calibration, "calibration", "gate"),
        (&calibration, "lane", "lane"),
        (&calibration, "lane", "comparator"),
        (&calibration, "shard", "shard"),
    ] {
        let lines = logical_lines(&script(document, key, id));
        let run = lines
            .iter()
            .find(|line| line.contains("docker run --rm --name"));
        let words: Vec<&str> = run.expect("the container").split_whitespace().collect();
        let given = words.windows(2).any(|pair| pair == ["--env", TRIGGER]);
        assert!(given, "{key}: {id}");
    }
    assert!(!script(&formal, "scoped", "scoped").contains(&passed));
}

#[test]
fn the_scoped_jobs_run_the_affected_planned_targets_alone() {
    let formal = workflow(FORMAL);
    let jobs = &formal["jobs"];
    let scoped = &jobs["scoped"];
    assert_eq!(
        scoped["name"].as_str(),
        Some("formal scoped ${{ matrix.name }}")
    );
    assert_eq!(
        scoped["strategy"]["matrix"]["include"].as_str(),
        Some("${{ fromJSON(needs.limits.outputs.scoped) }}")
    );
    assert_eq!(scoped["strategy"]["fail-fast"].as_bool(), Some(false));
    assert_eq!(
        scoped["timeout-minutes"].as_str(),
        Some("${{ matrix.job }}")
    );
    // The limits come from the planned targets that `formal fast` lists.
    let limits = &jobs["limits"];
    assert_eq!(
        limits["outputs"]["scoped"].as_str(),
        Some("${{ steps.limits.outputs.scoped }}")
    );
    let computed = step_named(limits, "Compute the limits from the registered budgets");
    assert_eq!(
        computed["env"]["SCOPED"].as_str(),
        Some("${{ needs.fast.outputs.scoped || '[]' }}")
    );
    assert_eq!(
        jobs["fast"]["outputs"]["scoped"].as_str(),
        Some("${{ steps.decision.outputs.scoped }}")
    );
    // Each runs `formal run --target` with its name alone, under its deadline,
    // and its artifact is no part of the merge.
    let run = step_named(scoped, "Run the planned target in the image");
    assert_eq!(run["timeout-minutes"].as_str(), Some("${{ matrix.step }}"));
    let script = run["run"].as_str().expect("a script");
    assert!(script.contains("limit=$(( (STEP - 2) * 60 ))s"), "{script}");
    assert!(
        script.contains("deadline.sh --stop-commands \"$limit\" 1m"),
        "{script}"
    );
    assert!(
        script.ends_with("formal run --target \"$NAME\"\n"),
        "{script}"
    );
    let head = "${{ github.event.pull_request.head.sha || github.sha }}";
    let name = format!("formal-scoped-${{{{ matrix.name }}}}-{head}-${{{{ github.run_attempt }}}}");
    assert_eq!(upload_name(scoped), name);
    let parts = steps_using(&jobs["parts"], "actions/download-artifact");
    let pattern = parts[0]["with"]["pattern"].as_str().unwrap_or_default();
    assert!(!name.starts_with(pattern.split('*').next().unwrap_or(pattern)));
    assert!(!needs(&jobs["parts"]).contains(&"scoped"));
    // The decision of `formal fast`, and the planned targets that it lists by
    // names that the registry allows, as JSON; where jq is on the path, as
    // on the runners.
    let decision = script_with_id(&jobs["fast"], "decision");
    if !has_jq() {
        eprintln!("skipped: jq is not on the path");
        return;
    }
    let decide = |impact: Option<&str>| {
        let scratch = crate::common::scratch::Scratch::temporary("decision");
        if let Some(impact) = impact {
            scratch.write("artifacts/formal/impact.txt", impact);
        }
        scratch.write("step.sh", decision);
        let output = std::process::Command::new("bash")
            .args(["--noprofile", "--norc", "-eo", "pipefail", "step.sh"])
            .current_dir(&scratch.0)
            .env_clear()
            .env("PATH", std::env::var_os("PATH").unwrap_or_default())
            .env("GITHUB_OUTPUT", scratch.0.join("output"))
            .output()
            .expect("run the step");
        assert!(output.status.success(), "{output:?}");
        std::fs::read_to_string(scratch.0.join("output")).expect("the outputs")
    };
    let impact = "merge base 1\nchanged M a\ndecision affected\ntarget a formal\n\
                  target b planned\ntarget c-2 planned\ntarget d\\n planned\n";
    assert_eq!(
        decide(Some(impact)),
        "decision=affected\nscoped=[\"b\",\"c-2\"]\n"
    );
    let unaffected = "merge base 1\nchanged M decision affected\ndecision unaffected\n";
    assert_eq!(decide(Some(unaffected)), "decision=unaffected\nscoped=[]\n");
    assert_eq!(decide(None), "decision=\nscoped=[]\n");
}

#[test]
fn the_receipt_review_runs_on_pushes_to_main_with_read_access_to_actions() {
    let formal = workflow(FORMAL);
    let review = &formal["jobs"]["review"];
    assert_eq!(review["name"].as_str(), Some("formal receipt review"));
    assert_eq!(
        review["if"].as_str(),
        Some("github.event_name == 'push' && github.ref == 'refs/heads/main'")
    );
    assert!(needs(review).is_empty());
    let permissions = review["permissions"].as_hash().expect("the permissions");
    let grants: Vec<(&str, &str)> = (permissions.iter())
        .map(|(scope, level)| {
            (
                scope.as_str().unwrap_or_default(),
                level.as_str().unwrap_or_default(),
            )
        })
        .collect();
    assert_eq!(grants, [("actions", "read"), ("contents", "read")]);
    assert_eq!(
        review["env"]["GH_TOKEN"].as_str(),
        Some("${{ github.token }}")
    );
    let checkout = steps_using(review, "actions/checkout");
    assert_eq!(checkout[0]["with"]["fetch-depth"].as_i64(), Some(0));
    // The merged head is the second parent, whose tree the merge keeps; the
    // decision compares it with the first parent; the run is that of a pull
    // request of the head that ran the gate and passed its merge, and its
    // record the latest of the run, judged CURRENT or WAIVED.
    let script = scripts_of(review).join("\n");
    for text in [
        "head=$(git rev-parse --verify --quiet 'HEAD^2')",
        "if ! git diff --quiet \"$head\" HEAD; then",
        "formal impact --base HEAD^1",
        "unaffected: not evidence of CURRENT",
        "workflows/formal.yml/runs?event=pull_request&head_sha=$MERGED_HEAD",
        "jobs?filter=latest",
        "\"formal merge=success formal run=success\" | \"formal merge=success formal run=failure\")",
        "select(startswith(\\\"formal-merge-$MERGED_HEAD-\\\"))",
        "sort -t - -k 4,4 -n | tail -n 1",
        "gh run download -R \"$GITHUB_REPOSITORY\" \"$run\" -n \"$name\"",
        "formal receipt \"$1\"",
        "[ \"$s\" = 0 ] || [ \"$s\" = 3 ]",
    ] {
        assert!(script.contains(text), "{text}");
    }
}

#[test]
fn every_job_with_a_computed_limit_writes_it_in_a_notice() {
    let notice = format!(
        "echo \"::notice title={}::$LIMIT\"",
        crate::record::LIMIT_NOTICE
    );
    let mut computed = Vec::new();
    for (path, document) in workflows() {
        for (key, job) in jobs(&document) {
            let Some(limit) = job["timeout-minutes"].as_str() else {
                continue;
            };
            computed.push((path.clone(), key.to_string()));
            assert_eq!(job["env"]["LIMIT"].as_str(), Some(limit), "{path}: {key}");
            let first = scripts_of(job)
                .first()
                .and_then(|script| script.lines().next());
            assert_eq!(first, Some(notice.as_str()), "{path}: {key}");
        }
    }
    computed.sort();
    let expected = [
        (CALIBRATION, "calibration"),
        (CALIBRATION, "lane"),
        (CALIBRATION, "shard"),
        (CANARY, "canary"),
        (FORMAL, "lane"),
        (FORMAL, "scoped"),
        (FORMAL, "shard"),
    ];
    let expected: Vec<_> = (expected.iter())
        .map(|(path, key)| (path.to_string(), key.to_string()))
        .collect();
    assert_eq!(computed, expected);
}

/// The script that runs a main command of a step under its deadline.
const DEADLINE: &str = ".github/scripts/deadline.sh";
/// The main commands of the jobs of the lines, as `cargo xtask <command>`.
const MAIN_COMMANDS: [&str; 4] = ["check", "qemu-boot", "image", "suite"];

/// The lines of `script` that are not blank, each line that ends in `\`
/// joined to the next.
fn logical_lines(script: &str) -> Vec<String> {
    let mut lines = Vec::new();
    let mut current = String::new();
    for line in script.lines() {
        match line.trim_end().strip_suffix('\\') {
            Some(start) => current.push_str(start),
            None => {
                current.push_str(line);
                lines.push(std::mem::take(&mut current));
            }
        }
    }
    lines.push(current);
    lines.retain(|line| !line.trim().is_empty());
    lines
}

/// The main command that the line `line` runs, if it runs one.
fn main_command(line: &str) -> Option<&str> {
    let words: Vec<&str> = line.split_whitespace().collect();
    words.windows(3).find_map(|words| {
        let main = words[0] == "cargo" && words[1] == "xtask" && MAIN_COMMANDS.contains(&words[2]);
        main.then_some(words[2])
    })
}

/// How the line `line` runs its command under [`DEADLINE`]: whether it
/// turns workflow commands off, its deadline in minutes and its kill-after
/// in seconds; or why it does not run it so.
fn deadline_of(line: &str) -> Result<(bool, i64, i64), String> {
    let words: Vec<&str> = line.split_whitespace().collect();
    let rest = (words.strip_prefix(&["exec", "bash", DEADLINE][..]))
        .ok_or_else(|| format!("does not run as the last command `exec bash {DEADLINE}`"))?;
    let (stop, rest) = match rest.split_first() {
        Some((&"--stop-commands", rest)) => (true, rest),
        _ => (false, rest),
    };
    let wrong = || "does not have a deadline in minutes and a kill-after in seconds".to_string();
    let [deadline, kill, "cargo", "xtask", ..] = rest else {
        return Err(wrong());
    };
    let number = |text: &str, unit: char| text.strip_suffix(unit)?.parse::<i64>().ok();
    let minutes = number(deadline, 'm').ok_or_else(wrong)?;
    let seconds = number(kill, 's').ok_or_else(wrong)?;
    Ok((stop, minutes, seconds))
}

/// The problems of the main commands of the jobs of `document`, with their
/// number. Each runs as the last command of its step under [`DEADLINE`],
/// with `exec` so that the script receives the signals of the runner, with
/// `--stop-commands` for the suite alone, and at a deadline that with its
/// kill-after ends before the limit of its job and, when `tight`, that with
/// the limits of the steps before it that pull the image ([`PULL`]) ends one
/// or two minutes before that limit. No other command of a script calls
/// `timeout`.
fn deadline_problems(document: &Yaml, tight: bool) -> (usize, Vec<String>) {
    let mut problems = Vec::new();
    let mut count = 0;
    for (key, job) in jobs(document) {
        let limit = job["timeout-minutes"].as_i64();
        let mut pulls = 0;
        for step in job["steps"].as_vec().into_iter().flatten() {
            let Some(script) = step["run"].as_str() else {
                continue;
            };
            if script == PULL {
                pulls += step["timeout-minutes"].as_i64().unwrap_or_default();
            }
            let lines = logical_lines(script);
            let named: Vec<usize> = (0..lines.len())
                .filter(|at| main_command(&lines[*at]).is_some())
                .collect();
            let timeout = |line: &&String| line.split_whitespace().any(|word| word == "timeout");
            let other = lines.iter().filter(|line| main_command(line).is_none());
            if other.clone().any(|line| timeout(&line)) {
                problems.push(format!("job {key}: a script calls timeout itself"));
            }
            if named.is_empty() {
                continue;
            }
            count += named.len();
            if named != [lines.len() - 1] {
                problems.push(format!(
                    "job {key}: a main command is not the last command of its step"
                ));
                continue;
            }
            let line = &lines[lines.len() - 1];
            let main = main_command(line).expect("a main command");
            let (stop, minutes, seconds) = match deadline_of(line) {
                Ok(deadline) => deadline,
                Err(problem) => {
                    problems.push(format!("job {key}: cargo xtask {main} {problem}"));
                    continue;
                }
            };
            if stop != (main == "suite") {
                problems.push(format!(
                    "job {key}: cargo xtask {main} {} workflow commands off",
                    if stop { "turns" } else { "does not turn" }
                ));
            }
            match limit {
                None => problems.push(format!("job {key} has no timeout-minutes")),
                Some(limit) if (minutes + pulls) * 60 + seconds >= limit * 60 => problems.push(format!(
                    "job {key}: the deadline of cargo xtask {main} and its kill-after reach the \
                     limit of {limit} minutes"
                )),
                Some(limit) if tight && !(1..=2).contains(&(limit - minutes - pulls)) => {
                    let pulled = (pulls > 0).then(|| format!(", after {pulls} minutes of pulls,"));
                    let pulled = pulled.unwrap_or_default();
                    problems.push(format!(
                        "job {key}: the deadline of cargo xtask {main}{pulled} is not one or two \
                         minutes before the limit of {limit} minutes"
                    ));
                }
                Some(_) => {}
            }
        }
    }
    (count, problems)
}

#[test]
fn every_main_command_of_the_lines_runs_under_its_deadline() {
    let mut count = 0;
    for path in &LINES[..4] {
        let (main, problems) = deadline_problems(&workflow(path), true);
        assert_eq!(problems, Vec::<String>::new(), "{path}");
        count += main;
    }
    // The check, the images and the suite of the pull request, full and
    // nightly lines, the formal step and the QEMU boot suite of the pull
    // request line, and the images and the suite of the weekly line.
    assert_eq!(count, 13);
    // The script passes both stop signals on to `timeout`, which it starts
    // with SIGINT not ignored, and waits for the command.
    let tree = Tree::load(&crate::common::repo::root()).expect("the tracked files");
    let script = tree.text(DEADLINE).expect("the script is tracked");
    for text in [
        "trap 'forward INT' INT",
        "trap 'forward TERM' TERM",
        "env --default-signal=INT,QUIT timeout --signal=TERM",
        "wait \"$pid\"",
    ] {
        assert!(script.contains(text), "{text}");
    }
    let good = "jobs:\n  check:\n    timeout-minutes: 15\n    steps:\n      - run: |\n          \
                echo start\n          exec bash .github/scripts/deadline.sh 13m 90s \\\n            \
                cargo xtask check --receipt r.json\n  suite:\n    timeout-minutes: 10\n    \
                steps:\n      - run: exec bash .github/scripts/deadline.sh --stop-commands 8m 60s \
                cargo xtask suite\n";
    assert_eq!(deadline_problems(&parse(good), true), (2, Vec::new()));
    let cases = [
        (
            good.replace(
                "exec bash .github/scripts/deadline.sh 13m 90s",
                "timeout --kill-after=90s 13m",
            ),
            "job check: cargo xtask check does not run as the last command `exec bash \
             .github/scripts/deadline.sh`",
        ),
        (
            good.replace(
                "exec bash .github/scripts/deadline.sh 13m",
                "bash .github/scripts/deadline.sh 13m",
            ),
            "job check: cargo xtask check does not run as the last command `exec bash \
             .github/scripts/deadline.sh`",
        ),
        (
            good.replace(
                "--receipt r.json\n",
                "--receipt r.json\n          echo done\n",
            ),
            "job check: a main command is not the last command of its step",
        ),
        (
            good.replace("echo start", "timeout 5 sleep 1"),
            "job check: a script calls timeout itself",
        ),
        (
            good.replace("13m 90s", "15m 90s"),
            "job check: the deadline of cargo xtask check and its kill-after reach the limit of \
             15 minutes",
        ),
        (
            good.replace("13m 90s", "13m 120s"),
            "job check: the deadline of cargo xtask check and its kill-after reach the limit of \
             15 minutes",
        ),
        (
            good.replace("13m 90s", "10m 90s"),
            "job check: the deadline of cargo xtask check is not one or two minutes before the \
             limit of 15 minutes",
        ),
        (
            good.replace("13m 90s", "13 90s"),
            "job check: cargo xtask check does not have a deadline in minutes and a kill-after \
             in seconds",
        ),
        (
            good.replace("--stop-commands 8m", "8m"),
            "job suite: cargo xtask suite does not turn workflow commands off",
        ),
        (
            good.replace("deadline.sh 13m", "deadline.sh --stop-commands 13m"),
            "job check: cargo xtask check turns workflow commands off",
        ),
        (
            good.replace("    timeout-minutes: 15\n", ""),
            "job check has no timeout-minutes",
        ),
    ];
    for (text, problem) in cases {
        assert_eq!(
            deadline_problems(&parse(&text), true).1,
            [problem],
            "{text}"
        );
    }
    // The limit of a pull of the image before the check counts before its
    // deadline.
    let pulled = good.replace(
        "    steps:\n      - run: |\n          echo start",
        &format!(
            "    steps:\n      - timeout-minutes: 3\n        run: {PULL}\n      - run: |\n          \
             echo start"
        ),
    );
    let raised = pulled.replace("timeout-minutes: 15", "timeout-minutes: 17");
    for (text, limit) in [(&pulled, 15), (&raised, 17)] {
        assert_eq!(
            deadline_problems(&parse(text), true).1,
            [format!(
                "job check: the deadline of cargo xtask check and its kill-after reach the limit \
                 of {limit} minutes"
            )]
        );
    }
    assert_eq!(
        deadline_problems(&parse(&raised.replace("13m 90s", "10m 90s")), true).1,
        [
            "job check: the deadline of cargo xtask check, after 3 minutes of pulls, is not one \
             or two minutes before the limit of 17 minutes"
        ]
    );
    let earlier = raised.replace("13m 90s", "12m 90s");
    assert_eq!(deadline_problems(&parse(&earlier), true), (2, Vec::new()));
    // Away from the lines, the deadline may be earlier.
    let early = good.replace("13m 90s", "10m 90s");
    assert_eq!(deadline_problems(&parse(&early), false), (2, Vec::new()));
}

/// Whether GNU `env` and GNU `timeout`, which [`DEADLINE`] needs, are on
/// the path, as on the runners.
fn gnu_tools() -> bool {
    use std::process::{Command, Stdio};
    let output = |program: &str, args: &[&str]| {
        let output = Command::new(program)
            .args(args)
            .stdin(Stdio::null())
            .output();
        output.ok().filter(|output| output.status.success())
    };
    let gnu_env = output("env", &["--default-signal=INT", "true"]).is_some();
    let gnu_timeout = output("timeout", &["--version"])
        .is_some_and(|output| String::from_utf8_lossy(&output.stdout).contains("GNU coreutils"));
    gnu_env && gnu_timeout
}

#[test]
fn the_deadline_script_passes_on_a_stop_signal_and_waits_for_the_command() {
    use std::process::{Command, Stdio};
    use std::time::{Duration, Instant};
    // Elsewhere than on the runners the test has nothing to run.
    if !gnu_tools() {
        eprintln!("skipped: GNU env and GNU timeout are not on the path");
        return;
    }
    // A command that, on SIGINT, takes a second to write a file and then
    // exits with 3.
    let scratch = crate::common::scratch::Scratch::temporary("deadline");
    scratch.write(
        "command.sh",
        "trap 'sleep 1; echo stopped > \"$1\"; exit 3' INT\necho started > \"$2\"\n\
         while :; do sleep 0.1; done\n",
    );
    let path = |name: &str| scratch.0.join(name);
    let said = || std::fs::read_to_string(path("stderr")).unwrap_or_default();
    // The script starts with SIGINT not ignored, as the process of a step.
    let mut script = Command::new("env")
        .arg("--default-signal=INT")
        .arg("bash")
        .arg(crate::common::repo::root().join(DEADLINE))
        .args(["30s", "5s", "bash"])
        .args([path("command.sh"), path("stopped"), path("started")])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(std::fs::File::create(path("stderr")).expect("create the error file"))
        .spawn()
        .expect("start the script");
    let deadline = Instant::now() + Duration::from_secs(20);
    while !path("started").exists() {
        let ended = script.try_wait().expect("look at the script").is_some();
        assert!(!ended && Instant::now() < deadline, "{}", said());
        std::thread::sleep(Duration::from_millis(10));
    }
    // SAFETY: kill touches no memory of this process; the script is a child
    // of it that has not been collected.
    unsafe { libc::kill(script.id() as libc::pid_t, libc::SIGINT) };
    let status = script.wait().expect("collect the script");
    // The script ended after the command had written its file, with the
    // status of the command.
    assert!(path("stopped").exists(), "{}", said());
    assert_eq!(status.code(), Some(3), "{}", said());
}

#[test]
fn the_deadline_script_writes_the_status_of_the_command_when_asked() {
    use std::process::{Command, Stdio};
    if !gnu_tools() {
        eprintln!("skipped: GNU env and GNU timeout are not on the path");
        return;
    }
    let scratch = crate::common::scratch::Scratch::temporary("deadline-status");
    let run = |args: &[&str]| {
        let output = Command::new("bash")
            .arg(crate::common::repo::root().join(DEADLINE))
            .args(args)
            .current_dir(&scratch.0)
            .stdin(Stdio::null())
            .output()
            .expect("run the script");
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        (output.status.code(), stdout)
    };
    let written = |name: &str| std::fs::read_to_string(scratch.0.join(name)).ok();
    // The status of the command, with workflow commands off around it.
    let args = [
        "--stop-commands",
        "--status",
        "exit",
        "30s",
        "5s",
        "bash",
        "-c",
        "echo out; exit 3",
    ];
    let (code, stdout) = run(&args);
    assert_eq!(code, Some(3), "{stdout}");
    assert_eq!(written("exit").as_deref(), Some("3\n"));
    let lines: Vec<&str> = stdout.lines().collect();
    let token = lines[0]
        .strip_prefix("::stop-commands::")
        .expect("the token");
    let end = format!("::{token}::");
    assert_eq!(lines[1..], ["out", end.as_str()]);
    // 124 when the deadline stopped it.
    let (code, _) = run(&["--status", "deadline", "1s", "5s", "sleep", "30"]);
    assert_eq!(
        (code, written("deadline").as_deref()),
        (Some(124), Some("124\n"))
    );
    // Without the option no status is written, and the option needs a file.
    let (code, _) = run(&["30s", "5s", "true"]);
    assert_eq!(code, Some(0));
    let files = std::fs::read_dir(&scratch.0)
        .expect("the directory")
        .count();
    assert_eq!(files, 2);
    for args in [
        &["--status"][..],
        &["--stop-commands", "--status", "s", "1s"],
    ] {
        assert_eq!(run(args).0, Some(2), "{args:?}");
    }
}

/// The steps of the workflows of the gate, the calibration, the canary, the
/// measurements and the image that run the main command of a container of
/// the image, or build the image, under [`DEADLINE`]: the file, the job, the
/// step, and the minutes of its deadline, or `None` where the matrix of the
/// job gives them.
const CONTAINER_STEPS: [(&str, &str, &str, Option<i64>); 22] = [
    (FORMAL, "gate", "Run the gate in the image", Some(125)),
    (FORMAL, "lane", "Run the lane in the image", None),
    (FORMAL, "lane", COMPARATOR_STEP, Some(35)),
    (FORMAL, "shard", "Run the shard in the image", None),
    (
        FORMAL,
        "scoped",
        "Run the planned target in the image",
        None,
    ),
    (
        FORMAL,
        "mutants",
        "Run the source mutants in the image",
        Some(245),
    ),
    (
        CALIBRATION,
        "calibration",
        "Run the gate on the calibration in the image",
        None,
    ),
    (CALIBRATION, "lane", "Run the lane in the image", None),
    (CALIBRATION, "lane", COMPARATOR_STEP, Some(35)),
    (CALIBRATION, "shard", "Run the shard in the image", None),
    (
        CALIBRATION,
        "mutants",
        "Run the source mutants in the image",
        Some(245),
    ),
    (CANARY, "canary", "Build the image", Some(52)),
    (CANARY, "canary", "Run the gate in the image", Some(125)),
    (CANARY, "canary", "Run the lane in the image", None),
    (CANARY, "canary", COMPARATOR_STEP, Some(35)),
    (CANARY, "canary", "Run the shard in the image", None),
    (
        MEASURE,
        "leanchecker",
        "Run the gate in the image",
        Some(73),
    ),
    (
        MEASURE,
        "leanchecker",
        "Measure leanchecker on a cold page cache",
        Some(28),
    ),
    (
        MEASURE,
        "comparator",
        "Export the solution in the container of the gate",
        Some(3),
    ),
    (MEASURE, "comparator", MEASURED_COMPARATOR, Some(23)),
    (IMAGE_BUILD, "build", "Build the image", Some(52)),
    (IMAGE_PUBLISH, "publish", "Build the image", Some(52)),
];
/// The workflow of the toolchain canary.
const CANARY: &str = ".github/workflows/formal-canary.yml";
/// The workflows that build the image, on a pull request and from main.
const IMAGE_BUILD: &str = ".github/workflows/formal-image-build.yml";
const IMAGE_PUBLISH: &str = ".github/workflows/formal-image-publish.yml";
/// The step of the measurement of the comparator.
const MEASURED_COMPARATOR: &str = "Run lake comparator in each mode and container setting";
/// The other steps of those workflows that start a container of the image,
/// each briefly and within a limit of a few minutes: the probes, and these,
/// which pull the image, record it or check it.
const SHORT_CONTAINER_STEPS: [&str; 3] = [
    "Record the runner and pull the image",
    "Record the image",
    IMAGE_CHECK,
];
/// The step that checks a built image.
const IMAGE_CHECK: &str = "Check the image as a user other than root";

/// The options, the deadline and the kill-after with which the line `line`
/// runs its command under [`DEADLINE`], if it does: whether it turns
/// workflow commands off, the file of `--status` and the two durations.
fn deadline_options(line: &str) -> Option<(bool, Option<&str>, &str, &str)> {
    let words: Vec<&str> = line.split_whitespace().collect();
    let mut rest = words.strip_prefix(&["exec", "bash", DEADLINE][..])?;
    let stop = rest.first() == Some(&"--stop-commands");
    if stop {
        rest = &rest[1..];
    }
    let mut status = None;
    if let ["--status", file, after @ ..] = rest {
        (status, rest) = (Some(*file), after);
    }
    match rest {
        [deadline, kill, _, ..] => Some((stop, status, deadline, kill)),
        _ => None,
    }
}

/// The seconds of a duration of [`DEADLINE`], `<n>m` or `<n>s`, if it is
/// written so.
fn duration_seconds(text: &str) -> Option<i64> {
    let (number, unit) = text.split_at_checked(text.len().checked_sub(1)?)?;
    let scale = [("m", 60), ("s", 1)]
        .into_iter()
        .find(|(u, _)| *u == unit)?
        .1;
    Some(number.parse::<i64>().ok()? * scale)
}

#[test]
fn the_main_commands_of_the_formal_workflows_run_under_their_deadlines() {
    let mut checked = Vec::new();
    let (mut calls, mut written) = (0, 0);
    let files = [
        FORMAL,
        CALIBRATION,
        CANARY,
        MEASURE,
        IMAGE_BUILD,
        IMAGE_PUBLISH,
    ];
    for (path, document) in workflows() {
        if !files.contains(&path.as_str()) {
            continue;
        }
        for (key, job) in jobs(&document) {
            for step in job["steps"].as_vec().into_iter().flatten() {
                let script = step["run"].as_str().unwrap_or_default();
                // Every command under the script, in a container or not, ends
                // with its kill-after before the limit of its step, unless the
                // matrix gives both.
                let name = step["name"].as_str().unwrap_or_default();
                let limit = step["timeout-minutes"].as_i64();
                written += script.matches(&format!("exec bash {DEADLINE} ")).count();
                // A pipe under the script does not hide a failure before it:
                // the shell fails with it or reads its status.
                let under = script.split_once(&format!("exec bash {DEADLINE} "));
                let hides = |(_, command): (&str, &str)| {
                    let kept = [" bash -o pipefail -c ", "${PIPESTATUS[0]}"];
                    command.contains("| tee ") && !kept.iter().any(|it| command.contains(it))
                };
                assert!(!under.is_some_and(hides), "{path}: {key}: {name}");
                for line in logical_lines(script) {
                    let Some((_, _, deadline, kill)) = deadline_options(&line) else {
                        continue;
                    };
                    calls += 1;
                    let Some(deadline) = duration_seconds(deadline) else {
                        let matrix = step["timeout-minutes"].as_str();
                        assert_eq!(matrix, Some("${{ matrix.step }}"), "{path}: {key}: {name}");
                        continue;
                    };
                    let kill = duration_seconds(kill).expect("a kill-after");
                    let limit = limit.unwrap_or_else(|| panic!("{path}: {key}: {name}"));
                    assert!(deadline + kill < limit * 60, "{path}: {key}: {name}");
                }
                if !script.contains("docker run ") && !script.contains("docker build ") {
                    continue;
                }
                let listed = (CONTAINER_STEPS.iter())
                    .find(|(f, j, s, _)| (*f, *j, *s) == (path.as_str(), key, name));
                let Some((_, _, _, minutes)) = listed else {
                    // A probe or a short step.
                    let short =
                        script.contains("<<'PROBE'") || SHORT_CONTAINER_STEPS.contains(&name);
                    assert!(short, "{path}: {key}: {name}");
                    assert!(
                        limit.is_some_and(|limit| limit <= 8),
                        "{path}: {key}: {name}"
                    );
                    continue;
                };
                checked.push((path.clone(), key.to_string(), name.to_string()));
                // The step ends with its main command under the script, with
                // `exec`, and turns workflow commands off while it prints;
                // the deadline and the kill-after of a minute end before the
                // limit of the step.
                let lines = logical_lines(script);
                let at = lines
                    .iter()
                    .position(|line| line.trim_start().starts_with("exec bash"));
                let at = at.unwrap_or_else(|| panic!("{path}: {key}: {name}"));
                let quoted =
                    lines[at].trim_end().ends_with('\'') && script.trim_end().ends_with('\'');
                assert!(at == lines.len() - 1 || quoted, "{path}: {key}: {name}");
                let options = deadline_options(&lines[at]);
                let (stop, _, deadline, kill) = options.unwrap_or_else(|| panic!("{path}: {name}"));
                assert!(stop, "{path}: {key}: {name}");
                assert_eq!(kill, "1m", "{path}: {key}: {name}");
                match minutes {
                    Some(minutes) => {
                        assert_eq!(deadline, format!("{minutes}m"), "{path}: {key}: {name}");
                        let limit = limit.expect("a limit of the step");
                        assert!(minutes + 1 < limit, "{path}: {key}: {name}");
                    }
                    None => {
                        let given = ["\"$limit\"", "\"$DEADLINE\""].contains(&deadline);
                        assert!(given, "{path}: {key}: {name}");
                        assert_eq!(step["timeout-minutes"].as_str(), Some("${{ matrix.step }}"));
                    }
                }
            }
        }
    }
    assert_eq!(calls, written);
    checked.sort();
    let mut expected: Vec<_> = (CONTAINER_STEPS.iter())
        .map(|(path, key, name, _)| (path.to_string(), key.to_string(), name.to_string()))
        .collect();
    expected.sort();
    assert_eq!(checked, expected);
    // The canary keeps the status of the build and of each part for its
    // verdict.
    let canary = workflow(CANARY);
    for (name, file) in [
        ("Build the image", "artifacts/canary/build-status"),
        ("Run the gate in the image", "artifacts/canary/gate-status"),
        ("Run the lane in the image", "artifacts/canary/lane-status"),
        (COMPARATOR_STEP, "artifacts/canary/comparator-status"),
        (
            "Run the shard in the image",
            "artifacts/canary/shard-status",
        ),
    ] {
        let script = step_named(&canary["jobs"]["canary"], name)["run"]
            .as_str()
            .unwrap_or_default();
        let lines = logical_lines(script);
        let exec = lines
            .iter()
            .find(|line| line.trim_start().starts_with("exec bash"));
        let status = exec.and_then(|line| deadline_options(line)?.1);
        assert_eq!(status, Some(file), "{name}");
    }
}

/// The lines that turn workflow commands off at the start of a script, and
/// on again when it ends.
const STOP_COMMANDS: &str = "token=$(openssl rand -hex 16)\n\
                             echo \"::stop-commands::$token\"\n\
                             trap 'echo \"::$token::\"' EXIT\n";
const FETCH: &str = "Fetch the pinned Aeneas and Charon sources";
const SOURCES_CHECK: &str = "Check the sources and the patch against the manifest";
const PUBLISH: &str = "Publish the image and print its digest";
const CONCLUDE: &str = "Conclude the canary run";
/// The steps of the canary and of the image workflows that print text of
/// Aeneas, Charon, the image or the registry, by their file and job.
const UPSTREAM_STEPS: [(&str, &str, &[&str]); 5] = [
    (
        IMAGE_BUILD,
        "build",
        &[
            FETCH,
            SOURCES_CHECK,
            "Build the image",
            "Record the image",
            IMAGE_CHECK,
        ],
    ),
    (
        IMAGE_PUBLISH,
        "publish",
        &[
            FETCH,
            SOURCES_CHECK,
            "Build the image",
            "Record the image",
            IMAGE_CHECK,
            PUBLISH,
        ],
    ),
    (CANARY, "limits", &["Resolve the head of Aeneas main"]),
    (
        CANARY,
        "canary",
        &[
            "Resolve the tools of Aeneas main",
            "Derive the tool manifest",
            FETCH,
            SOURCES_CHECK,
            "Check that the patch applies",
            "Build the image",
            "Record the image",
            "Fill the build fact and commit the derived files",
            "Run the gate in the image",
            "Run the lane in the image",
            COMPARATOR_STEP,
            "Run the shard in the image",
        ],
    ),
    (CANARY, "verdict", &[CONCLUDE]),
];
/// The commands whose output may hold such text, and the steps that run one
/// of them and print none: the parts come from the registry of krepi, and
/// the probe prints its own words and what the kernel reports.
const UPSTREAM_COMMANDS: [&str; 7] = [
    "git ",
    "curl ",
    "docker run ",
    "docker build ",
    "docker push ",
    "formal toolchain-check",
    "xtask formal canary ",
];
const OWN_TEXT_STEPS: [&str; 2] = [
    "Compute the parts and their limits from the registry",
    "Probe the container of the gate",
];

#[test]
fn the_steps_that_print_upstream_text_turn_workflow_commands_off() {
    for path in [IMAGE_BUILD, IMAGE_PUBLISH, CANARY] {
        let document = workflow(path);
        for (key, job) in jobs(&document) {
            let mut found = Vec::new();
            for step in job["steps"].as_vec().into_iter().flatten() {
                let name = step["name"].as_str().unwrap_or_default();
                let script = step["run"].as_str().unwrap_or_default();
                let prints = UPSTREAM_COMMANDS.iter().any(|text| script.contains(text));
                if !prints || OWN_TEXT_STEPS.contains(&name) {
                    continue;
                }
                found.push(name);
                // The comparator step of the canary first runs a probe, as
                // the step that probes the gate, whose text is its own. The
                // verdict ends with an annotation of its own; another test
                // runs it.
                let off = script.starts_with(STOP_COMMANDS)
                    || (logical_lines(script).iter())
                        .any(|line| deadline_options(line).is_some_and(|options| options.0))
                    || name == CONCLUDE;
                assert!(off, "{path}: {key}: {name}");
            }
            let listed = (UPSTREAM_STEPS.iter()).find(|(f, j, _)| (*f, *j) == (path, key));
            assert_eq!(found, listed.expect("the job").2, "{path}: {key}");
        }
    }
}

#[test]
fn a_workflow_command_that_git_prints_is_printed_with_the_commands_off() {
    // The fetch of the sources with stand-ins of jq and of a git that prints
    // a workflow command: the commands are on again at the end, also when
    // git fails.
    let build = workflow(IMAGE_BUILD);
    let script = step_named(&build["jobs"]["build"], FETCH)["run"].as_str();
    for (status, code) in [("0", 0), ("3", 3)] {
        let scratch = Scratch::temporary("fetch");
        stand_in(&scratch, "bin/jq", "echo value\n");
        let git = "echo ::warning::forged\nexit \"$STATUS\"\n";
        let path = stand_in(&scratch, "bin/git", git);
        let vars = [("PATH", path.as_str()), ("STATUS", status)];
        let output = run_step_in(&scratch, script.expect("a script"), &vars);
        assert_eq!(output.status.code(), Some(code));
        let text = String::from_utf8_lossy(&output.stdout);
        let forged = printed_with_commands_off(&text);
        assert!(!forged.is_empty(), "git ran");
        assert!(forged.iter().all(|line| *line == "::warning::forged"));
    }
}

/// The lines of the output `text` of a step between the one that turns
/// workflow commands off, its first, and the one that turns them on, its
/// last.
fn printed_with_commands_off(text: &str) -> Vec<&str> {
    let mut lines = text.lines();
    let first = lines.next().unwrap_or_default();
    let token = first.strip_prefix("::stop-commands::");
    let token = token.unwrap_or_else(|| panic!("commands are on: {text}"));
    assert_eq!(token.len(), 32, "{text}");
    let end = format!("::{token}::");
    assert_eq!(lines.next_back(), Some(end.as_str()), "{text}");
    lines.collect()
}

#[test]
fn the_canary_verdict_writes_one_annotation_whatever_its_detail() {
    if !has_jq() {
        eprintln!("skipped: jq is not on the path");
        return;
    }
    let canary = workflow(CANARY);
    let script = step_named(&canary["jobs"]["verdict"], CONCLUDE)["run"].as_str();
    let scratch = Scratch::temporary("verdict");
    let record = serde_json::json!({
        "verdict": "BROKEN",
        "detail": "a 5%\r::error::x\n::error::y",
        "data": null,
    });
    scratch.write("artifacts/canary/verdict.json", &record.to_string());
    // The program prints the detail, as the command does, and fails.
    let xtask = "jq -r .detail artifacts/canary/verdict.json\nexit 1\n";
    stand_in(&scratch, "xtask/target/debug/xtask", xtask);
    let vars = [("OUTCOMES", "limits=success")];
    let output = run_step_in(&scratch, script.expect("a script"), &vars);
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8_lossy(&output.stdout);
    let annotation = "::warning title=formal canary BROKEN::a 5%25%0D::error::x\n";
    let before = text.strip_suffix(annotation);
    let printed = printed_with_commands_off(before.unwrap_or_else(|| panic!("{text}")));
    assert_eq!(printed, ["a 5%\r::error::x", "::error::y"]);
}

#[test]
fn the_publish_workflow_tries_a_failed_push_again() {
    let publish = workflow(IMAGE_PUBLISH);
    let step = step_named(&publish["jobs"]["publish"], PUBLISH);
    // Four pushes of up to seven minutes and the waits.
    assert_eq!(step["timeout-minutes"].as_i64(), Some(40));
    let script = step["run"].as_str().expect("a script");
    // Stand-ins that record their arguments: a docker whose first `fails`
    // pushes fail, and a sleep that does not wait.
    let docker = r#"echo "docker $*" >> calls
case "$1 $2" in
  "login ghcr.io") cat > password ;;
  "push "*) [ "$(grep -c "^docker push" calls)" -gt "$FAILS" ] || { echo "unknown blob"; exit 1; } ;;
  "image inspect") echo "$IMAGE@sha256:abc" ;;
esac
"#;
    let run = |fails: &str| {
        let scratch = Scratch::temporary("push");
        scratch.write("artifacts/image/build.log", "");
        stand_in(&scratch, "bin/sleep", "echo \"sleep $*\" >> calls\n");
        let path = stand_in(&scratch, "bin/docker", docker);
        let vars = [
            ("PATH", path.as_str()),
            ("IMAGE", "registry/image"),
            ("IMAGE_REF", "registry/image:tag"),
            ("ACTOR", "actor"),
            ("TOKEN", "secret"),
            ("FAILS", fails),
        ];
        let status = run_step_in(&scratch, script, &vars).status;
        let read = |name: &str| std::fs::read_to_string(scratch.0.join(name)).unwrap_or_default();
        assert_eq!(read("password"), "secret");
        (status.code(), read("calls"), read("summary"))
    };
    // It logs in once, with the token on the standard input alone, and
    // pushes until a push succeeds, four times at most.
    let login = "docker login ghcr.io --username actor --password-stdin\n";
    let push = "docker push registry/image:tag\n";
    let after = "docker image inspect --format {{index .RepoDigests 0}} registry/image:tag\n\
                 docker buildx imagetools inspect --raw registry/image@sha256:abc\n\
                 docker logout ghcr.io\n";
    let published = "published registry/image:tag as registry/image@sha256:abc\n";
    let waits = ["sleep 10\n", "sleep 20\n", "sleep 40\n"];
    for (fails, retries) in [("0", 0), ("1", 1), ("3", 3)] {
        let tried = String::from_iter(waits[..retries].iter().map(|wait| format!("{push}{wait}")));
        let calls = format!("{login}{tried}{push}{after}");
        assert_eq!(run(fails), (Some(0), calls, published.to_string()));
    }
    // A fourth push that fails ends the step, which reads no digest and
    // writes no summary.
    let tried = String::from_iter(waits.map(|wait| format!("{push}{wait}")));
    let calls = format!("{login}{tried}{push}");
    assert_eq!(run("4"), (Some(1), calls, String::new()));
}

#[test]
fn the_measure_scripts_run_with_the_flags_of_the_runner() {
    use std::process::{Command, Stdio};
    // Each step of the measurement that runs under the script writes its
    // body into a script of its own, which runs with `-e` and `pipefail`
    // as the shell of a step does, behind the `tee` of its log.
    let measure = workflow(MEASURE);
    let wrapper = "'bash -eo pipefail \"$1\" 2>&1 | tee \"$2\"'";
    let mut written = Vec::new();
    for (key, job) in jobs(&measure) {
        for step in job["steps"].as_vec().into_iter().flatten() {
            let script = step["run"].as_str().unwrap_or_default();
            let Some(start) = script
                .lines()
                .position(|line| line.ends_with("<<'MEASURE'"))
            else {
                continue;
            };
            let lines: Vec<&str> = script.lines().collect();
            let file = lines[start]
                .strip_prefix("cat > \"")
                .and_then(|rest| rest.split_once('"'));
            let (file, _) = file.unwrap_or_else(|| panic!("{key}: {}", lines[start]));
            let last = logical_lines(script).pop().expect("a line");
            let words: Vec<&str> = last.split_whitespace().collect();
            let tail = words
                .iter()
                .position(|word| *word == "-c")
                .map(|at| words[at + 1..].join(" "));
            let ran = format!("{wrapper} measure \"{file}\"");
            assert!(
                tail.is_some_and(|tail| tail.starts_with(&ran)),
                "{key}: {last}"
            );
            written.push(file.to_string());
        }
    }
    assert_eq!(
        written,
        [
            "$RUNNER_TEMP/leanchecker.sh",
            "$RUNNER_TEMP/export.sh",
            "$RUNNER_TEMP/comparator.sh"
        ]
    );
    // The wrapper fails with the status of the first command of the body
    // that fails, behind the `tee` of its log, and keeps what came before.
    let scratch = crate::common::scratch::Scratch::temporary("measure");
    let wrapped = wrapper.trim_matches('\'');
    for (body, code, log) in [
        ("echo a\nfalse\necho b\n", Some(1), "a\n"),
        ("echo a\nfalse | cat\necho b\n", Some(1), "a\n"),
        ("echo a\nexit 3\n", Some(3), "a\n"),
        ("echo a >&2\n", Some(0), "a\n"),
    ] {
        scratch.write("body.sh", body);
        let status = Command::new("bash")
            .args(["-o", "pipefail", "-c", wrapped, "measure", "body.sh", "log"])
            .current_dir(&scratch.0)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .status()
            .expect("run the wrapper");
        assert_eq!(status.code(), code, "{body}");
        let text = std::fs::read_to_string(scratch.0.join("log")).expect("the log");
        assert_eq!(text, log, "{body}");
    }
}

/// The option of `cargo xtask check` that records the formal step as not
/// run, which CI does not accept.
const SKIP_FORMAL: &str = "--skip-formal";

/// The problems of `files`, each a path and its text: a line that names
/// [`SKIP_FORMAL`], in any letter case and comments included.
pub(super) fn skip_formal_problems(files: &[(&str, &str)]) -> Vec<String> {
    let mut problems = Vec::new();
    for (path, text) in files {
        for (at, line) in text.lines().enumerate() {
            if line.to_ascii_lowercase().contains(SKIP_FORMAL) {
                let line = at + 1;
                problems.push(format!(
                    "{path}:{line}: names {SKIP_FORMAL}, which CI does not accept"
                ));
            }
        }
    }
    problems
}

/// The tracked files below `.github/` with their texts.
pub(super) fn github(tree: &Tree) -> Vec<(&str, &str)> {
    (tree.texts())
        .filter(|(path, _)| crate::common::repo::is_within(path, ".github"))
        .collect()
}

#[test]
fn no_workflow_passes_skip_formal() {
    let tree = Tree::load(&crate::common::repo::root()).expect("the tracked files");
    let files = github(&tree);
    assert!(files.iter().any(|(path, _)| *path == LINES[0]), "{files:?}");
    assert!(files.iter().any(|(path, _)| *path == DEADLINE), "{files:?}");
    assert_eq!(skip_formal_problems(&files), Vec::<String>::new());
    let path = ".github/workflows/a.yml";
    let problem = |line| format!("{path}:{line}: names --skip-formal, which CI does not accept");
    for (text, problems) in [
        ("run: cargo xtask check --skip-formal\n", vec![problem(1)]),
        (
            "on: push\n# cargo xtask check --SKIP-FORMAL\n",
            vec![problem(2)],
        ),
        ("env:\n  FLAGS: --Skip-Formal --slow\n", vec![problem(2)]),
        ("run: cargo xtask check --slow\n", vec![]),
    ] {
        assert_eq!(skip_formal_problems(&[(path, text)]), problems, "{text}");
    }
}

/// The script of the step before the check in each job that runs the formal
/// step, the job [`FORMAL_JOB`] of the pull request line, the check jobs of
/// the full and nightly lines and the job of the workflow that saves the
/// caches: it pulls the image that `verification/image-pin.json` pins.
const PULL: &str =
    r#"docker pull "$(jq -er '"\(.repository)@\(.digest)"' verification/image-pin.json)""#;
/// The script of the step after the check: the receipt of the check holds one
/// formal step, and that step passed.
const REQUIRE: &str = r#"jq -e '[.steps[] | select(.name == "formal")] | length == 1 and .[0].status == "passed"' artifacts/check-receipt.json"#;
/// The receipt that the check writes and the step after it reads.
const CHECK_RECEIPT: &str = "--receipt artifacts/check-receipt.json";

/// The problems of the steps around the check in `job`: the step before it
/// pulls the pinned image within 3 minutes, the step after it requires the
/// formal step of the receipt to have passed, and both run when the check
/// runs.
fn formal_step_problems(job: &Yaml) -> Vec<String> {
    let steps = job["steps"].as_vec().map_or(&[][..], Vec::as_slice);
    let check = |step: &Yaml| {
        let script = step["run"].as_str().unwrap_or_default();
        logical_lines(script)
            .iter()
            .any(|line| main_command(line) == Some("check"))
    };
    let Some(at) = steps.iter().position(check) else {
        return vec!["no step runs cargo xtask check".to_string()];
    };
    let mut problems = Vec::new();
    if !steps[at]["run"]
        .as_str()
        .unwrap_or_default()
        .contains(CHECK_RECEIPT)
    {
        problems.push(format!(
            "the check does not write its receipt with {CHECK_RECEIPT}"
        ));
    }
    let around = [
        (
            at.checked_sub(1),
            "Pull the pinned proof-tool image",
            PULL,
            Some(3),
        ),
        (
            Some(at + 1),
            "Require the formal step to have passed",
            REQUIRE,
            None,
        ),
    ];
    for (place, name, script, minutes) in around {
        let step = place.and_then(|place| steps.get(place));
        let found = step.is_some_and(|step| {
            step["name"].as_str() == Some(name)
                && step["run"].as_str() == Some(script)
                && step["timeout-minutes"].as_i64() == minutes
                && step["if"] == steps[at]["if"]
        });
        if !found {
            problems.push(format!(
                "the check is not next to the step `{name}` as it should be"
            ));
        }
    }
    problems
}

#[test]
fn the_lines_pull_the_pinned_image_and_require_the_formal_step() {
    for (path, key) in [
        (LINES[0], "formal"),
        (LINES[1], "check"),
        (LINES[2], "check"),
        (CACHE, "build"),
    ] {
        let job = &workflow(path)["jobs"][key];
        assert_eq!(formal_step_problems(job), Vec::<String>::new(), "{path}");
        // The checks of the other lines and of the cache run every lane.
        if path != LINES[0] {
            let every = Lane::ALL.map(|lane| lane.name().to_string());
            assert_eq!(check_lanes(job), every, "{path}");
        }
    }
    // The workflow that saves the caches pulls and requires only when its
    // check runs.
    let build = &workflow(CACHE)["jobs"]["build"];
    let pull = (build["steps"].as_vec().into_iter().flatten())
        .find(|step| step["run"].as_str() == Some(PULL))
        .expect("the pull");
    assert_eq!(
        pull["if"].as_str(),
        Some("steps.cargo.outputs.cache-hit != 'true'")
    );
    // The pull names the fields of the pin.
    let tree = Tree::load(&crate::common::repo::root()).expect("the tracked files");
    let pin = tree.text(crate::formal::Layout::PRODUCTION.image_pin);
    let pinned = crate::formal::toolchain::image_pin(pin.expect("the pin"));
    assert!(pinned.is_some());
    assert!(PULL.contains(crate::formal::Layout::PRODUCTION.image_pin));
    // A job whose check is not after the pull.
    let check = format!("exec bash {DEADLINE} 13m 90s cargo xtask check {CHECK_RECEIPT}");
    let job = parse(&format!(
        "steps:\n  - name: Run the check\n    run: {check}\n  - name: Require the formal step \
         to have passed\n    run: {REQUIRE}\n  - name: Pull the pinned proof-tool image\n    \
         timeout-minutes: 3\n    run: {PULL}\n"
    ));
    assert_eq!(
        formal_step_problems(&job),
        ["the check is not next to the step `Pull the pinned proof-tool image` as it should be"]
    );
}

/// The step of the differential random tests and its command; the corpus
/// that the job [`FORMAL_JOB`] replays; the nightly job that runs it from a
/// seed of its run number, the rest of its command and the step after it.
const DRT: (&str, &str) = (
    "Run the differential random tests",
    "cargo xtask formal drt --image",
);
const CORPUS: &str = "verification/drt/objects/corpus.txt";
const NIGHTLY_DRT: (&str, &str, &str) = (
    "drt",
    r#"--seed "$((RUN << 20))" --sequences 10500 --receipt artifacts/drt-receipt.json"#,
    "jq -e '.random >= 10000 and .most_steps <= 64' artifacts/drt-receipt.json",
);

/// The problems of the step [`DRT`] in the lines `documents`, the pull
/// request line first: only the jobs [`FORMAL_JOB`] and [`NIGHTLY_DRT`] run
/// it, alone under [`DEADLINE`] and within the limit of the step or the job.
/// The first replays [`CORPUS`] unconditionally, last, after the formal step
/// and steps that always run; the second takes `RUN` from the run number
/// after the pull, before the requirement and an upload of its receipt.
fn drt_step_problems(documents: &[Yaml]) -> Vec<String> {
    let (name, command) = DRT;
    let mut problems = Vec::new();
    for (at, document) in documents.iter().enumerate() {
        for (key, job) in jobs(document) {
            let runs = scripts_of(job)
                .iter()
                .any(|script| script.contains(command));
            if runs && ![(0, FORMAL_JOB.0), (2, NIGHTLY_DRT.0)].contains(&(at, key)) {
                problems.push(format!("job {key} runs {command}"));
            }
        }
    }
    let around = |at: usize, key: &str, rest: &str, pulls: i64, limit: i64| {
        let job = &documents[at]["jobs"][key];
        let steps = job["steps"].as_vec().map_or(&[][..], Vec::as_slice);
        let named = |s: &Yaml| s["name"].as_str() == Some(name);
        let at = steps.iter().position(named)?;
        let script = steps[at]["run"].as_str().unwrap_or_default();
        let limited = [&steps[at], job][usize::from(pulls > 0)]["timeout-minutes"].as_i64();
        let (stop, m, s) = deadline_of(script).ok()?;
        let alone = script == format!("exec bash {DEADLINE} {m}m {s}s {command} {rest}");
        let tight = (1..=2).contains(&(limit - m - pulls)) && (m + pulls) * 60 + s < limit * 60;
        let alone = alone && limited == Some(limit) && steps[at]["if"].is_badvalue();
        let timed = !stop && alone && tight;
        timed.then_some((&steps[..at], &steps[at], &steps[at + 1..]))
    };
    let always = |step: &Yaml| step["if"].as_str() == Some("always()");
    let run = |step: &Yaml, script: &str| step["run"].as_str() == Some(script);
    let replay = around(0, FORMAL_JOB.0, &format!("--replay {CORPUS}"), 0, 2);
    let replay = replay.filter(|(before, _, after)| {
        let require = before.iter().rposition(|step| run(step, REQUIRE));
        let between = require.is_some_and(|at| before[at + 1..].iter().all(always));
        between && after.is_empty()
    });
    let nightly = around(2, NIGHTLY_DRT.0, NIGHTLY_DRT.1, 3, 43).filter(|(before, step, after)| {
        let [.., pull] = before else { return false };
        let pull = run(pull, PULL) && pull["timeout-minutes"].as_i64() == Some(3);
        let path = |s: &Yaml| s["with"]["path"].as_str() == Some("artifacts/drt-receipt.json");
        let receipt = |s: &Yaml| always(s) && path(s) && uses(s, "actions/upload-artifact");
        let receipt = after.iter().any(receipt);
        let required =
            (after.first()).is_some_and(|s| run(s, NIGHTLY_DRT.2) && s["if"].is_badvalue());
        let seed = step["env"]["RUN"].as_str() == Some("${{ github.run_number }}");
        pull && seed && required && receipt
    });
    let (formal, drt) = (FORMAL_JOB.0, NIGHTLY_DRT.0);
    if replay.is_none() {
        problems.push(format!("the job {formal} does not replay {CORPUS}"));
    }
    if nightly.is_none() {
        problems.push(format!("the nightly job {drt} does not run the tests"));
    }
    problems
}

#[test]
fn the_differential_random_tests_replay_the_corpus_and_run_each_night() {
    let lines = LINES.map(workflow);
    assert_eq!(drt_step_problems(&lines), Vec::<String>::new());
    let tree = Tree::load(&crate::common::repo::root()).expect("the tracked files");
    let texts = [0, 1, 2].map(|at| tree.text(LINES[at]).expect("tracked"));
    let run = format!("exec bash {DEADLINE} 1m 30s {} --replay {CORPUS}", DRT.1);
    let step = format!(
        "      - name: {}\n        timeout-minutes: 2\n        run: {run}\n",
        DRT.0
    );
    let ledger = "      - name: Write the known-failures ledger\n";
    let case = |at, from: &str, to: &str| (at, from.to_string(), to.to_string());
    for (at, from, to) in [
        case(0, &step, ""),
        case(0, ledger, &format!("{step}\n{ledger}")),
        case(0, &step, &step.replace(": 2", ": 1")),
        case(0, &step, &step.replace(" --replay", " --seed 1 --replay")),
        case(0, &step, &step.replace(": 2", ": 2\n        if: x")),
        case(2, "        timeout-minutes: 3\n", ""),
        case(2, "RUN: ${{ github.run_number }}", "RUN: 1"),
        case(2, "run: jq -e '.random", "run: jq -e '.fill"),
        case(2, "drt-receipt.json\n", "receipt.json\n"),
        case(2, "timeout-minutes: 43\n", "timeout-minutes: 44\n"),
        case(2, "run: jq", "if: x\n        run: jq"),
    ] {
        let (head, tail) = texts[at].rsplit_once(&from).expect("the text to change");
        let mut documents = lines.clone();
        documents[at] = parse(&format!("{head}{to}{tail}"));
        let problem = drt_step_problems(&documents);
        assert_eq!(problem.len(), 1, "{from}");
        assert!(problem[0].starts_with(["the job formal", "", "the nightly job"][at]));
    }
    let mut documents = lines.clone();
    documents[1] = parse(&format!(
        "jobs:\n  other:\n    steps:\n      - run: {run}\n"
    ));
    assert_eq!(
        drt_step_problems(&documents),
        [format!("job other runs {}", DRT.1)]
    );
}

#[test]
fn the_gate_flags_of_the_formal_step_are_those_of_the_workflows() {
    let tree = Tree::load(&crate::common::repo::root()).expect("the tracked files");
    let expected = format!("GATE_FLAGS: \"{}\"", crate::common::command::GATE_FLAGS);
    let mut files = Vec::new();
    for (path, text) in (tree.texts()).filter(|(path, _)| crate::workflows::is_workflow(path)) {
        for line in text
            .lines()
            .map(str::trim)
            .filter(|line| line.starts_with("GATE_FLAGS"))
        {
            assert_eq!(line, expected, "{path}");
            files.push(path);
        }
    }
    for path in [
        FORMAL,
        MEASURE,
        CALIBRATION,
        ".github/workflows/formal-canary.yml",
    ] {
        assert!(files.contains(&path), "{path}: {files:?}");
    }
}

/// The workflow that saves the caches.
const CACHE: &str = ".github/workflows/cache.yml";
/// The key of the cargo cache.
const CARGO_KEY: &str = "cargo-${{ runner.os }}-${{ runner.arch }}-${{ hashFiles('rust-toolchain.toml', \
                         'kernel/Cargo.lock', 'user/Cargo.lock', 'xtask/Cargo.lock', 'tools/Cargo.lock') }}";
/// The paths of the cargo cache, as the steps write them.
const CARGO_PATHS: &str =
    "~/.cargo/registry/index/\n~/.cargo/registry/cache/\nxtask/target/\ntools/target/\n";
/// The key of the tools cache.
const TOOLS_KEY: &str = "tools-${{ runner.os }}-${{ runner.arch }}-${{ hashFiles('rust-toolchain.toml', 'toolchains.toml') }}";
/// The paths of the tools cache, as the steps write them, for the Rust
/// toolchain of the arm64 Linux runners.
const TOOLS_PATHS: &str = "~/.cache/krepi-ci/apt/\n~/.rustup/toolchains/1.99.0-aarch64-unknown-linux-gnu/\n\
                           ~/.rustup/update-hashes/1.99.0-aarch64-unknown-linux-gnu\n";
/// The largest entry of each kind, in bytes.
const CACHE_LIMITS: [(&str, u64); 2] = [
    ("CARGO_CACHE_LIMIT", 2_000_000_000),
    ("TOOLS_CACHE_LIMIT", 1_000_000_000),
];

/// The steps of `job` that use the action `action`.
fn steps_using<'a>(job: &'a Yaml, action: &str) -> Vec<&'a Yaml> {
    (job["steps"].as_vec().into_iter().flatten())
        .filter(|step| uses(step, action))
        .collect()
}

#[test]
fn the_caches_are_restored_by_the_lines_and_saved_only_from_main() {
    let mut restores = Vec::new();
    let mut saves = Vec::new();
    for (path, document) in workflows() {
        for (key, job) in jobs(&document) {
            assert!(
                steps_using(job, "actions/cache").is_empty(),
                "{path}: {key}"
            );
            for (action, found) in [
                ("actions/cache/restore", &mut restores),
                ("actions/cache/save", &mut saves),
            ] {
                for step in steps_using(job, action) {
                    // Each step names one of the two kinds, with its paths.
                    let with = &step["with"];
                    let kind = match with["key"].as_str() {
                        Some(CARGO_KEY) => "cargo",
                        Some(TOOLS_KEY) => "tools",
                        other => panic!("{path}: {key}: the key {other:?}"),
                    };
                    let paths = if kind == "cargo" {
                        CARGO_PATHS
                    } else {
                        TOOLS_PATHS
                    };
                    assert_eq!(with["path"].as_str(), Some(paths), "{path}: {key}");
                    assert!(with["restore-keys"].is_badvalue(), "{path}: {key}");
                    found.push((path.clone(), key.to_string(), kind));
                }
            }
            // A job that writes to the caches through the API runs no code
            // of the repository and lives in the workflow that saves them.
            if job["permissions"]["actions"].as_str() == Some("write") {
                assert_eq!((path.as_str(), key), (CACHE, "prune"));
                assert!(steps_using(job, "actions/checkout").is_empty());
                for script in scripts_of(job) {
                    let builds = ["cargo xtask", "cargo build", "cargo run", "--manifest-path"];
                    assert!(!builds.iter().any(|text| script.contains(text)), "{script}");
                    let starts = |line: &str| line.trim_start().starts_with("cargo ");
                    assert!(!script.lines().any(starts), "{script}");
                }
            }
        }
    }
    // The lines restore both kinds in every job that builds or installs.
    let restored: Vec<(&str, &str)> = (restores.iter())
        .map(|(path, key, _)| (path.as_str(), key.as_str()))
        .collect();
    let mut expected = Vec::new();
    for (path, keys) in [
        (
            LINES[0],
            &["check", "formal", "qemu-boot", "image", "suite"][..],
        ),
        (LINES[1], &["check", "image", "suite"]),
        (LINES[2], &["check", "image", "suite", "drt"]),
        (LINES[3], &["image", "suite"]),
        (CACHE, &["build"]),
    ] {
        for key in keys {
            expected.extend([(path, *key), (path, *key)]);
        }
    }
    let mut sorted = restored.clone();
    sorted.sort_unstable();
    expected.sort_unstable();
    assert_eq!(sorted, expected);
    let saved: Vec<_> = saves
        .iter()
        .map(|(path, key, kind)| (path.as_str(), key.as_str(), *kind))
        .collect();
    assert_eq!(
        saved,
        [(CACHE, "build", "tools"), (CACHE, "build", "cargo")]
    );
    // The lines restore only.
    for path in &LINES[..4] {
        assert_eq!(
            workflow(path)["cache-mode"].as_str(),
            Some("read"),
            "{path}"
        );
    }
    // The workflow that saves runs on pushes to main and on a schedule,
    // and only on main.
    let cache = workflow(CACHE);
    assert_eq!(events(&cache), ["push", "schedule"]);
    let branches = &cache["on"]["push"]["branches"];
    assert_eq!(branches.as_vec().map(Vec::len), Some(1));
    assert_eq!(branches[0].as_str(), Some("main"));
    let build = &cache["jobs"]["build"];
    assert!(on_main(build));
    let prune = &cache["jobs"]["prune"];
    assert_eq!(
        prune["if"].as_str(),
        Some("github.ref == 'refs/heads/main' && needs.build.result == 'success'")
    );
    assert_eq!(deadline_problems(&cache, false), (1, Vec::new()));
    // A push that changes a file of a key builds the caches again.
    let tree = Tree::load(&crate::common::repo::root()).expect("the tracked files");
    let locks: Vec<String> = (crate::check::WORKSPACES.iter())
        .map(|workspace| format!("{workspace}/Cargo.lock"))
        .collect();
    for lock in &locks {
        assert!(tree.exists(lock), "{lock}");
        assert!(CARGO_KEY.contains(&format!("'{lock}'")), "{lock}");
    }
    let hashed = |key: &str| key.matches("'").count() / 2;
    assert_eq!(hashed(CARGO_KEY), locks.len() + 1);
    assert_eq!(hashed(TOOLS_KEY), 2);
    let mut watched: Vec<&str> = (cache["on"]["push"]["paths"].as_vec().into_iter().flatten())
        .filter_map(Yaml::as_str)
        .collect();
    watched.sort_unstable();
    let mut files = vec![CACHE, "rust-toolchain.toml", "toolchains.toml"];
    files.extend(locks.iter().map(String::as_str));
    files.sort_unstable();
    assert_eq!(watched, files);
    assert!(CARGO_KEY.contains("'rust-toolchain.toml'"));
    for file in ["'rust-toolchain.toml'", "'toolchains.toml'"] {
        assert!(TOOLS_KEY.contains(file), "{file}");
    }
    // The paths of the toolchain name the channel of `rust-toolchain.toml`.
    let toolchain: toml::Table =
        toml::from_str(tree.text("rust-toolchain.toml").expect("tracked")).expect("TOML");
    let channel = toolchain["toolchain"]["channel"]
        .as_str()
        .expect("the channel");
    let host = format!("{channel}-aarch64-unknown-linux-gnu");
    assert!(TOOLS_PATHS.contains(&format!("~/.rustup/toolchains/{host}/\n")));
    assert!(TOOLS_PATHS.contains(&format!("~/.rustup/update-hashes/{host}\n")));
    // So does the report of the sizes of the paths.
    let check = tree.text(LINES[0]).expect("tracked");
    assert!(
        check.contains(&format!("~/.rustup/toolchains/{host}/\n")),
        "{check}"
    );
    // The limits of the entries.
    for (name, limit) in CACHE_LIMITS {
        let set = cache["env"][name]
            .as_str()
            .and_then(|text| text.parse::<u64>().ok());
        assert!(
            set.is_some_and(|set| set > 0 && set <= limit),
            "{name}: {set:?}"
        );
    }
}

/// The scripts of the steps of `job`.
fn scripts_of(job: &Yaml) -> Vec<&str> {
    (job["steps"].as_vec().into_iter().flatten())
        .filter_map(|step| step["run"].as_str())
        .collect()
}

/// The option that makes apt keep its packages in the directory of the
/// tools cache.
const APT_ARCHIVES: &str = "-o Dir::Cache::Archives=\"$HOME/.cache/krepi-ci/apt\"";
/// The commands that end a step that installs with apt. apt, which runs as
/// root, leaves beside the packages a lock and a partial directory that the
/// runner user cannot read, and `du` and the save of the workflow cache
/// would fail on them.
const APT_CLEANUP: [&str; 2] = [
    "sudo rm -rf ~/.cache/krepi-ci/apt/partial ~/.cache/krepi-ci/apt/lock",
    "sudo chown -R \"$(id -u):$(id -g)\" ~/.cache/krepi-ci/apt",
];

#[test]
fn every_apt_install_leaves_the_packages_alone_in_the_tools_cache() {
    let mut count = 0;
    for (path, document) in workflows() {
        for (key, job) in jobs(&document) {
            for script in scripts_of(job) {
                if !script.contains("apt-get install") {
                    continue;
                }
                count += 1;
                assert!(script.contains(APT_ARCHIVES), "{path}: {key}");
                let lines = logical_lines(script);
                let last: Vec<&str> = (lines.iter().rev().take(2).rev())
                    .map(|line| line.trim())
                    .collect();
                assert_eq!(last, APT_CLEANUP, "{path}: {key}");
            }
        }
    }
    // The three jobs that install in the pull request line, the two in each
    // of the full and nightly lines, the suite of the weekly line and
    // `cache build`.
    assert_eq!(count, 9);
}

/// The workflow that drafts a release.
const RELEASE: &str = ".github/workflows/release.yml";

#[test]
fn the_release_workflow_runs_on_main_by_hand_and_only_drafts() {
    let release = workflow(RELEASE);
    assert_eq!(events(&release), ["workflow_dispatch"]);
    let input = &release["on"]["workflow_dispatch"]["inputs"]["run"];
    assert_eq!(input["required"].as_bool(), Some(true));
    let all = jobs(&release);
    assert_eq!(
        all.iter().map(|(key, _)| *key).collect::<Vec<_>>(),
        ["assets", "draft"]
    );
    for (key, job) in &all {
        assert!(on_main(job), "{key}");
        let permissions = job["permissions"].as_hash().expect("the permissions");
        let grants: Vec<(&str, &str)> = (permissions.iter())
            .map(|(scope, level)| {
                (
                    scope.as_str().expect("a scope"),
                    level.as_str().expect("a level"),
                )
            })
            .collect();
        if *key == "draft" {
            assert_eq!(grants, [("contents", "write")]);
        } else {
            assert!(
                grants.iter().all(|(_, level)| *level == "read"),
                "{grants:?}"
            );
        }
    }
    // The assets are written by the repository's code with read permissions.
    let assets = &release["jobs"]["assets"];
    let script = scripts_of(assets).join("\n");
    assert!(
        script.contains("cargo xtask release-assets --run"),
        "{script}"
    );
    // It takes the receipt of the formal job beside the check receipt.
    assert!(
        script.contains("formal=$(pick check-receipt-formal)"),
        "{script}"
    );
    assert!(
        script.contains(" --formal-receipt artifacts/release-input/formal/"),
        "{script}"
    );
    // It downloads that receipt into the directory that it names.
    let download = (steps_using(assets, "actions/download-artifact").into_iter())
        .find(|step| step["with"]["path"].as_str() == Some("artifacts/release-input/formal"))
        .expect("the download of the receipt of the formal job");
    let ids = download["with"]["artifact-ids"].as_str();
    assert_eq!(ids, Some("${{ steps.artifacts.outputs.formal }}"));
    assert!(
        script.contains("cargo xtask run-record --id \"$INPUT_RUN\""),
        "{script}"
    );
    // The job with the write permission runs no code of the repository and
    // creates a draft only, between two checks that its tag does not exist.
    let draft = &release["jobs"]["draft"];
    assert_eq!(needs(draft), ["assets"]);
    assert!(steps_using(draft, "actions/checkout").is_empty());
    let script = scripts_of(draft).join("\n");
    for text in [
        "cargo ",
        "gh release",
        "draft=false",
        "PATCH",
        "--method PUT",
        "/git/refs",
    ] {
        assert!(!script.contains(text), "{text}");
    }
    let created = script
        .find("--method POST \"repos/$GITHUB_REPOSITORY/releases\"")
        .expect("the release is created");
    assert!(script.contains("-F draft=true -F prerelease=true -f make_latest=false"));
    let checks: Vec<usize> = script
        .match_indices("if [ \"$(tags)\" != 0 ]; then")
        .map(|(at, _)| at)
        .collect();
    assert_eq!(checks.len(), 2, "{script}");
    assert!(checks[0] < created && created < checks[1]);
    assert!(script.contains("sha256sum --check --strict SHA256SUMS"));
    let downloads = steps_using(draft, "actions/download-artifact");
    assert_eq!(downloads.len(), 1);
    assert_eq!(
        downloads[0]["with"]["name"].as_str(),
        Some("${{ needs.assets.outputs.artifact }}")
    );
    // That name is the name of the upload of the job that wrote the assets.
    let uploads = steps_using(assets, "actions/upload-artifact");
    assert_eq!(uploads.len(), 1);
    let name = uploads[0]["with"]["name"].as_str();
    assert!(name.is_some());
    assert_eq!(name, assets["outputs"]["artifact"].as_str());
}

/// The workflow of the monthly usage summary.
const USAGE: &str = ".github/workflows/usage.yml";

#[test]
fn the_usage_workflow_runs_monthly_and_by_hand_with_read_permissions() {
    let usage = workflow(USAGE);
    assert_eq!(events(&usage), ["schedule", "workflow_dispatch"]);
    // One schedule, on the second day of each month.
    let schedules = usage["on"]["schedule"].as_vec().expect("the schedule");
    assert_eq!(schedules.len(), 1);
    let cron = schedules[0]["cron"].as_str().expect("a cron");
    let fields: Vec<&str> = cron.split_whitespace().collect();
    assert_eq!(fields.len(), 5, "{cron}");
    assert_eq!(fields[2..], ["2", "*", "*"], "{cron}");
    let month = &usage["on"]["workflow_dispatch"]["inputs"]["month"];
    assert_eq!(month["required"].as_bool(), Some(false));
    let all = jobs(&usage);
    assert_eq!(all.len(), 1);
    let (_, job) = all[0];
    assert!(on_main(job));
    // Room for the several thousand requests of a busy month.
    assert_eq!(job["timeout-minutes"].as_i64(), Some(120));
    let permissions = job["permissions"].as_hash().expect("the permissions");
    assert!(!permissions.is_empty());
    for (scope, level) in permissions {
        assert_eq!(level.as_str(), Some("read"), "{scope:?}");
    }
    // The step that reads the data turns workflow commands off before it
    // reads anything and on again when it ends, and the summary is written
    // by the command.
    let read = (job["steps"].as_vec().into_iter().flatten())
        .find(|step| step["name"].as_str() == Some("Read the usage"))
        .and_then(|step| step["run"].as_str())
        .expect("the step that reads the data");
    assert!(read.starts_with(STOP_COMMANDS), "{read}");
    assert!(read.contains("/actions/runs?created="));
    assert!(read.contains("jobs?filter=all"));
    assert!(read.contains("https://ghcr.io/token?scope=repository:$package:pull"));
    // Every request to the API goes through the one function that tries a
    // failed request again three times, each try into a file first, and
    // every request to the registry through curl with its retries.
    assert_eq!(read.matches("gh api ").count(), 1, "{read}");
    assert!(read.contains("local tries=4 try"));
    assert!(
        read.contains("if gh api --paginate \"$2\" --jq \"$3\" > \"$data/answer.jsonl\"; then")
    );
    assert!(read.contains("sleep $((10 * 2 ** (try - 1)))"));
    let curls: Vec<&str> = read.lines().filter(|line| line.contains("curl ")).collect();
    assert_eq!(curls.len(), 2, "{read}");
    for line in curls {
        assert!(line.contains("curl -fsS --retry 3 "), "{line}");
    }
    let scripts = scripts_of(job).join("\n");
    assert!(scripts.contains("cargo xtask usage --input artifacts/usage/input.json"));
    assert_eq!(
        usage["env"]["REPOSITORIES"].as_str(),
        Some("casxi-lab/krepi casxi-lab/kosmo casxi-lab/kalyx")
    );
}

#[test]
fn the_canary_workflow_is_valid_and_runs_on_no_pull_request() {
    let path = ".github/workflows/formal-canary.yml";
    let text = include_str!("../../../.github/workflows/formal-canary.yml");
    let problems = crate::workflows::check([(path, Some(text.as_bytes()))]);
    assert_eq!(problems, Vec::<String>::new());
    assert!(!crate::workflows::runs_on_pull_request(text));
}
