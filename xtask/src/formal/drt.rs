//! `cargo xtask formal drt`: the differential random tests of the object
//! table, as `docs/formal-verification.md` (Differential random tests) says.
//!
//! The host builds the test executable of the kernel library twice, as it
//! is and with the implementation mutant [`MUTANT`] of the target registry.
//! Then, in a container of the pinned image with `--image` or here, the
//! driver of the specification is built twice, as it is and with the
//! specification mutant [`SPEC`]; the [generator](generate) makes the
//! sequences from the answers of the first, and the host side, both
//! executables, and the second driver answer the same requests. The
//! [comparison](report) passes when the host side agrees with the
//! specification at every step, every entry was called, every entry that
//! can be refused was refused and accepted, and each mutant shows as a
//! first difference at its entry.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitCode, Stdio};
use std::time::{Duration, Instant};

use clap::{Arg, ArgMatches, value_parser};
use serde_json::Value;
use walkdir::WalkDir;

use super::outcome::{self, Site::BaseBuild};
use super::toolchain::environment::{self, RunDirs, Tool::LakeEnvLean};
use super::{Layout, base, lean, process, registry, run, toolchain};
use crate::check::{GATE_FLAGS, REPLAYED, cargo};
use crate::repo::Tree;
use wire::{Answer, Request, Response};

mod generate;
mod report;
#[cfg(test)]
mod tests;
mod wire;

/// The time that the Lean builds of one run share.
pub const BUDGET: Duration = Duration::from_secs(600);

/// The ignored test of the kernel library that answers the requests of the
/// file [`INPUT`] names in the file [`OUTPUT`] names.
pub const TEST: &str = "objects::tests::drt::answers_the_requests";

/// The variables of the host side: the file of requests and that of the
/// responses.
pub const INPUT: &str = "KREPI_DRT_INPUT";
pub const OUTPUT: &str = "KREPI_DRT_OUTPUT";

/// The implementation mutant, by its name in the target registry.
pub const MUTANT: &str = "resolve-ignores-generation";

/// The specification mutant `stage-frame`: `WriteSet.stage` copies the item
/// of a key that the buffer holds again, where it keeps the first copy
/// (`docs/domains/objects-capabilities/objects/proof.md`, the frame of
/// `stage`). Its file in the Lake project, the text and its replacement.
pub const SPEC: (&str, &str, &str) = (
    "Krepi/Spec/Objects/WriteSet.lean",
    "  if ws.keys.contains k then .ok ws\n",
    "  if ws.keys.contains k then .ok ⟨ws.entries.map fun e => if e.1 = k then (k, t.item k) else e⟩\n",
);

/// The executable of the driver of the specification.
pub const DRIVER: &str = "krepiDrtObjects";

/// The command line of `cargo xtask formal drt`, with `about`.
pub fn cli(about: &'static str) -> clap::Command {
    let number = |name: &'static str, default: &'static str, help: &'static str| {
        let arg = Arg::new(name)
            .long(name)
            .value_name("N")
            .default_value(default);
        arg.value_parser(value_parser!(u64)).help(help)
    };
    let executable = |name: &'static str, other: &'static str, help: &'static str| {
        let arg = Arg::new(name)
            .long(name)
            .value_name("EXE")
            .requires(other)
            .help(help);
        arg.conflicts_with("image")
            .value_parser(value_parser!(PathBuf))
    };
    clap::Command::new("drt").about(about).args([
        number("seed", "0", "The seed of the first sequence; sequence i has the seed S + i"),
        number("sequences", "200", "The number of sequences"),
        clap::arg!(--image "Run the tests in a container of the pinned image on the executables built here"),
        executable("kernel", "mutant", "Run the tests with this test executable of the kernel library"),
        executable("mutant", "kernel", "and this one of the implementation mutant, without building"),
    ])
}

/// Entry point of `cargo xtask formal drt` in `root`: it prints the summary
/// of the comparison, or `FAILED` and why it could not compare, and exits
/// with 1 unless the comparison passed.
pub fn command(root: &Path, matches: &ArgMatches) -> ExitCode {
    process::init();
    let number = |name: &str| matches.get_one::<u64>(name).copied().unwrap_or_default();
    let (seed, sequences) = (number("seed"), number("sequences"));
    let given = |name: &str| matches.get_one::<PathBuf>(name).cloned();
    let passed = match given("kernel").zip(given("mutant")) {
        Some((kernel, mutant)) => {
            run_dir(root).and_then(|run| inner(root, &run, [&kernel, &mutant], seed, sequences))
        }
        None => outer(root, seed, sequences, matches.get_flag("image")),
    };
    process::stop_if_asked();
    let passed = passed.unwrap_or_else(|error| {
        println!("FAILED {error}");
        false
    });
    ExitCode::from(u8::from(!passed))
}

/// A new run directory below `root`.
fn run_dir(root: &Path) -> Result<run::RunDir, String> {
    run::RunDir::create(root).map_err(|error| format!("no run directory: {error}"))
}

/// The host part: the two test executables, built in a new run directory,
/// then the tests in a container of the pinned image with `image`, or here.
fn outer(root: &Path, seed: u64, sequences: u64, image: bool) -> Result<bool, String> {
    let begin = Instant::now();
    let run = run_dir(root)?;
    let (work, logs) = (run.path.join("work"), run.path.join("logs"));
    let kernel = root.join(Layout::PRODUCTION.kernel);
    let manifest = kernel.join("Cargo.toml");
    let positive = build(root, &manifest, None, &logs.join("kernel-build.log"))?;
    process::stop_if_asked();
    let registry = registry::parse(&base::read(&root.join(Layout::PRODUCTION.registry))?)?;
    let mutants = registry.targets.iter().flat_map(|target| &target.mutants);
    let found = Vec::from_iter(mutants.filter(|mutant| mutant.name == MUTANT));
    let [mutant] = found[..] else {
        return Err(format!("the target registry has not one mutant {MUTANT}"));
    };
    let copy = work.join("kernel");
    copy_tree(&kernel, &copy, &["target"])?;
    let file = copy.join(&mutant.file);
    let text = patched(&base::read(&file)?, &mutant.find, &mutant.replace)?;
    base::write(&file, &text)?;
    let (manifest, target) = (copy.join("Cargo.toml"), work.join("kernel-target"));
    let log = logs.join("mutant-build.log");
    let mutated = build(root, &manifest, Some(&target), &log)?;
    process::stop_if_asked();
    println!("drt: host builds {:.1} s", begin.elapsed().as_secs_f64());
    if !image {
        return inner(root, &run, [&positive, &mutated], seed, sequences);
    }
    if !cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        return Err(
            "--image runs executables of the host in the image: it needs linux-aarch64".into(),
        );
    }
    let pin = base::read(&root.join(Layout::PRODUCTION.image_pin))?;
    let (_, image) = toolchain::image_pin(&pin).ok_or("the image pin pins no image")?;
    let owner = fs::metadata(root).map_err(|error| format!("{}: {error}", root.display()))?;
    let user = format!("{}:{}", owner.uid(), owner.gid());
    let xtask = std::env::current_exe().map_err(|error| format!("no xtask: {error}"))?;
    let name = format!("krepi-drt-{}", std::process::id());
    let programs = [xtask.as_path(), &positive, &mutated];
    let args = container(root, &image, &name, &user, programs, seed, sequences)?;
    let remove = || {
        Command::new("docker")
            .args(["rm", "--force", &name])
            .output()
    };
    let _ = remove();
    let client = Command::new("docker").args(&args).spawn();
    let mut client = client.map_err(|error| format!("cannot run docker: {error}"))?;
    // A stop signal kills the client and removes the container, as in the
    // formal step of `cargo xtask check`.
    let status = loop {
        if process::stop_signal().is_some() {
            let _ = client.kill();
            let _ = client.wait();
            let _ = remove();
            process::stop_if_asked();
        }
        match client.try_wait() {
            Ok(None) => std::thread::sleep(Duration::from_millis(50)),
            done => break done,
        }
    };
    let _ = remove();
    let status = status.map_err(|error| format!("cannot run docker: {error}"))?;
    Ok(status.is_some_and(|status| status.success()))
}

/// The arguments of `docker` that run `xtask formal drt` on the two test
/// executables of `programs`, after xtask, in a container `name` of `image`
/// as `user`, with the repository root `root` mounted at its path: the flags
/// of the gate's containers, as the formal step of `cargo xtask check` runs
/// them. The three programs must lie below the root.
fn container(
    root: &Path,
    image: &str,
    name: &str,
    user: &str,
    programs: [&Path; 3],
    seed: u64,
    sequences: u64,
) -> Result<Vec<String>, String> {
    if !programs.iter().all(|program| program.starts_with(root)) {
        return Err(format!(
            "xtask and the test executables must lie below the root: {programs:?}"
        ));
    }
    let [xtask, kernel, mutant] = programs.map(environment::text);
    let (path, xtask, kernel, mutant) = (environment::text(root)?, xtask?, kernel?, mutant?);
    let words = |text: String| Vec::from_iter(text.split(' ').map(String::from));
    let mut args = words(format!(
        "run --rm --name {name} {GATE_FLAGS} --user {user} --volume"
    ));
    args.extend([
        format!("{path}:{path}"),
        "--workdir".into(),
        path,
        image.into(),
        xtask,
    ]);
    let drt = ["formal", "drt", "--kernel"].map(String::from).into_iter();
    args.extend(drt.chain([kernel, "--mutant".into(), mutant]));
    args.extend(words(format!("--seed {seed} --sequences {sequences}")));
    Ok(args)
}

/// Builds the library tests of the root package of the kernel workspace at
/// `manifest` from `root`, in the target directory `target` when given, with
/// the output in `log`, and gives their test executable.
fn build(
    root: &Path,
    manifest: &Path,
    target: Option<&Path>,
    log: &Path,
) -> Result<PathBuf, String> {
    let mut command = Command::new(cargo());
    let args = "test --locked --lib --no-run --message-format=json-render-diagnostics";
    command.current_dir(root).args(args.split(' '));
    command
        .args(["--package", Layout::PRODUCTION.package, "--manifest-path"])
        .arg(manifest);
    if let Some(target) = target {
        command.arg("--target-dir").arg(target);
    }
    let built = command
        .output()
        .map_err(|error| format!("cannot run cargo: {error}"))?;
    let output = [built.stdout.as_slice(), &built.stderr].concat();
    base::write(log, &String::from_utf8_lossy(&output))?;
    let tests = executables(&String::from_utf8_lossy(&built.stdout));
    let wrong = format!(
        "the build gave not one test executable; see {}",
        log.display()
    );
    match &tests[..] {
        [test] if built.status.success() => Ok(test.clone()),
        _ => Err(wrong),
    }
}

/// The test executables of the JSON messages of a Cargo build.
fn executables(messages: &str) -> Vec<PathBuf> {
    let messages = messages.lines().flat_map(serde_json::from_str::<Value>);
    let tests = messages.filter(|message| message["profile"]["test"] == true);
    tests
        .filter_map(|test| test["executable"].as_str().map(PathBuf::from))
        .collect()
}

/// Copies the tree `from` to `to`, which must not exist, without the
/// entries of `from` named in `skip`.
fn copy_tree(from: &Path, to: &Path, skip: &[&str]) -> Result<(), String> {
    let kept = |entry: &walkdir::DirEntry| {
        let name = entry.file_name().to_str().unwrap_or_default();
        entry.depth() != 1 || !skip.contains(&name)
    };
    if to.exists() {
        return Err(format!("{} exists", to.display()));
    }
    for entry in WalkDir::new(from).into_iter().filter_entry(kept) {
        let entry = entry.map_err(|error| format!("cannot copy {}: {error}", from.display()))?;
        let path = to.join(entry.path().strip_prefix(from).unwrap_or(entry.path()));
        let copied = match entry.file_type().is_dir() {
            true => fs::create_dir_all(&path),
            false => fs::copy(entry.path(), &path).map(|_| ()),
        };
        copied.map_err(|error| format!("{}: {error}", path.display()))?;
    }
    Ok(())
}

/// `text` with `find`, which it must hold exactly once, replaced by
/// `replace`.
fn patched(text: &str, find: &str, replace: &str) -> Result<String, String> {
    match text.matches(find).count() {
        1 => Ok(text.replacen(find, replace, 1)),
        n => Err(format!(
            "the text to replace occurs {n} times, not once: {find:?}"
        )),
    }
}

/// A driver of the specification that answers one request at a time: its
/// process, with its standard error in a file.
struct Driver {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    stderr: PathBuf,
}

impl Driver {
    /// Starts `command` with its standard error in `stderr`.
    fn start(mut command: Command, stderr: &Path) -> Result<Driver, String> {
        let log =
            fs::File::create(stderr).map_err(|error| format!("{}: {error}", stderr.display()))?;
        command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(log);
        let mut child = command
            .spawn()
            .map_err(|error| format!("cannot start the driver: {error}"))?;
        let (input, output) = (child.stdin.take(), child.stdout.take());
        let (input, output) = input.zip(output).ok_or("the driver has no pipes")?;
        let output = BufReader::new(output);
        Ok(Driver {
            child,
            input,
            output,
            stderr: stderr.to_path_buf(),
        })
    }

    /// The response of the driver to `request`.
    fn ask(&mut self, request: &Request) -> Result<Response, String> {
        let gone = |what: String| {
            let log = self.stderr.display();
            format!(
                "the driver of the specification {what} at {}; its standard error is in {log}",
                request.json()
            )
        };
        let sent = writeln!(self.input, "{}", request.json()).and_then(|()| self.input.flush());
        sent.map_err(|error| gone(format!("took no request: {error}")))?;
        let mut line = String::new();
        match self.output.read_line(&mut line) {
            Ok(0) => Err(gone("ended".into())),
            Ok(_) => Response::from_json(line.trim_end_matches('\n')),
            Err(error) => Err(gone(format!("gave no line: {error}"))),
        }
    }

    /// Ends the input of the driver, which must then exit with 0 and have
    /// written nothing to its standard error.
    fn finish(mut self) -> Result<(), String> {
        drop(self.input);
        let status = self.child.wait().map_err(|error| error.to_string());
        let spoke = fs::metadata(&self.stderr).map_or(true, |file| file.len() > 0);
        let log = self.stderr.display();
        match status? {
            status if status.success() && !spoke => Ok(()),
            status => Err(format!(
                "the driver ended with {status}; its standard error is in {log}"
            )),
        }
    }
}

/// The responses of the test executable `program` of the kernel library to
/// the requests of `input`, written to `output`, with its output in `log`,
/// and whether the test passed.
fn host_side(
    program: &Path,
    input: &Path,
    output: &Path,
    log: &Path,
) -> Result<(Vec<Response>, bool), String> {
    let mut command = Command::new(program);
    command
        .args(["--exact", "--ignored", "--nocapture", TEST])
        .env_clear();
    let ran = command.env(INPUT, input).env(OUTPUT, output).output();
    let ran = ran.map_err(|error| format!("cannot run {}: {error}", program.display()))?;
    let text = String::from_utf8_lossy(&[ran.stdout.as_slice(), &ran.stderr].concat()).into_owned();
    base::write(log, &text)?;
    let passed = ran.status.success() && text.lines().any(|line| line.starts_with(REPLAYED));
    let responses = wire::host_responses(&fs::read_to_string(output).unwrap_or_default())?;
    Ok((responses, passed))
}

/// The tests with the two test executables `executables`, the kernel's and
/// its mutant's, in the run directory `run` of `root`: the drivers built,
/// the sequences from `seed` made and answered, and the summary printed.
fn inner(
    root: &Path,
    run: &run::RunDir,
    executables: [&Path; 2],
    seed: u64,
    sequences: u64,
) -> Result<bool, String> {
    let (layout, begin) = (&Layout::PRODUCTION, Instant::now());
    let host = run::host().ok_or("the tools are pinned for linux-aarch64 and darwin-arm64")?;
    let manifest = toolchain::parse(&base::read(&root.join(layout.toolchain))?)?;
    let backend = environment::installation(&manifest, host, root)?.backend();
    let (work, logs) = (run.path.join("work"), run.path.join("logs"));
    let dirs = RunDirs {
        home: work.join("home"),
        tmp: work.join("tmp"),
    };
    let env = environment::environment(LakeEnvLean, &manifest, host, root, &dirs)?;
    let (tree, project) = (Tree::load(root)?, root.join(layout.project));
    let below = format!("{}/{}/", layout.project, layout.namespace);
    let mut drivers: Vec<PathBuf> = Vec::new();
    for (sequence, name) in (1..).zip(["stage", "stage-spec"]) {
        let stage = work.join(name);
        let staged = lean::create_stage(&project, &project, &stage, &backend)?;
        for (path, _) in tree.entries().filter(|(path, _)| path.starts_with(&below)) {
            lean::copy_into(root, &stage, path)?;
        }
        // The driver of the specification mutant starts from the build of
        // the first, `<project>/.lake/build/bin/<driver>`.
        if let Some(built) = drivers.first().and_then(|driver| driver.ancestors().nth(2)) {
            copy_tree(built, &staged.join(".lake/build"), &[])?;
            let (file, find, replace) = SPEC;
            let text = patched(&base::read(&staged.join(file))?, find, replace)?;
            base::write(&staged.join(file), &text)?;
        }
        let left = (begin + BUDGET)
            .checked_duration_since(Instant::now())
            .unwrap_or_default();
        let ran = process::run(&process::Spec {
            name: ["build", "build-spec"][sequence as usize - 1],
            program: "lake",
            args: &lean::build_args(&[DRIVER], true),
            cwd: &staged,
            env: &env,
            stdin: None,
            logs: &logs,
            sequence,
            limit: run::limit(BaseBuild.cap(), left, left),
            begin: Instant::now(),
        });
        if let Some(why) = outcome::classify(BaseBuild, &ran, 0, None).reason {
            return Err(format!("{why}; its output is in {}", logs.display()));
        }
        drivers.push(staged.join(".lake/build/bin").join(DRIVER));
    }
    let built = begin.elapsed().as_secs_f64();
    let started = Instant::now();
    let driver = |at: usize, name: &str| {
        let mut command = Command::new(&drivers[at]);
        env.apply(&mut command);
        Driver::start(command, &logs.join(format!("{name}.stderr")))
    };
    let mut spec = driver(0, "driver")?;
    let mut made = Vec::new();
    for at in 0..sequences {
        let made_one = generate::sequence(seed.wrapping_add(at), |request| {
            let response = spec.ask(request)?;
            match &response.answer {
                Answer::Bad(why) => Err(format!(
                    "the driver of the specification refused {} as {why}",
                    request.json()
                )),
                _ => Ok(response),
            }
        })?;
        made.push(made_one);
        process::stop_if_asked();
    }
    spec.finish()?;
    let requests = made.iter().flat_map(|sequence| &sequence.requests);
    let text = String::from_iter(requests.clone().map(|request| request.line() + "\n"));
    let input = work.join("requests");
    base::write(&input, &text)?;
    let mut sides = Vec::new();
    for (program, name) in executables.into_iter().zip(["kernel", "mutant"]) {
        let output = work.join(format!("{name}.responses"));
        let log = logs.join(format!("{name}.log"));
        sides.push(host_side(program, &input, &output, &log)?);
    }
    let mut mutated = driver(1, "driver-spec")?;
    let replayed = Vec::from_iter(requests.map(|request| mutated.ask(request)));
    mutated.finish()?;
    let replayed = replayed.into_iter().collect::<Result<Vec<_>, _>>()?;
    let spec = Vec::from_iter(made.iter().flat_map(|sequence| sequence.spec.clone()));
    let [(kernel, kernel_passed), (mutant, mutant_passed)] =
        <[_; 2]>::try_from(sides).map_err(|_| "two sides")?;
    let compared = report::Compared {
        seed,
        sequences: &made,
        sha256: toolchain::sha256(text.as_bytes()),
        positive: report::differences(&made, &spec, &kernel),
        negatives: [
            report::differences(&made, &spec, &mutant),
            report::differences(&made, &replayed, &kernel),
        ],
    };
    let (lines, mut passed) = compared.summary();
    lines.iter().for_each(|line| println!("{line}"));
    for (passed_side, name) in [(kernel_passed, "kernel"), (mutant_passed, "mutant")] {
        if !passed_side {
            println!(
                "FAILED the {name} test executable did not pass {TEST}: its output is in {}",
                logs.display()
            );
            passed = false;
        }
    }
    let seconds = started.elapsed().as_secs_f64();
    println!(
        "seconds: Lean builds {built:.1}, run {seconds:.1}; run directory {}",
        run.path.display()
    );
    Ok(passed)
}
