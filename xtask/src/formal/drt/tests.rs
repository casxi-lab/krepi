//! The tests of `cargo xtask formal drt`: the generator with a stand-in of
//! the driver of the specification, the two forms of the requests and
//! responses, the comparison, the corpus and its minimization, the repeat
//! of a difference, the two mutants on the files they change, the driver
//! and the host side as processes, the container and the command line.
//! The whole command runs in the step of CI and on a host with the tools.

use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::fs::PermissionsExt;
use std::slice;

use super::corpus::{self, Feature};
use super::generate::{FILL, ILLEGAL, OWNERS, SIZES, STEPS, Sequence, SplitMix64, W};
use super::report::{Compared, Difference, ENTRIES, NEGATIVES, Source, differences};
use super::*;
use crate::common::scratch::Scratch;

#[test]
fn splitmix64_gives_its_reference_outputs() {
    let mut rng = SplitMix64::new(0);
    let outputs = [(); 3].map(|()| rng.next());
    assert_eq!(
        outputs,
        [0xe220a8397b1dcdaf, 0x6e789e6aa1b965f4, 0x06c45d188009454f]
    );
    assert_eq!(SplitMix64::new(1).below(0), 0);
    assert!((0..1000).all(|_| rng.below(7) < 7));
}

/// A record of 0.
const ZERO: &str = "0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0";

/// The capacities that the stand-in validates.
const CAPACITIES: &str = "1/1/1/1/1/1/1/0/0/0/0/0/32/1";

/// A stand-in of the driver of the specification: it builds a table of one
/// slot in each pool once, occupies and releases those slots with their
/// generations, numbers the references that `occupy` gives and the free
/// records, and answers `bad` what the driver would not run, `ok` the rest
/// but a refused `ObjectTable::new`, `occupy` or `release`.
#[derive(Default)]
struct Stand {
    table: bool,
    handles: usize,
    records: Vec<usize>,
    /// The first pool number, the state and the generation of the slot of
    /// each pool, and the position and generation of each reference.
    first: u64,
    slots: [(&'static str, u64); 6],
    refs: BTreeMap<usize, (usize, u64)>,
}

/// Whether the capacities `caps` are valid as `Capacities::valid` states.
fn valid(caps: &[u64]) -> bool {
    let reserves = (0..5).all(|at| caps[7 + at] <= caps[at]);
    caps[..7].iter().all(|cap| *cap > 0) && caps[1] >= caps[0] && reserves && caps[5] <= 65_536
}

impl Stand {
    fn answer(&mut self, request: &Request) -> Result<Response, String> {
        let arg = |key| request.arg(key).unwrap_or_default();
        let op = request.op.as_str();
        let mut fields = BTreeMap::new();
        let mut handle = |fields: &mut BTreeMap<String, String>| {
            fields.insert("handle".to_string(), format!("h{}", self.handles));
            self.handles += 1;
            self.handles - 1
        };
        let held = |key| arg(key).strip_prefix('h').and_then(|n| n.parse().ok());
        let free = |key| held(key).is_some_and(|n| self.records.contains(&n));
        let answer = match op {
            "seq" => {
                *self = Stand::default();
                Answer::Ok(fields)
            }
            "ObjectTable::new" => {
                let caps = Vec::from_iter(arg("capacities").split('/'));
                let numbers = Vec::from_iter(caps.iter().map(|cap| cap.parse().unwrap_or(0)));
                let fits = !["0", "18446744073709551611"].contains(&arg("first"));
                match fits && valid(&numbers) && caps[..5].join("/") == arg("storage") {
                    true if self.table => Answer::Bad("table".into()),
                    true => {
                        (self.table, self.first) = (true, arg("first").parse().unwrap_or(0));
                        self.slots = [("free", 1); 6];
                        self.slots[4].0 = "kernel";
                        Answer::Ok(fields)
                    }
                    false => Answer::Err("InvalidConfiguration".into()),
                }
            }
            "objects::validate_capacities" => {
                fields.insert("capacities".into(), CAPACITIES.into());
                Answer::Ok(fields)
            }
            "record" | "start_record" => {
                let n = handle(&mut fields);
                self.records.push(n);
                Answer::Ok(fields)
            }
            "ObjectTable::occupy" if self.table => {
                let pool = arg("pool").parse::<u64>().unwrap_or(0);
                let at = pool.wrapping_sub(self.first) as usize;
                match self.slots.get_mut(at) {
                    Some(slot) if slot.0 == "free" && arg("slot") == "0" => {
                        let generation = slot.1;
                        slot.0 = "kernel";
                        self.refs.insert(handle(&mut fields), (at, generation));
                        let reference = format!("r{pool}:0:{generation}");
                        fields.insert("reference".into(), reference);
                        Answer::Ok(fields)
                    }
                    _ => Answer::Err("InvalidState".into()),
                }
            }
            "ObjectTable::release" if self.table => {
                match held("reference").and_then(|n| self.refs.get(&n).copied()) {
                    Some((at, generation)) if self.slots[at] == ("kernel", generation) => {
                        self.slots[at] = ("free", generation + 1);
                        Answer::Ok(fields)
                    }
                    Some(_) => Answer::Err("StaleReference".into()),
                    None => Answer::Err("InvalidState".into()),
                }
            }
            _ if op.starts_with("ObjectTable::") || op.starts_with("WriteSet::s") => {
                match self.table {
                    true => Answer::Ok(fields),
                    false => Answer::Bad("table".into()),
                }
            }
            "WriteSet::commit" if !self.table => Answer::Bad("table".into()),
            "QuotaRecord::split" | "QuotaRecord::merge" => {
                match free("parent") && free("child") && arg("parent") != arg("child") {
                    true => Answer::Ok(fields),
                    false => Answer::Bad("handle".into()),
                }
            }
            _ if op.starts_with("QuotaRecord::") && !free("record") => Answer::Bad("handle".into()),
            _ => Answer::Ok(fields),
        };
        let mut segments = Vec::new();
        for (at, (state, generation)) in self.slots.iter().enumerate().filter(|_| self.table) {
            let pool = self.first + at as u64;
            segments.push(format!("pool={pool}:{state}/{generation}/{ZERO}"));
        }
        let records = self.records.iter().map(|n| format!("h{n}:{ZERO}"));
        let records = records.collect::<Vec<_>>().join(";");
        segments.extend([
            "ws=".into(),
            "audit=0/0".into(),
            format!("records={records}"),
        ]);
        Ok(Response {
            answer,
            state: segments.join(" "),
        })
    }
}

/// The sequence of `seed` that the generator makes with the stand-in.
fn made(seed: u64) -> Sequence {
    let mut stand = Stand::default();
    generate::sequence(seed, |request| stand.answer(request)).expect("a sequence")
}

#[test]
fn the_generator_keeps_its_rules_with_a_stand_in_of_the_driver() {
    assert_eq!(made(5).requests, made(5).requests);
    assert_ne!(made(5).requests, made(6).requests);
    let made = Vec::from_iter((0..2_000).map(made));
    let (mut aimed, mut steps, mut fill) = (0, 0, 0);
    let (mut restaged, mut stale, mut seen) = (false, false, BTreeSet::new());
    for sequence in &made {
        let (requests, seed) = (&sequence.requests, sequence.seed);
        assert_eq!(requests[0], Request::new(format!("seq seed={seed}")));
        assert_eq!(sequence.fill, SplitMix64::new(seed).below(FILL) == 0);
        let length = requests.len() as u64 - 1;
        let bad = sequence
            .spec
            .iter()
            .position(|r| matches!(r.answer, Answer::Bad(_)));
        assert_eq!(bad, None, "seed {seed}: {:?}", bad.map(|at| &requests[at]));
        if sequence.fill {
            // The table, W distinct keys and one more.
            assert_eq!(length, W as u64 + 2);
            let keys = requests[2..].iter().map(|request| request.arg("key"));
            assert_eq!(keys.collect::<BTreeSet<_>>().len(), W + 1);
            assert_eq!(requests[1].op, "ObjectTable::new");
            fill += 1;
            continue;
        }
        assert!((1..=STEPS).contains(&length));
        (aimed, steps) = (aimed + sequence.aimed, steps + length as usize);
        // Allocations and root limits only of capacities that the
        // validation gave in the sequence, as the driver requires.
        for (at, request) in requests.iter().enumerate() {
            if request.op.starts_with("Capacities::") {
                assert_eq!(request.arg("capacities"), Some(CAPACITIES));
                let validated = requests[..at].iter().any(|r| r.op == ENTRIES[0].0);
                assert!(validated, "seed {seed} step {at}");
            }
            if request.op == "ObjectTable::occupy" {
                let slot = request.arg("slot").unwrap_or_default();
                let next = requests.get(at + 1).and_then(|next| next.arg("key"));
                restaged |= next.is_some_and(|key| key.ends_with(&format!(":{slot}")));
            }
            let directory = request.arg("kind") == Some("device_directory");
            let reference = request.arg("reference").unwrap_or_default();
            stale |= directory && (reference.ends_with(":0:0") || reference.ends_with(":0:2"));
            // The values of the distribution; a release of a reference whose
            // slot is allocated again, and of the device directory, each with
            // its slot and counts staged right before.
            let arg = |key| request.arg(key).unwrap_or_default();
            let near = |key| {
                arg(key)
                    .split('/')
                    .any(|n| n.parse().is_ok_and(|n: u64| n >> 63 == 1))
            };
            let caps = Vec::from_iter(arg("capacities").split('/').map(|cap| cap.parse()));
            let caps = Vec::from_iter(caps.into_iter().map(|cap| cap.unwrap_or(0)));
            let new = request.op == "ObjectTable::new";
            let slots = new && caps.get(5) == Some(&65_536);
            let free = (1..64).contains(&arg("free").parse().unwrap_or(0));
            let (kind, key) = (arg("kind"), |back: usize| {
                requests[at - back.min(at)].arg("key")
            });
            let slot = key(2) == Some(format!("slot:{kind}:0").as_str());
            let release = request.op == "ObjectTable::release" && slot;
            let release = release && key(1) == Some(format!("counts:{kind}").as_str());
            let refused = sequence.spec[at].answer == Answer::Err("StaleReference".into());
            let directory = release && directory && arg("reference").starts_with('r');
            let beyond = arg("reference").split(':').nth(1);
            let beyond = request.op == "ObjectTable::release" && beyond.is_some_and(|s| s != "0");
            for (name, fact) in [
                ("few free pages", free),
                ("the most others", arg("others") == u64::MAX.to_string()),
                ("invalid capacities", new && !valid(&caps)),
                ("the most capability slots", slots),
                ("a limit near 2^64", near("limits")),
                ("a charge near 2^64", near("n")),
                ("a release beyond its pool", beyond),
                ("a stale release", release && refused),
                ("a staged directory", directory),
            ] {
                seen.extend(fact.then_some(name));
            }
        }
    }
    // About one in FILL fills the buffer, and ILLEGAL percent of the steps
    // of the rest aim at a refusal.
    assert!((40..90).contains(&fill), "{fill}");
    let share = 100.0 * aimed as f64 / steps as f64;
    assert!(
        (ILLEGAL as f64 - 1.0..ILLEGAL as f64 + 1.0).contains(&share),
        "{share}"
    );
    // The occupations that stage their slot again after `occupy`, which the
    // specification mutant needs, and the resolves of a generation next to
    // that of an allocated slot, which the implementation mutant needs.
    assert!(restaged && stale);
    assert_eq!(seen.len(), 9, "{seen:?}");
}

#[test]
fn requests_and_responses_have_two_forms_that_compare_as_values() {
    let request = Request::new("ObjectTable::occupy pool=3 slot=0 owner=h2");
    assert_eq!(
        request.line(),
        "op ObjectTable::occupy pool=3 slot=0 owner=h2"
    );
    let json = r#"{"op":"ObjectTable::occupy","args":{"pool":3,"slot":0,"owner":"h2"}}"#;
    assert_eq!(request.json(), json);
    assert_eq!(request.arg("owner"), Some("h2"));
    let counts = Request::new("ObjectTable::counts pool=thread");
    assert_eq!(
        counts.json(),
        r#"{"op":"ObjectTable::counts","args":{"pool":"thread"}}"#
    );
    let seq = Request::new("seq seed=5");
    assert_eq!(seq.line(), "seq 5");
    assert_eq!(seq.json(), r#"{"op":"seq","args":{"seed":5}}"#);
    let discard = Request::new("WriteSet::discard");
    assert_eq!(discard.line(), "op WriteSet::discard");
    assert_eq!(discard.json(), r#"{"op":"WriteSet::discard","args":{}}"#);
    // A number of another form stays text, which the driver refuses.
    let check = Request::new("QuotaRecord::check record=h0 item=endpoints n=x");
    assert!(check.json().contains(r#""n":"x""#));
    let spec = Response::from_json(r#"{"ok":{"slot":3,"handle":"h0"},"state":"ws= records="}"#);
    let host = Response::from_lines("ok handle=h0 slot=3", "state ws= records=");
    assert_eq!(spec, host);
    let spec = spec.expect("a response");
    assert_eq!(spec.field("slot"), Some("3"));
    assert_eq!(spec.answer_text(), "ok handle=h0 slot=3");
    for (json, line, answer) in [
        (
            r#"{"err":"StaleReference","state":"s"}"#,
            "err StaleReference",
            Answer::Err("StaleReference".into()),
        ),
        (
            r#"{"bad":"table","state":"s"}"#,
            "bad table",
            Answer::Bad("table".into()),
        ),
        (
            r#"{"ok":{},"state":"s"}"#,
            "ok",
            Answer::Ok(BTreeMap::new()),
        ),
    ] {
        let state = "s".to_string();
        let response = Response { answer, state };
        assert_eq!(Response::from_json(json).as_ref(), Ok(&response));
        assert_eq!(
            Response::from_lines(line, "state s").as_ref(),
            Ok(&response)
        );
        assert_eq!(response.answer_text(), line);
    }
    for json in [
        r#"{"ok":{},"err":"E","state":"s"}"#,
        r#"{"ok":{},"state":"s","more":1}"#,
        r#"{"ok":{"a":[1]},"state":"s"}"#,
        r#"{"ok":{}}"#,
        "[1]",
        "ok",
    ] {
        assert!(Response::from_json(json).is_err(), "{json}");
    }
    for (result, state) in [("ok x", "state s"), ("maybe so", "state s"), ("ok", "s")] {
        assert!(Response::from_lines(result, state).is_err(), "{result}");
    }
    let two = wire::host_responses("ok\nstate a\nerr E\nstate b\n").expect("two responses");
    assert_eq!(
        two.iter().map(|r| r.state.as_str()).collect::<Vec<_>>(),
        ["a", "b"]
    );
    assert!(wire::host_responses("ok\nstate a\nok\n").is_err());
}

/// A response of `answer`, `ok` for none, and of the state `state`.
fn response(answer: Option<Answer>, state: &str) -> Response {
    let answer = answer.unwrap_or(Answer::Ok(BTreeMap::new()));
    Response {
        answer,
        state: state.into(),
    }
}

/// A random sequence of `seed` with the requests of `ops`.
fn sequence(seed: u64, ops: &[&str]) -> Sequence {
    let requests = Vec::from_iter(ops.iter().map(Request::new));
    Sequence {
        seed,
        fill: false,
        requests,
        spec: Vec::new(),
        aimed: 0,
    }
}

#[test]
fn the_comparison_finds_the_first_difference_of_each_sequence_and_judges_it() {
    let ops = [
        "seq seed=1",
        "WriteSet::stage key=kernel",
        "WriteSet::discard",
    ];
    let sequences = [sequence(1, &ops), sequence(2, &ops)];
    let spec = Vec::from_iter(["s", "a b", "s", "s", "a b", "s"].map(|s| response(None, s)));
    let seed = Source::Seed(1);
    assert!(differences(&sequences, &spec, &spec, &seed).is_empty());
    let mut host = spec.clone();
    host[1].state = "a c".into();
    host.truncate(4);
    let found = differences(&sequences, &spec, &host, &seed);
    let at = |seed, host: Option<&Response>| {
        let (spec, host) = (Some(spec[1].clone()), host.cloned());
        Difference {
            seed,
            step: 1,
            request: Request::new(ops[1]),
            spec,
            host,
            repeat: format!("cargo xtask formal drt --seed {seed} --sequences 1 --repeat"),
        }
    };
    assert_eq!(found, [at(1, Some(&host[1])), at(2, None)]);
    let text = found[0].text();
    assert!(text.contains("seed 1 step 1 `op WriteSet::stage key=kernel`: spec ok, host ok"));
    assert!(text.contains(", in state spec b host c;"), "{text}");
    assert!(text.ends_with("repeat with cargo xtask formal drt --seed 1 --sequences 1 --repeat"));
    assert!(found[1].text().contains("host no response"));
    // The negatives show at their entries, with the expected responses.
    let [resolve, stage] = &NEGATIVES;
    let stale = Some(Answer::Err("StaleReference".into()));
    let shown = |op: &str, spec: Response, host: Response| Difference {
        seed: 3,
        step: 2,
        request: Request::new(op),
        spec: Some(spec),
        host: Some(host),
        repeat: String::new(),
    };
    let taken = shown(
        "ObjectTable::resolve",
        response(stale.clone(), "s"),
        response(None, "s"),
    );
    let copied = shown(
        "WriteSet::stage",
        response(None, "ws=a"),
        response(None, "ws=b"),
    );
    assert!(resolve.judge(std::slice::from_ref(&taken), 2).1);
    assert!(stage.judge(std::slice::from_ref(&copied), 2).1);
    let (line, detected) = resolve.judge(&[taken.clone(), copied.clone()], 2);
    assert!(
        !detected
            && line.starts_with(
                "negative resolve-ignores-generation, host is the mutant: NOT detected as expected"
            )
    );
    let (line, detected) = stage.judge(&[], 2);
    assert_eq!(
        (line.as_str(), detected),
        (
            "negative stage-frame, spec is the mutant: NOT detected in 2 sequences",
            false
        )
    );
    // The summary passes with every entry called, each that can be refused
    // with ok and err, both negatives and no difference.
    let mut all = sequence(0, &["seq seed=0"]);
    all.spec.push(response(None, "s"));
    for (name, errors) in ENTRIES {
        let refused = !errors.is_empty();
        all.requests.extend(
            [Request::new(name), Request::new(name)]
                .into_iter()
                .take(1 + usize::from(refused)),
        );
        all.spec.extend(
            [None, stale.clone()]
                .into_iter()
                .take(1 + usize::from(refused))
                .map(|a| response(a, "s")),
        );
    }
    let all = [all];
    let mut compared = Compared {
        source: Source::Seed(0),
        repeat: false,
        sequences: &all,
        sha256: "00".into(),
        positive: Vec::new(),
        negatives: [vec![taken], vec![copied]],
    };
    assert_eq!(compared.calls(false)[0], [2, 1, 1]);
    let (lines, passed, receipt) = compared.summary();
    let last = "drt: 19/19 entries called, 14/14 rejecting entries with ok and err, 2/2 negatives detected, 0 differences";
    assert_eq!(
        (lines.last().map(String::as_str), passed),
        (Some(last), true)
    );
    let first = "drt: seed 0, 1 sequences (0 fill, 1 random of at most 33 steps), 33 steps, 33 entry calls, aimed illegal 0 of 33 steps of random sequences of 1 to 64 (0.0%), answered err 14 of 33 entry calls of random sequences (42.4%), requests sha256 00";
    assert_eq!(lines[0], first);
    // The receipt holds the counts that decide.
    let keys = "random most_steps called rejecting negatives differences".split(' ');
    let counts = Vec::from_iter(keys.map(|key| receipt[key].as_u64().unwrap_or(99)));
    assert!(counts == [1, 33, 19, 14, 2, 0] && receipt["source"] == "seed 0");
    // A replay reports no aimed share; a repeat judges the differences
    // alone and prints no negative.
    compared.source = Source::Replay("c.txt".into());
    let replayed = compared.summary().0;
    assert!(replayed[0].starts_with("drt: replay c.txt, 1 sequences (0 fill, 1 random of at most 33 steps), 33 steps, 33 entry calls, answered err 14"));
    (compared.repeat, compared.negatives) = (true, [Vec::new(), Vec::new()]);
    let (lines, passed, _) = compared.summary();
    assert!(passed && !lines.iter().any(|line| line.starts_with("negative ")));
    compared.positive = found;
    let (lines, passed, _) = compared.summary();
    assert!(
        !passed
            && lines
                .iter()
                .filter(|line| line.starts_with("DIFFERENCE "))
                .count()
                == 2
    );
    compared.repeat = false;
    let filled = [Sequence {
        fill: true,
        ..all[0].clone()
    }];
    compared.sequences = &filled;
    assert!(compared.summary().0[0].contains("answered err 0 of 0 entry calls"));
    compared.sequences = &all[..0];
    assert!(!compared.summary().1);
}

#[test]
fn the_mutants_change_their_files_once() {
    assert_eq!(patched("a b a", "b", "c"), Ok("a c a".to_string()));
    assert!(patched("a b a", "a", "c").is_err() && patched("a", "b", "c").is_err());
    let root = crate::common::repo::root();
    let registry =
        registry::parse(&base::read(&root.join(Layout::PRODUCTION.registry)).expect("read"));
    let registry = registry.expect("the target registry");
    let mutants = registry.targets.iter().flat_map(|target| &target.mutants);
    let found = Vec::from_iter(mutants.filter(|mutant| mutant.name == MUTANT));
    let [mutant] = found[..] else {
        panic!("not one mutant {MUTANT}")
    };
    let table = base::read(&root.join(Layout::PRODUCTION.kernel).join(&mutant.file));
    assert!(patched(&table.expect("the table"), &mutant.find, &mutant.replace).is_ok());
    let (file, find, replace) = SPEC;
    let stage = base::read(&root.join(Layout::PRODUCTION.project).join(file));
    assert!(patched(&stage.expect("the specification"), find, replace).is_ok());
    // The copy of a tree leaves out the entries named, and no copy
    // overwrites a tree.
    let scratch = Scratch::new("drt-copy");
    for name in ["from/a", "from/target/b", "from/d/target"] {
        scratch.write(name, name);
    }
    let to = scratch.0.join("to");
    copy_tree(&scratch.0.join("from"), &to, &["target"]).expect("a copy");
    assert_eq!(
        fs::read_to_string(to.join("d/target")).ok().as_deref(),
        Some("from/d/target")
    );
    assert!(to.join("a").exists() && !to.join("target").exists());
    assert!(copy_tree(&scratch.0.join("from"), &to, &[]).is_err());
}

/// A command of `/bin/sh` that runs `script`.
fn sh(script: &str) -> Command {
    let mut command = Command::new("/bin/sh");
    command.args(["-c", script]);
    command
}

#[test]
fn the_driver_answers_line_by_line_and_must_end_cleanly() {
    let scratch = Scratch::new("drt-driver");
    let log = |name: &str| scratch.0.join(name);
    let echo = r#"while read line; do printf '{"ok":{"n":1},"state":"ws="}\n'; done"#;
    let mut driver = Driver::start(sh(echo), &log("echo")).expect("a driver");
    for _ in 0..2 {
        let response = driver
            .ask(&Request::new("WriteSet::discard"))
            .expect("a response");
        assert_eq!(
            (response.field("n"), response.state.as_str()),
            (Some("1"), "ws=")
        );
    }
    assert!(driver.finish().is_ok_and(|spent| spent > Duration::ZERO));
    let mut driver = Driver::start(sh("read line; exit 0"), &log("ends")).expect("a driver");
    let error = driver
        .ask(&Request::new("WriteSet::discard"))
        .expect_err("no response");
    assert!(
        error.contains("the driver of the specification ended at"),
        "{error}"
    );
    for (script, name) in [
        (format!("echo oops >&2; {echo}"), "speaks"),
        ("read line; exit 3".into(), "fails"),
    ] {
        let driver = Driver::start(sh(&script), &log(name)).expect("a driver");
        assert!(
            driver
                .finish()
                .expect_err("not clean")
                .contains("its standard error is in")
        );
    }
}

#[test]
fn the_host_side_answers_through_its_two_variables() {
    let scratch = Scratch::new("drt-host");
    let script = format!(
        "#!/bin/sh\n[ \"$*\" = \"--exact --ignored --nocapture {TEST}\" ] || exit 9\n\
         while read line; do printf 'ok\\nstate %s\\n' \"$line\"; done < \"${INPUT}\" > \"${OUTPUT}\"\n\
         echo '{REPLAYED}; 0 ignored'\n"
    );
    scratch.write("test", &script);
    scratch.write("requests", "seq 0\nop WriteSet::discard\n");
    let program = scratch.0.join("test");
    fs::set_permissions(&program, fs::Permissions::from_mode(0o755)).expect("executable");
    let [input, output, log] = ["requests", "responses", "log"].map(|name| scratch.0.join(name));
    let (responses, passed) = host_side(&program, &input, &output, &log).expect("ran");
    assert!(passed);
    assert_eq!(
        responses
            .iter()
            .map(|r| r.state.as_str())
            .collect::<Vec<_>>(),
        ["seq 0", "op WriteSet::discard"]
    );
    scratch.write("test", "#!/bin/sh\nexit 1\n");
    let (responses, passed) = host_side(&program, &input, &output, &log).expect("ran");
    assert!(!passed && responses.len() == 2);
}

#[test]
fn the_container_runs_xtask_on_the_executables_below_the_root() {
    let root = Path::new("/r");
    let programs = ["/r/xtask", "/r/a b/kernel", "/r/m"].map(Path::new);
    let mut drt = Options::default();
    (drt.seed, drt.sequences) = (3, 4);
    let args = container(root, "image@sha256:0", "krepi-drt-7", "1:2", programs, &drt);
    let args = args.expect("the arguments");
    let expected = format!(
        "run --rm --name krepi-drt-7 {GATE_FLAGS} --user 1:2 --volume /r:/r --workdir /r \
         image@sha256:0 /r/xtask formal drt --kernel /r/a b/kernel --mutant /r/m --seed 3 \
         --sequences 4"
    );
    assert_eq!(args.join(" "), expected);
    assert!(args.contains(&"/r/a b/kernel".to_string()));
    // A replay passes its corpus instead of the seeds, and a repeat and a
    // receipt pass on.
    (drt.replay, drt.repeat, drt.receipt) = (Some("c d.txt".into()), true, Some("r.json".into()));
    let args = container(root, "image", "name", "1:2", programs, &drt).expect("arguments");
    let tail = "--mutant /r/m --replay c d.txt --repeat --receipt r.json";
    assert!(args.join(" ").ends_with(tail) && args.contains(&"c d.txt".into()));
    let outside = ["/r/xtask", "/elsewhere/kernel", "/r/m"].map(Path::new);
    assert!(container(root, "image", "name", "1:2", outside, &drt).is_err());
    let messages = [
        r#"{"reason":"compiler-artifact","profile":{"test":false},"executable":null}"#,
        r#"{"reason":"compiler-artifact","profile":{"test":true},"executable":"/r/t"}"#,
        "Compiling",
        r#"{"reason":"build-finished","success":true}"#,
    ];
    assert_eq!(executables(&messages.join("\n")), [PathBuf::from("/r/t")]);
}

#[test]
fn the_command_line_has_its_defaults_and_its_pairs() {
    let read = |args: &[&str]| cli("about").try_get_matches_from([&["drt"][..], args].concat());
    let matches = read(&[]).expect("the defaults");
    let number = |name| matches.get_one::<u64>(name).copied();
    assert_eq!((number("seed"), number("sequences")), (Some(0), Some(200)));
    assert!(!matches.get_flag("image") && matches.get_one::<PathBuf>("kernel").is_none());
    let matches = read(&[
        "--seed",
        "7",
        "--sequences",
        "1",
        "--kernel",
        "k",
        "--mutant",
        "m",
    ]);
    let matches = matches.expect("a command line");
    assert_eq!(
        matches.get_one::<PathBuf>("mutant"),
        Some(&PathBuf::from("m"))
    );
    assert!(!matches.get_flag("repeat") && matches.get_one::<String>("replay").is_none());
    assert!(read(&["--build-corpus", "c", "--seed", "1", "--sequences", "9"]).is_ok());
    for args in [
        &["--image", "--kernel", "k", "--mutant", "m"][..],
        &["--mutant", "m"],
        &["--seed", "-1"],
        &["--sequences", "x"],
        &["--replay", "c", "--seed", "1"],
        &["--build-corpus", "c", "--image"],
        &["--build-corpus", "c", "--repeat"],
    ] {
        assert_eq!(
            read(args).expect_err("a usage error").exit_code(),
            2,
            "{args:?}"
        );
    }
}

#[test]
fn the_sizes_and_owners_are_the_constants_of_the_core() {
    let path = crate::common::repo::root().join("kernel/src/objects.rs");
    let source = base::read(&path).expect("the objects module");
    // Each `const NAME: TYPE = VALUE;` of the module, its value if a literal.
    let constants = BTreeMap::from_iter(source.lines().filter_map(|line| {
        let line = line
            .trim_start_matches("pub(crate) ")
            .trim_start_matches("pub ");
        let (name, rest) = line.strip_prefix("const ")?.split_once(": ")?;
        let (kind, value) = rest.strip_suffix(';')?.split_once(" = ")?;
        let digits = value.replace('_', "");
        let value = match digits.strip_prefix("0x") {
            Some(hex) => u64::from_str_radix(hex, 16).ok(),
            None => digits.parse().ok(),
        };
        Some((name, (kind, value)))
    }));
    // The `u64` sizes and owners of the core are those of the copy, both ways.
    let copied = |name: &str| name.starts_with("OWNER_") || name.ends_with("_BYTES");
    let core = constants
        .iter()
        .filter(|(name, (kind, _))| *kind == "u64" && (copied(name) || **name == "PAGE_SIZE"));
    let core = BTreeMap::from_iter(core.map(|(name, (_, value))| (*name, *value)));
    let copy = SIZES
        .into_iter()
        .chain(OWNERS)
        .map(|(name, value)| (name, Some(value)));
    assert_eq!(core, BTreeMap::from_iter(copy));
    let capacity = constants.get("WRITE_SET_CAPACITY");
    assert_eq!(capacity, Some(&("usize", Some(W as u64))));
}

/// The sequence of the first entry of the corpus `text` that the stand-in
/// answers.
fn answered(text: &str) -> Sequence {
    let (entries, mut stand) = (corpus::read(text).expect("the entries"), Stand::default());
    let first = entries.into_iter().next().expect("an entry");
    corpus::answered(first, &mut |r| stand.answer(r)).expect("the answers")
}

/// The lines of the requests of `sequence`.
fn lines(sequence: &Sequence) -> Vec<String> {
    Vec::from_iter(sequence.requests.iter().map(Request::line))
}

/// The responses of a host side that answers each request of `op` of `all`
/// otherwise than the specification.
fn otherwise(all: &[Sequence], op: &str) -> Vec<Response> {
    let mut host = Vec::from_iter(all.iter().flat_map(|s| s.spec.clone()));
    let requests = all.iter().flat_map(|s| &s.requests);
    for (request, response) in requests.zip(&mut host) {
        response.state += if request.op == op { " x" } else { "" };
    }
    host
}

#[test]
fn a_corpus_reads_its_entries_and_cuts_them_to_the_steps_of_a_feature() {
    let entry = "seq 9\nop record\nop QuotaRecord::usage record=h0\n";
    let entries = corpus::read(&format!("# The corpus.\n\n# ok it\n{entry}"));
    assert_eq!(entries.expect("the entries")[0].comments, ["ok it"]);
    let sequence = answered(entry);
    assert_eq!(lines(&sequence).join("\n") + "\n", entry);
    for wrong in ["op record", "seq nine", "record", "seq 9\n op record"] {
        assert!(corpus::read(wrong).is_err(), "{wrong}");
    }
    let capacities = format!("capacities={CAPACITIES}");
    let unvalidated = format!("seq 9\nop Capacities::allocations {capacities}");
    let lost = "# ok WriteSet::discard: seed 9\nseq 9\nop record";
    for wrong in [&unvalidated[..], lost] {
        let entry = corpus::read(wrong).expect("an entry").remove(0);
        assert!(corpus::answered(entry, &mut |r| Stand::default().answer(r)).is_err());
    }
    let original = answered(&format!(
        "seq 9\nop record\nop record\n\
         op QuotaRecord::charge record=h0 item=loaded_pages n=1 class=ordinary\n\
         op objects::validate_capacities\nop record\nop Capacities::allocations {capacities}\n\
         op QuotaRecord::split parent=h1 child=h2 item=committed_pages share=1\n\
         op ObjectTable::new {capacities} first=1 storage=1/1/1/1/1\n\
         op WriteSet::stage key=counts:process"
    ));
    let mut stand = Stand::default();
    let mut ask = |request: &Request| stand.answer(request);
    // The charge of the handle of a step left out goes, and the handles
    // that the steps give are numbered from 0 again.
    let made = corpus::render(&original, &[2, 3, 5, 7], &mut ask).expect("the answers");
    let (steps, made) = made.expect("a candidate");
    let split = "op QuotaRecord::split parent=h0 child=h1 item=committed_pages share=1";
    assert_eq!(steps, [2, 5, 7]);
    assert_eq!(lines(&made), ["seq 9", "op record", "op record", split]);
    // Allocations of capacities that no validation gave, and a step that
    // the driver does not run, make no candidate.
    for (kept, valid) in [(&[6][..], false), (&[4, 6], true), (&[9], false)] {
        let made = corpus::render(&original, kept, &mut ask).expect("the answers");
        assert_eq!(made.is_some(), valid, "{kept:?}");
    }
    // Each feature keeps the steps that it needs, the first difference at
    // the split too, with a host side that answers each split otherwise.
    let mut sides = |side: usize, sequence: &Sequence| {
        assert_eq!(side, 1);
        Ok(otherwise(slice::from_ref(sequence), "QuotaRecord::split"))
    };
    let (split, all) = (lines(&made)[1..].to_vec(), lines(&original));
    let validated = [all[4].clone(), all[6].clone()];
    for (feature, expected) in [
        (Feature::Answer("QuotaRecord::split", None), &split[..]),
        (Feature::Difference(0, "QuotaRecord::split".into()), &split),
        (Feature::Answer("WriteSet::stage", None), &all[8..]),
        (Feature::Answer("Capacities::allocations", None), &validated),
    ] {
        let minimized = corpus::minimize(&original, &feature, &mut ask, &mut sides);
        let minimized = minimized.expect("the answers");
        assert_eq!(lines(&minimized)[1..], *expected, "{}", feature.name());
    }
}

#[test]
fn a_corpus_has_an_entry_of_each_feature_that_a_sequence_has() {
    let names = Vec::from_iter(Feature::all().iter().map(Feature::name));
    let count = |kind| names.iter().filter(|name| name.starts_with(kind)).count();
    assert_eq!(["ok ", "err ", "negative "].map(count), [19, 20, 2]);
    let first = "err objects::validate_capacities InvalidConfiguration";
    assert_eq!([&names[1], &names[40]], [first, "negative stage-frame"]);
    // The corpus of sequences of the stand-in keeps an entry of each answer
    // that they have, the same each time.
    let random = Vec::from_iter((0..200).map(made));
    let compared = Compared {
        source: Source::Seed(0),
        repeat: false,
        sequences: &random,
        sha256: String::new(),
        positive: Vec::new(),
        negatives: [Vec::new(), Vec::new()],
    };
    let build = || {
        let mut stand = Stand::default();
        let mut sides = |_: usize, _: &Sequence| Err("no other side".to_string());
        corpus::build(&compared, "it", &mut |r| stand.answer(r), &mut sides).expect("a corpus")
    };
    let (text, missing) = build();
    assert_eq!((text.clone(), missing.clone()), build());
    let label = |(request, response): (&Request, &Response)| match &response.answer {
        Answer::Err(error) => format!("err {} {error}", request.op),
        _ => format!("ok {}", request.op),
    };
    let pairs = random.iter().flat_map(|s| s.requests.iter().zip(&s.spec));
    let had = BTreeSet::from_iter(pairs.map(label));
    let (kept, left): (Vec<_>, Vec<_>) = names.iter().partition(|name| had.contains(*name));
    assert_eq!(Vec::from_iter(&missing), left);
    let entries = corpus::read(&text).expect("the entries");
    assert_eq!(entries.len(), kept.len());
    for (entry, name) in entries.into_iter().zip(kept) {
        // The step of the feature is the last, with its answer.
        let (header, steps) = (&entry.comments[0], entry.requests.len() - 1);
        let seed = entry.requests[0].arg("seed").unwrap_or_default();
        let expected = format!("{name}: seed {seed}, {steps} of ");
        assert!(header.starts_with(&expected), "{header}");
        let mut stand = Stand::default();
        let answers = Vec::from_iter(entry.requests.iter().map(|r| stand.answer(r)));
        let ok = matches!(&answers[steps], Ok(r) if matches!(r.answer, Answer::Ok(_)));
        let op = entry.requests[steps].op.as_str();
        assert_eq!(name.split(' ').nth(1), Some(op), "{header}");
        assert_eq!(ok, name.starts_with("ok "), "{header}");
    }
    // The corpus of the repository keeps each feature in short entries.
    let path = crate::common::repo::root().join("verification/drt/objects/corpus.txt");
    let entries = corpus::read(&fs::read_to_string(path).expect("the corpus")).expect("entries");
    let (mut names, mut long) = (BTreeSet::new(), 0);
    for entry in &entries {
        // `<feature>: [the fill sequence of ]seed <s>, <k> of <n> steps`
        let header = entry.comments.last().expect("a header");
        let (name, rest) = header.split_once(": ").expect("a feature");
        let (steps, fill) = (entry.requests.len() - 1, "the fill sequence of ");
        let seed = entry.requests[0].arg("seed").unwrap_or_default();
        let cut = format!("seed {seed}, {steps} of ");
        assert!(rest.trim_start_matches(fill).starts_with(&cut), "{header}");
        assert!(steps <= STEPS as usize || rest.starts_with(fill) && steps == W + 2);
        long += usize::from(steps > STEPS as usize);
        names.insert(name.to_string());
    }
    assert!(entries.len() <= 200 && long <= 2);
    assert!(names.iter().any(|name| name.starts_with("difference ")));
    let all = BTreeSet::from_iter(Feature::all().iter().map(Feature::name));
    assert!(names.is_superset(&all), "{:?}", all.difference(&names));
}

/// The first differences of the sequences of `options`, from its seeds or
/// from the first entry of its corpus below `root`, that the stand-in
/// answers, from a host side that answers each occupation otherwise.
fn repeated(root: &Path, options: &Options) -> Vec<Difference> {
    let (sequences, source) = match &options.replay {
        Some(file) => {
            let text = fs::read_to_string(root.join(file)).expect("the corpus");
            (vec![answered(&text)], Source::Replay(file.clone()))
        }
        None => {
            let seeds = options.seed..options.seed + options.sequences;
            (Vec::from_iter(seeds.map(made)), Source::Seed(options.seed))
        }
    };
    let spec = Vec::from_iter(sequences.iter().flat_map(|sequence| sequence.spec.clone()));
    let host = otherwise(&sequences, "ObjectTable::occupy");
    differences(&sequences, &spec, &host, &source)
}

#[test]
fn a_difference_repeats_with_the_command_that_it_prints() {
    let scratch = Scratch::new("drt-repeat");
    let parse = |args: &[&str]| Options::of(&cli("about").get_matches_from(args));
    let printed = |d: &Difference| {
        let words = Vec::from_iter(d.repeat.split(' '));
        assert_eq!(words[..4], ["cargo", "xtask", "formal", "drt"]);
        parse(&words[3..])
    };
    let found = repeated(
        &scratch.0,
        &parse(&["drt", "--seed", "40", "--sequences", "20"]),
    );
    // A difference of a sequence after the first.
    let d = &found[1];
    let run = printed(d);
    assert!(run.repeat && (run.seed, run.sequences) == (d.seed, 1));
    assert_eq!(repeated(&scratch.0, &run), slice::from_ref(d));
    // From a corpus of its sequence, the command replays the corpus.
    scratch.write("c.txt", &lines(&made(d.seed)).join("\n"));
    let found = repeated(&scratch.0, &parse(&["drt", "--replay", "c.txt"]));
    let run = printed(&found[0]);
    assert!(run.repeat && run.replay.as_deref() == Some("c.txt"));
    assert_eq!(repeated(&scratch.0, &run), found);
    let mut first = found[0].clone();
    first.repeat.clone_from(&d.repeat);
    assert_eq!(first, *d);
}
