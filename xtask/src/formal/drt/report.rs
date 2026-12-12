//! The comparison of the differential random tests: the first step of each
//! sequence at which two sides differ, the calls of each entry, the two
//! negatives and the summary, as `docs/formal-verification.md` (Comparison
//! and negatives) gives them.
//!
//! The generator follows the specification, so a sequence is compared up to
//! its first difference only: after it, the requests are those of the
//! world of the specification.

use super::generate::{STEPS, Sequence};
use super::wire::{Answer, Request, Response};

/// The 19 entries in the order of the entry table of the contract, each
/// with whether the contract refuses some call of it with an error.
pub const ENTRIES: [(&str, bool); 19] = [
    ("objects::validate_capacities", true),
    ("Capacities::allocations", false),
    ("Capacities::root_limits", false),
    ("ObjectTable::new", true),
    ("ObjectTable::resolve", true),
    ("ObjectTable::choose", true),
    ("ObjectTable::occupy", true),
    ("ObjectTable::release", true),
    ("QuotaRecord::check", true),
    ("QuotaRecord::charge", true),
    ("QuotaRecord::credit", true),
    ("QuotaRecord::split", true),
    ("QuotaRecord::merge", true),
    ("QuotaRecord::start_root", true),
    ("WriteSet::stage", true),
    ("WriteSet::commit", true),
    ("WriteSet::discard", false),
    ("ObjectTable::counts", false),
    ("QuotaRecord::usage", false),
];

/// The first step of a sequence at which the specification side and the
/// host side differ, with their responses; a side that ended has none.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Difference {
    pub seed: u64,
    /// The step, 0 being `seq`.
    pub step: usize,
    pub request: Request,
    pub spec: Option<Response>,
    pub host: Option<Response>,
}

impl Difference {
    /// The difference in one line, with the command that repeats its
    /// sequence.
    pub fn text(&self) -> String {
        let answer = |response: &Option<Response>| response.as_ref().map(Response::answer_text);
        let [spec, host] = [&self.spec, &self.host].map(answer);
        let states = match (&self.spec, &self.host) {
            (Some(spec), Some(host)) => states(&spec.state, &host.state),
            _ => String::new(),
        };
        let bad = |text: &Option<String>| text.as_ref().is_some_and(|t| t.starts_with("bad "));
        let harness = ["", " (one side is bad: a harness error is suspected)"];
        let harness = harness[usize::from(bad(&spec) || bad(&host))];
        let [spec, host] = [spec, host].map(|text| text.unwrap_or("no response".into()));
        let (seed, step, line) = (self.seed, self.step, self.request.line());
        format!(
            "seed {seed} step {step} `{line}`: spec {spec}, host {host}{states}{harness}; \
             repeat with cargo xtask formal drt --seed {seed} --sequences 1"
        )
    }
}

/// `, the same state`, or the segments of the canonical texts `spec` and
/// `host` that differ.
fn states(spec: &str, host: &str) -> String {
    if spec == host {
        return ", the same state".to_string();
    }
    let [spec, host] = [spec, host].map(|text| Vec::from_iter(text.split(' ')));
    let differ = (0..spec.len().max(host.len())).filter(|at| spec.get(*at) != host.get(*at));
    let segment =
        |side: &Vec<&str>, at: usize| side.get(at).map_or("none".to_string(), |s| s.to_string());
    let shown =
        differ.map(|at| format!(" spec {} host {}", segment(&spec, at), segment(&host, at)));
    format!(", in state{}", shown.collect::<Vec<_>>().join(","))
}

/// The first difference of each sequence of `sequences` between `spec` and
/// `host`, the responses to all their requests in order.
pub fn differences(
    sequences: &[Sequence],
    spec: &[Response],
    host: &[Response],
) -> Vec<Difference> {
    let mut at = 0;
    let mut found = Vec::new();
    for sequence in sequences {
        let steps = sequence.requests.len();
        if let Some(step) = (0..steps).find(|step| spec.get(at + step) != host.get(at + step)) {
            found.push(Difference {
                seed: sequence.seed,
                step,
                request: sequence.requests[step].clone(),
                spec: spec.get(at + step).cloned(),
                host: host.get(at + step).cloned(),
            });
        }
        at += steps;
    }
    found
}

/// A negative: its name, the side that is the mutant and the entry at whose
/// step it shows, and whether a difference of the responses of the
/// specification and the host side there shows it.
pub struct Negative([&'static str; 3], fn(&Response, &Response) -> bool);

/// The implementation mutant: the host side takes a reference of a slot
/// allocated with another generation that the specification refuses.
fn stale_taken(spec: &Response, host: &Response) -> bool {
    matches!(&spec.answer, Answer::Err(error) if error == "StaleReference")
        && matches!(host.answer, Answer::Ok(_))
}

/// The specification mutant: both sides stage the key, with other copies.
fn other_copy(spec: &Response, host: &Response) -> bool {
    matches!((&spec.answer, &host.answer), (Answer::Ok(_), Answer::Ok(_)))
        && spec.state != host.state
}

/// The two negatives: the implementation mutant against the specification,
/// and the specification mutant against the host side.
pub const NEGATIVES: [Negative; 2] = [
    Negative([super::MUTANT, "host", "ObjectTable::resolve"], stale_taken),
    Negative(["stage-frame", "spec", "WriteSet::stage"], other_copy),
];

impl Negative {
    /// The line of the negative with the first differences `found` in
    /// `sequences` sequences, and whether it was detected: some, and each
    /// at a step of its entry that shows it.
    pub fn judge(&self, found: &[Difference], sequences: usize) -> (String, bool) {
        let Negative([name, side, op], shows) = self;
        let shown = |d: &&Difference| {
            let both = d.spec.as_ref().zip(d.host.as_ref());
            d.request.op == *op && both.is_some_and(|(spec, host)| shows(spec, host))
        };
        let (text, detected) = match (found.iter().find(|d| !shown(d)), found.first()) {
            (Some(other), _) => (format!("NOT detected as expected: {}", other.text()), false),
            (None, None) => (format!("NOT detected in {sequences} sequences"), false),
            (None, Some(first)) => {
                let count = found.len();
                (
                    format!(
                        "detected in {count} of {sequences} sequences, first {}",
                        first.text()
                    ),
                    true,
                )
            }
        };
        let line = format!("negative {name}, {side} is the mutant: {text}");
        (line, detected)
    }
}

/// What a run compared: the sequences from `seed`, the SHA-256 of the file
/// of their requests, the first differences of the host side from the
/// specification and those of the two negatives in the order of
/// [`NEGATIVES`].
pub struct Compared<'a> {
    pub seed: u64,
    pub sequences: &'a [Sequence],
    pub sha256: String,
    pub positive: Vec<Difference>,
    pub negatives: [Vec<Difference>; 2],
}

/// `part` of `whole` in percent.
fn percent(part: usize, whole: usize) -> f64 {
    100.0 * part as f64 / whole.max(1) as f64
}

impl Compared<'_> {
    /// The calls of each entry of [`ENTRIES`] as the specification answered
    /// them, in the random sequences only if `random`: calls, `ok` and `err`.
    pub fn calls(&self, random: bool) -> [[usize; 3]; 19] {
        let mut calls = [[0; 3]; 19];
        for sequence in self.sequences.iter().filter(|s| !(random && s.fill)) {
            for (request, response) in sequence.requests.iter().zip(&sequence.spec) {
                if let Some(at) = ENTRIES.iter().position(|(name, _)| *name == request.op) {
                    let outcome = match response.answer {
                        Answer::Ok(_) => 1,
                        Answer::Err(_) => 2,
                        Answer::Bad(_) => 0,
                    };
                    calls[at][0] += 1;
                    calls[at][outcome] += usize::from(outcome > 0);
                }
            }
        }
        calls
    }

    /// The lines of the summary and whether the run passed: no difference,
    /// each entry called, each entry that can be refused with `ok` and with
    /// `err`, and both negatives detected.
    pub fn summary(&self) -> (Vec<String>, bool) {
        let (sequences, calls) = (self.sequences, self.calls(false));
        let fill = sequences.iter().filter(|sequence| sequence.fill).count();
        let steps = sequences
            .iter()
            .map(|s| s.requests.len() - 1)
            .sum::<usize>();
        let random = sequences.iter().filter(|sequence| !sequence.fill);
        let (aimed, random) =
            random.fold((0, 0), |(a, r), s| (a + s.aimed, r + s.requests.len() - 1));
        let entries = calls.iter().map(|[calls, ..]| calls).sum::<usize>();
        let [made, errors] =
            (self.calls(true).iter()).fold([0, 0], |[m, e], [calls, _, err]| [m + calls, e + err]);
        let mut lines = vec![format!(
            "drt: seed {}, {} sequences ({fill} fill), {steps} steps, {entries} entry calls, aimed illegal {aimed} of {random} steps of random sequences of 1 to {STEPS} ({:.1}%), answered err {errors} of {made} entry calls of random sequences ({:.1}%), requests sha256 {}",
            self.seed,
            sequences.len(),
            percent(aimed, random),
            percent(errors, made),
            self.sha256,
        )];
        for ((name, _), [calls, ok, err]) in ENTRIES.iter().zip(calls) {
            lines.push(format!("entry {name}: {calls} calls, {ok} ok, {err} err"));
        }
        let called = calls.iter().filter(|[calls, ..]| *calls > 0).count();
        let rejecting = ENTRIES
            .iter()
            .zip(calls)
            .filter(|((_, refused), _)| *refused);
        let rejecting = Vec::from_iter(rejecting.map(|(_, [_, ok, err])| ok > 0 && err > 0));
        let both = rejecting.iter().filter(|both| **both).count();
        let mut detected = 0;
        for (negative, found) in NEGATIVES.iter().zip(&self.negatives) {
            let (line, shown) = negative.judge(found, sequences.len());
            lines.push(line);
            detected += usize::from(shown);
        }
        let positive = self.positive.iter().map(Difference::text);
        lines.extend(positive.map(|text| format!("DIFFERENCE {text}")));
        let differences = self.positive.len();
        lines.push(format!(
            "drt: {called}/19 entries called, {both}/{} rejecting entries with ok and err, {detected}/2 negatives detected, {differences} differences",
            rejecting.len(),
        ));
        let passed = called == 19 && both == rejecting.len() && detected == 2 && differences == 0;
        (lines, passed)
    }
}
