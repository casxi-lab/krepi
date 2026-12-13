//! The corpus of the differential random tests of the object table, as
//! `docs/formal-verification.md` (Corpus) gives it: entries of comments,
//! `seq` and the seed of the sequence that each was cut from, and requests
//! in the line format of the host side. `--build-corpus` writes it: for each
//! feature, the first sequence that has it, cut while the feature holds.

use std::collections::BTreeMap;

use super::generate::{STEPS, Sequence};
use super::report::{Compared, ENTRIES, NEGATIVES, Source, differences};
use super::wire::{Answer, Request, Response};

/// An entry: the comments right before it and its requests, `seq` first.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub comments: Vec<String>,
    pub requests: Vec<Request>,
}

/// The entries of the corpus `text`: lines that start with `#` are
/// comments, a blank line ends those before it, and an entry is `seq` and a
/// seed, then lines of `op` and a request.
pub fn read(text: &str) -> Result<Vec<Entry>, String> {
    let (mut entries, mut comments) = (Vec::<Entry>::new(), Vec::new());
    for (at, line) in (1..).zip(text.lines()) {
        let wrong = || format!("line {at} of the corpus is not a line of an entry: {line}");
        match line.split_once(' ') {
            _ if line.is_empty() => comments.clear(),
            _ if line.starts_with('#') => comments.push(line.trim_start_matches('#').trim().into()),
            Some(("seq", seed)) if seed.parse::<u64>().is_ok() => entries.push(Entry {
                comments: std::mem::take(&mut comments),
                requests: vec![Request::new(format!("seq seed={seed}"))],
            }),
            Some(("op", request)) => {
                let entry = entries.last_mut().ok_or_else(wrong)?;
                entry.requests.push(Request::new(request));
            }
            _ => return Err(wrong()),
        }
    }
    Ok(entries)
}

/// The sequence of the requests of an entry answered by `ask`, the driver
/// of the specification; it fills the buffer if it has more than [`STEPS`]
/// steps. An entry whose `Capacities::*` takes capacities that no earlier
/// `validate_capacities` gave, or without the answer that its last comment
/// names, is wrong.
pub fn answered(entry: Entry, ask: &mut Ask) -> Result<Sequence, String> {
    let (mut spec, mut validated) = (Vec::<Response>::new(), Vec::new());
    for request in &entry.requests {
        let capacities = request.arg("capacities").unwrap_or_default();
        if request.op.starts_with("Capacities::") && !validated.iter().any(|c| c == capacities) {
            return Err(format!("{} takes capacities not validated", request.line()));
        }
        spec.push(ask(request)?);
        if request.op == ENTRIES[0].0 {
            validated.extend(spec[spec.len() - 1].field("capacities").map(String::from));
        }
    }
    let seed = entry.requests[0].arg("seed").unwrap_or_default();
    let sequence = Sequence {
        seed: seed.parse().unwrap_or_default(),
        fill: entry.requests.len() - 1 > STEPS as usize,
        requests: entry.requests,
        spec,
        aimed: 0,
    };
    let named = (entry.comments.last()).and_then(|c| Some(c.split_once(": ")?.0));
    let answers = (Feature::all().into_iter()).filter(|f| matches!(f, Feature::Answer(..)));
    let mut none = |_: usize, _: &Sequence| -> Result<Vec<Response>, String> { Ok(Vec::new()) };
    for feature in answers.filter(|f| named == Some(f.name().as_str())) {
        if !feature.holds(&sequence, &mut none)? {
            return Err(format!("seed {} lacks {}", sequence.seed, feature.name()));
        }
    }
    Ok(sequence)
}

/// What an entry keeps: an answer of the specification at an entry, `ok`
/// or an error, or a first difference at an entry between the two sides of
/// a comparison of [`SIDES`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Feature {
    Answer(&'static str, Option<&'static str>),
    Difference(usize, String),
}

/// The two sides of each comparison: the specification and the host side,
/// that and the implementation mutant, the specification mutant and the
/// host side, numbered as the second argument of `sides` of [`build`] and
/// 0 for the specification.
pub const SIDES: [[usize; 2]; 3] = [[0, 1], [0, 2], [3, 1]];

impl Feature {
    /// The 41 features that a corpus keeps: `ok` and each error of each
    /// entry of [`ENTRIES`], in their order, then the two negatives.
    pub fn all() -> Vec<Feature> {
        let answers = ENTRIES.iter().flat_map(|(op, errors)| {
            let outcomes = [None]
                .into_iter()
                .chain(errors.split_whitespace().map(Some));
            outcomes.map(|outcome| Feature::Answer(op, outcome))
        });
        let negatives = (1..)
            .zip(&NEGATIVES)
            .map(|(at, n)| Feature::Difference(at, n.0[2].into()));
        answers.chain(negatives).collect()
    }

    /// The name of the feature in the comment of its entry.
    pub fn name(&self) -> String {
        match self {
            Feature::Answer(op, None) => format!("ok {op}"),
            Feature::Answer(op, Some(error)) => format!("err {op} {error}"),
            Feature::Difference(0, op) => format!("difference {op}"),
            Feature::Difference(at, _) => format!("negative {}", NEGATIVES[at - 1].0[0]),
        }
    }

    /// Whether the first difference `d` of the comparison `at` shows it.
    fn shown(&self, at: usize, d: &super::report::Difference) -> bool {
        matches!(self, Feature::Difference(c, op) if *c == at && d.request.op == *op)
            && (at == 0 || NEGATIVES[at - 1].shows(d))
    }

    /// Whether `sequence` has it, with the responses of a side other than the
    /// specification from `sides`.
    fn holds(&self, sequence: &Sequence, sides: &mut Sides) -> Result<bool, String> {
        let at = match self {
            Feature::Answer(op, outcome) => {
                let answered = |response: &Response| match (&response.answer, outcome) {
                    (Answer::Ok(_), None) => true,
                    (Answer::Err(error), Some(outcome)) => error == outcome,
                    _ => false,
                };
                let mut pairs = sequence.requests.iter().zip(&sequence.spec);
                return Ok(pairs.any(|(request, response)| request.op == *op && answered(response)));
            }
            Feature::Difference(at, _) => at,
        };
        let [left, right] = SIDES[*at].map(|side| match side {
            0 => Ok(sequence.spec.clone()),
            side => sides(side, sequence),
        });
        let one = std::slice::from_ref(sequence);
        let found = differences(one, &left?, &right?, &Source::Seed(0));
        Ok(found.first().is_some_and(|d| self.shown(*at, d)))
    }
}

/// The driver of the specification.
pub type Ask<'a> = dyn FnMut(&Request) -> Result<Response, String> + 'a;

/// The responses of a side other than the specification, by its number in
/// [`SIDES`], to the requests of a sequence.
pub type Sides<'a> = dyn FnMut(usize, &Sequence) -> Result<Vec<Response>, String> + 'a;

/// Whether `value` names a handle, `h<n>`.
fn handle(value: &str) -> bool {
    let digits = value.strip_prefix('h').unwrap_or_default();
    !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit())
}

/// The steps of `original` in `kept`, after its `seq`, answered by `ask`,
/// each handle numbered as they give it and a step that names a handle
/// that none gave left out: the steps kept and the sequence, or none when
/// the specification does not run a request or `Capacities::*` takes
/// capacities that no `validate_capacities` before it gave.
pub fn render(
    original: &Sequence,
    kept: &[usize],
    ask: &mut Ask,
) -> Result<Option<(Vec<usize>, Sequence)>, String> {
    let (mut numbers, mut validated) = (BTreeMap::<String, String>::new(), Vec::new());
    let (mut made, mut steps) = (original.clone(), Vec::new());
    (made.requests, made.spec) = (Vec::new(), Vec::new());
    for at in [0].into_iter().chain(kept.iter().copied()) {
        let mut request = original.requests[at].clone();
        let mut gone = false;
        for (_, value) in request.args.iter_mut().filter(|(_, value)| handle(value)) {
            match numbers.get(value.as_str()) {
                Some(number) => value.clone_from(number),
                None => gone = true,
            }
        }
        if gone {
            continue;
        }
        let capacities = request.arg("capacities").unwrap_or_default();
        if request.op.starts_with("Capacities::") && !validated.iter().any(|c| c == capacities) {
            return Ok(None);
        }
        let response = ask(&request)?;
        if matches!(response.answer, Answer::Bad(_)) {
            return Ok(None);
        }
        let old = original.spec[at].field("handle");
        let handles = old.zip(response.field("handle"));
        numbers.extend(handles.map(|(old, new)| (old.to_string(), new.to_string())));
        if request.op == ENTRIES[0].0 {
            validated.extend(response.field("capacities").map(String::from));
        }
        steps.extend((at > 0).then_some(at));
        made.requests.push(request);
        made.spec.push(response);
    }
    made.fill = made.requests.len() - 1 > STEPS as usize;
    Ok(Some((steps, made)))
}

/// `original`, which has `feature`, with each step that can go without it
/// taken away, from the last to the first, again until none can go.
pub fn minimize(
    original: &Sequence,
    feature: &Feature,
    ask: &mut Ask,
    sides: &mut Sides,
) -> Result<Sequence, String> {
    let (mut kept, mut best) = (Vec::from_iter(1..original.requests.len()), original.clone());
    let mut changed = true;
    while std::mem::take(&mut changed) {
        for at in (0..kept.len()).rev() {
            let Some(step) = kept.get(at) else { continue };
            let fewer = Vec::from_iter(kept.iter().copied().filter(|kept| kept != step));
            if let Some((steps, made)) = render(original, &fewer, ask)?
                && feature.holds(&made, sides)?
            {
                (kept, best, changed) = (steps, made, true);
            }
        }
    }
    Ok(best)
}

/// The corpus of the run `compared`, which `command` makes, and the features
/// that none of its sequences has on its own: of each of [`Feature::all`]
/// and the first differences of the host side at each entry, the first
/// sequence that has it, minimized.
pub fn build(
    compared: &Compared,
    command: &str,
    ask: &mut Ask,
    sides: &mut Sides,
) -> Result<(String, Vec<String>), String> {
    let mut features = Feature::all();
    for d in &compared.positive {
        let feature = Feature::Difference(0, d.request.op.clone());
        if !features.contains(&feature) {
            features.push(feature);
        }
    }
    let mut text = format!(
        "# The corpus of the differential random tests of objects (docs/formal-verification.md,\n\
         # Corpus), which {command} writes.\n\
         # Each entry names what it keeps, the seed of the sequence that it was cut from and its\n\
         # steps of those of that sequence, then gives the requests in the line format of the\n\
         # host side.\n"
    );
    let mut missing = Vec::new();
    for feature in features {
        let found = std::iter::once(&compared.positive).chain(&compared.negatives);
        let shown = (0..)
            .zip(found)
            .find_map(|(at, f)| f.iter().find(|d| feature.shown(at, d)));
        let first = match shown {
            Some(d) => compared.sequences.iter().find(|s| s.seed == d.seed),
            None => compared.sequences.iter().find(|s| {
                matches!(feature, Feature::Answer(..)) && feature.holds(s, sides) == Ok(true)
            }),
        };
        let Some(first) = first.filter(|s| feature.holds(s, sides) == Ok(true)) else {
            missing.push(feature.name());
            continue;
        };
        let made = minimize(first, &feature, ask, sides)?;
        let (name, seed) = (feature.name(), first.seed);
        let [kept, steps] = [&made, first].map(|s| s.requests.len() - 1);
        let fill = ["", "the fill sequence of "][usize::from(first.fill)];
        text += &format!("\n# {name}: {fill}seed {seed}, {kept} of {steps} steps\n");
        text.extend(made.requests.iter().map(|request| request.line() + "\n"));
    }
    Ok((text, missing))
}
