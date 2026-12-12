//! The two forms of the requests and responses of the differential random
//! tests: the JSON lines of the driver of the specification and the lines of
//! the host side, as `docs/formal-verification.md` (Requests and responses)
//! and the module documentation of `kernel/src/objects/tests/drt.rs` give
//! them. A response of either side reads into one [`Response`], so the two
//! compare as values.

use std::collections::BTreeMap;

use serde_json::{Map, Value as Json};

/// The keys whose values JSON writes as numbers, and `pool` but in
/// `ObjectTable::counts`; it writes every other value as a string.
const NUMBERS: &str =
    "free table_pool cpus others committed loaded first n share seed capability_slots slot";

/// A request: an operation and its arguments, in the order that the
/// generator gave them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Request {
    pub op: String,
    pub args: Vec<(String, String)>,
}

impl Request {
    /// The request `<op> <key>=<value>...` of `text`, the line of the host
    /// side without its first word.
    pub fn new(text: impl AsRef<str>) -> Request {
        let mut words = text.as_ref().split(' ');
        let op = words.next().unwrap_or_default().to_string();
        let pair = |word: &str| match word.split_once('=') {
            Some((key, value)) => (key.to_string(), value.to_string()),
            None => (word.to_string(), String::new()),
        };
        let args = Vec::from_iter(words.map(pair));
        Request { op, args }
    }

    /// The value of `key`.
    pub fn arg(&self, key: &str) -> Option<&str> {
        let (_, value) = self.args.iter().find(|(name, _)| name == key)?;
        Some(value)
    }

    /// The JSON line of the driver of the specification.
    pub fn json(&self) -> String {
        let args = self.args.iter().map(|(key, value)| {
            let pool = key == "pool" && self.op != "ObjectTable::counts";
            let number =
                (NUMBERS.split(' ').any(|k| k == key) || pool).then(|| value.parse::<u64>());
            let value = number
                .and_then(Result::ok)
                .map_or(Json::from(value.as_str()), Json::from);
            (key.clone(), value)
        });
        let mut line = Map::new();
        line.insert("op".into(), self.op.as_str().into());
        line.insert("args".into(), Json::Object(args.collect()));
        Json::Object(line).to_string()
    }

    /// The line of the host side: `seq <seed>`, or `op <operation>` and
    /// `<key>=<value>` for each argument.
    pub fn line(&self) -> String {
        if self.op == "seq" {
            return format!("seq {}", self.arg("seed").unwrap_or_default());
        }
        let args = self
            .args
            .iter()
            .map(|(key, value)| format!(" {key}={value}"));
        format!("op {}{}", self.op, args.collect::<String>())
    }
}

/// What a response holds besides the state: the fields of the result, the
/// error of the entry, or why the request was not run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    Ok(BTreeMap<String, String>),
    Err(String),
    Bad(String),
}

/// A response: its answer and the canonical text of the world after it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Response {
    pub answer: Answer,
    pub state: String,
}

impl Response {
    /// The response line of the driver of the specification.
    pub fn from_json(line: &str) -> Result<Response, String> {
        let wrong = || format!("not a response of the driver: {line}");
        let value: Json = serde_json::from_str(line).map_err(|_| wrong())?;
        let object = value.as_object().ok_or_else(wrong)?;
        let state = object
            .get("state")
            .and_then(Json::as_str)
            .ok_or_else(wrong)?;
        let text = |key: &str| object.get(key).and_then(Json::as_str).map(String::from);
        let answer = match (object.get("ok"), text("err"), text("bad")) {
            (Some(Json::Object(fields)), None, None) => {
                let mut ok = BTreeMap::new();
                for (key, value) in fields {
                    let value = match value {
                        Json::String(text) => text.clone(),
                        Json::Number(n) if n.is_u64() => n.to_string(),
                        _ => return Err(wrong()),
                    };
                    ok.insert(key.clone(), value);
                }
                Answer::Ok(ok)
            }
            (None, Some(error), None) => Answer::Err(error),
            (None, None, Some(reason)) => Answer::Bad(reason),
            _ => return Err(wrong()),
        };
        (object.len() == 2).then_some(()).ok_or_else(wrong)?;
        let state = state.to_string();
        Ok(Response { answer, state })
    }

    /// The two lines of a response of the host side.
    pub fn from_lines(result: &str, state: &str) -> Result<Response, String> {
        let wrong = || format!("not a response of the host side: {result} / {state}");
        let state = state.strip_prefix("state ").ok_or_else(wrong)?.to_string();
        let answer = match result.split_once(' ') {
            None if result == "ok" => Answer::Ok(BTreeMap::new()),
            Some(("ok", fields)) => {
                let pairs = fields.split(' ').map(|pair| pair.split_once('='));
                let pairs = pairs.map(|pair| pair.map(|(k, v)| (k.to_string(), v.to_string())));
                Answer::Ok(pairs.collect::<Option<_>>().ok_or_else(wrong)?)
            }
            Some(("err", error)) => Answer::Err(error.to_string()),
            Some(("bad", reason)) => Answer::Bad(reason.to_string()),
            _ => return Err(wrong()),
        };
        Ok(Response { answer, state })
    }

    /// The field `key` of a result.
    pub fn field(&self, key: &str) -> Option<&str> {
        match &self.answer {
            Answer::Ok(fields) => fields.get(key).map(String::as_str),
            _ => None,
        }
    }

    /// The answer in the form of the host side.
    pub fn answer_text(&self) -> String {
        match &self.answer {
            Answer::Ok(fields) => {
                let fields = fields.iter().map(|(key, value)| format!(" {key}={value}"));
                format!("ok{}", fields.collect::<String>())
            }
            Answer::Err(error) => format!("err {error}"),
            Answer::Bad(reason) => format!("bad {reason}"),
        }
    }
}

/// The responses of the host side in `text`, two lines each.
pub fn host_responses(text: &str) -> Result<Vec<Response>, String> {
    let lines = Vec::from_iter(text.lines());
    let pairs = lines.chunks(2).map(|pair| match pair {
        [result, state] => Response::from_lines(result, state),
        _ => Err("the responses of the host side end in half a response".to_string()),
    });
    pairs.collect()
}
