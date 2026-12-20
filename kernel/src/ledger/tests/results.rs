//! The frozen vectors of the component: every line of
//! `verification/vectors/scheduling/budget-ledger.vectors` is read in the
//! vector notation of the specification, its calls are made on the code,
//! and the output of the last is written in that notation and compared
//! with the expected output of the line. Each of the 39 vectors of the file
//! has a test of its own, named after the prototype's test whose cases it
//! holds; when `KREPI_VECTOR_RESULTS` names a directory, the outputs of all
//! lines are written to `scheduling/budget-ledger.results` below it, one
//! line for each case in the order of the vector file, for the comparison
//! with the replay of the specification.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The expected outputs are the literals of the vector file; nothing here
//! computes them. An input that the notation does not allow gives
//! `malformed`, which no expected output is. A number is read from its
//! digits by `parse`, which refuses one beyond 64 bits, so no count of the
//! input enters a sum. A scenario runs on the ledger of its case and the
//! table of the tests: R in thread slot 0, admitted by the kernel domain at
//! the epoch, and each admission in the lowest free thread slot, which a
//! refused admission releases again; a reap releases the thread slot of the
//! thread that it releases.
//!
//! Fourteen vectors are replayed in part, as the contract's legacy test
//! vectors state: their deadlines and selections are the scheduler's, and
//! their records, class ledgers, credits and CPU times are replayed here.

use super::*;
use std::format;
use std::string::{String, ToString};

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/scheduling/budget-ledger.vectors";

/// The cases of the vector file.
const LINES: usize = 38_918;

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "scheduling/budget-ledger.results";

/// A number in the notation: decimal digits, below $2^{64}$.
fn number(text: &str) -> Option<u64> {
    if text.is_empty() || !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

/// A class by its name.
fn class_of(text: &str) -> Option<Class> {
    match text {
        "control" => Some(Class::Control),
        "interactive" => Some(Class::Interactive),
        "background" => Some(Class::Background),
        _ => None,
    }
}

/// The name of a class.
fn class_name(class: Class) -> &'static str {
    match class {
        Class::Control => "control",
        Class::Interactive => "interactive",
        Class::Background => "background",
    }
}

/// The amounts `c/i/b`.
fn amounts_of(text: &str) -> Option<Amounts> {
    let parts: Vec<&str> = text.split('/').collect();
    let [control, interactive, background] = parts[..] else {
        return None;
    };
    Some(amounts(
        number(control)?,
        number(interactive)?,
        number(background)?,
    ))
}

/// The amounts as `c/i/b`.
fn shown(amounts: Amounts) -> String {
    let Amounts {
        control,
        interactive,
        background,
    } = amounts;
    format!("{control}/{interactive}/{background}")
}

/// A call `<name>(<arguments>)`, optionally followed by `.` and names of
/// fields joined by `.`: the name, the arguments and the fields.
fn parse_call(text: &str) -> Option<(&str, Vec<&str>, Vec<&str>)> {
    let (name, rest) = text.split_once('(')?;
    let (inner, after) = rest.split_once(')')?;
    let arguments = match inner {
        "" => Vec::new(),
        _ => inner.split(',').collect(),
    };
    let fields = match after {
        "" => Vec::new(),
        _ => after.strip_prefix('.')?.split('.').collect(),
    };
    Some((name, arguments, fields))
}

/// The fields `names` of an output, in that order, or the output itself for
/// none; none when the output has no field of a name.
fn select(output: String, names: &[&str]) -> Option<String> {
    if names.is_empty() {
        return Some(output);
    }
    let parts: Vec<&str> = output.split(' ').collect();
    let named = |name: &&str| {
        let of = |part: &&&str| part.strip_prefix(*name).is_some_and(|r| r.starts_with('='));
        parts.iter().find(of).copied()
    };
    let picked: Vec<&str> = names.iter().map(named).collect::<Option<_>>()?;
    Some(picked.join(" "))
}

/// The output of an error.
fn error(error: LedgerError) -> String {
    format!("err={error:?}")
}

/// The output of a write: `ok` or its error.
fn done(result: Result<(), LedgerError>) -> String {
    match result {
        Ok(()) => "ok".to_string(),
        Err(cause) => error(cause),
    }
}

/// The state of a scenario: the bench and the reference of each name, in
/// the order of their admissions.
struct Scenario<'a> {
    /// The ledger and the table.
    bench: Bench<'a>,
    /// The names and their references.
    names: Vec<(String, ObjectRef)>,
}

impl Scenario<'_> {
    /// The reference of a name.
    fn thread(&self, name: &str) -> Option<ObjectRef> {
        let found = self.names.iter().find(|(named, _)| named == name);
        found.map(|(_, thread)| *thread)
    }

    /// The name of a reference, or `pool:slot:generation` for one that no
    /// name has.
    fn name_of(&self, thread: ObjectRef) -> String {
        match self.names.iter().find(|(_, named)| *named == thread) {
            Some((name, _)) => name.clone(),
            None => format!("{}:{}:{}", thread.pool, thread.slot, thread.generation),
        }
    }

    /// The output of `record(thread, now)`: the record as brought up to date
    /// at `now`, or the error of the resolution of `thread`.
    fn record(&self, thread: ObjectRef, now: u64) -> String {
        let resolved = self.bench.table.resolve(thread, ObjectKind::Thread);
        if let Err(cause) = charging::slot_of(resolved, thread) {
            return error(cause);
        }
        let record = self.bench.record_at(thread, now);
        let source = match record.source {
            Some(Source { owner, depth }) => format!("{}:{depth}", self.name_of(owner)),
            None => "none".to_string(),
        };
        format!(
            "remaining={} debt={} spent={} cpu={} holdings={} source={source} effective={}",
            remaining(record),
            debt(record),
            record.spent,
            record.cpu,
            shown(record.holdings),
            class_name(record.effective),
        )
    }

    /// The output of `class(class, now)`.
    fn class(&self, class: Class, now: u64) -> String {
        let current = self.bench.class_at(class, now);
        let cap = amount(self.bench.ledger.caps, class);
        format!(
            "remaining={} debt={} spent={}",
            cap.saturating_sub(current.spent),
            current.spent.saturating_sub(cap),
            current.spent,
        )
    }

    /// Makes a call of a scenario and gives its output, or none for a
    /// malformed call.
    fn call(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        match (name, arguments) {
            ("admit", [creator, child, class, holdings, ceiling, now]) => {
                if self.thread(child).is_some() {
                    return None;
                }
                let creator = self.thread(creator)?;
                let (class, ceiling) = (class_of(class)?, class_of(ceiling)?);
                let (holdings, now) = (amounts_of(holdings)?, number(now)?);
                match self.bench.admit(creator, class, holdings, ceiling, now) {
                    Ok(thread) => {
                        self.names.push((child.to_string(), thread));
                        Some("ok".to_string())
                    }
                    Err(cause) => Some(error(cause)),
                }
            }
            ("run", [thread, since, now]) => {
                let thread = self.thread(thread)?;
                Some(done(self.bench.run(thread, number(since)?, number(now)?)))
            }
            ("release", [owner, child, now]) => {
                let (owner, child) = (self.thread(owner)?, self.thread(child)?);
                Some(done(self.bench.release(owner, child, number(now)?)))
            }
            ("replenish", [target, now]) => {
                let target = match class_of(target) {
                    Some(class) => ReplenishTarget::Class(class),
                    None => ReplenishTarget::Thread(self.thread(target)?),
                };
                Some(done(self.bench.replenish(target, number(now)?)))
            }
            ("lend", [lender, borrower]) => {
                let (lender, borrower) = (self.thread(lender)?, self.thread(borrower)?);
                Some(done(self.bench.lend(lender, borrower)))
            }
            ("withdraw", [borrower]) => {
                let borrower = self.thread(borrower)?;
                Some(match self.bench.withdraw(borrower) {
                    Ok(Withdrawal::Withdrawn) => "ok withdrawn".to_string(),
                    Ok(Withdrawal::None) => "ok none".to_string(),
                    Err(cause) => error(cause),
                })
            }
            ("available", [thread, now]) => {
                let thread = self.thread(thread)?;
                Some(match self.bench.available(thread, number(now)?) {
                    Ok(given) => format!(
                        "ok owner={} credit={} end={} effective={}",
                        self.name_of(given.owner),
                        given.credit,
                        given.end,
                        class_name(given.effective),
                    ),
                    Err(cause) => error(cause),
                })
            }
            ("cpu_time", [thread]) => {
                let thread = self.thread(thread)?;
                Some(match self.bench.cpu_time(thread) {
                    Ok(cpu) => format!("ok cpu={cpu}"),
                    Err(cause) => error(cause),
                })
            }
            ("new", []) => {
                let ledger = &self.bench.ledger;
                Some(format!(
                    "ok period={} caps={} margin={} epoch={}",
                    ledger.period,
                    shown(ledger.caps),
                    ledger.margin,
                    ledger.epoch,
                ))
            }
            ("record", [thread, now]) => Some(self.record(self.thread(thread)?, number(now)?)),
            ("class", [class, now]) => Some(self.class(class_of(class)?, number(now)?)),
            _ => None,
        }
    }

    /// Makes a call with the fields that it selects.
    fn selected(&mut self, text: &str) -> Option<String> {
        let (name, arguments, fields) = parse_call(text)?;
        let output = self.call(name, &arguments)?;
        select(output, &fields)
    }
}

/// The fields `key=value` of an input, in their order.
type Fields<'a> = Vec<(&'a str, &'a str)>;

/// The value of the first field `key`.
fn field<'a>(fields: &Fields<'a>, key: &str) -> Option<&'a str> {
    let found = fields.iter().find(|(named, _)| *named == key);
    found.map(|(_, value)| *value)
}

/// The output of a scenario, or none for a malformed input.
fn scenario(fields: &Fields<'_>) -> Option<String> {
    let period = number(field(fields, "period")?)?;
    let caps = amounts_of(field(fields, "caps")?)?;
    let margin = number(field(fields, "margin")?)?;
    let epoch = number(field(fields, "epoch")?)?;
    let parameters = parameters(period, caps, margin);
    if let Err(cause) = Ledger::new(parameters, MHZ, epoch) {
        return Some(error(cause));
    }
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, parameters, epoch);
    let root = bench.root(epoch);
    let names = std::vec![("R".to_string(), root)];
    let mut case = Scenario { bench, names };
    let before = field(fields, "do")?;
    if before != "-" {
        for call in before.split(';') {
            case.selected(call)?;
        }
    }
    case.selected(field(fields, "call")?)
}

/// The output of the arithmetic of one record, or none for a malformed
/// input: a record of class control with the budget and the spent up to
/// date in period 0, on the ledger of the period with the epoch 0, every
/// cap and the margin 0.
fn credit(fields: &Fields<'_>) -> Option<String> {
    let period = number(field(fields, "period")?)?;
    let budget = number(field(fields, "budget")?)?;
    let spent = number(field(fields, "spent")?)?;
    let ledger = Ledger::new(parameters(period, NO_AMOUNTS, 0), MHZ, 0).ok()?;
    let record = Record {
        class: Class::Control,
        ceiling: Class::Control,
        holdings: amounts(budget, 0, 0),
        spent,
        stamp: 0,
        cpu: 0,
        source: None,
        effective: Class::Control,
        pending: 0,
    };
    let (name, arguments, names) = parse_call(field(fields, "call")?)?;
    let after = match (name, &arguments[..]) {
        ("charge", [since, now]) => {
            let (since, now) = (number(since)?, number(now)?);
            accounts::charge_record(ledger.period_of(), record, since, now)
        }
        ("replenish", [now]) => accounts::up_to_date(ledger.period_of(), record, number(now)?),
        _ => return None,
    };
    select(format!("ok spent={}", after.spent), &names)
}

/// The output of a case, or none for a malformed input: the arithmetic of a
/// record when the input has a budget, and otherwise a scenario.
fn case(input: &str) -> Option<String> {
    let fields: Fields<'_> = input
        .split(' ')
        .filter_map(|part| part.split_once('='))
        .collect();
    match field(&fields, "budget") {
        Some(_) => credit(&fields),
        None => scenario(&fields),
    }
}

/// The lines of the vector file without its comments: the id, the input and
/// the expected output of each.
fn lines() -> Vec<(String, String, String)> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let text = std::fs::read_to_string(root.join(VECTORS)).expect("the vector file");
    let lines = text.lines().filter(|line| !line.starts_with('#'));
    lines
        .map(|line| {
            let parts: Vec<&str> = line.split('\t').collect();
            let [id, input, expected] = parts[..] else {
                panic!("a malformed vector line: {line}");
            };
            (id.to_string(), input.to_string(), expected.to_string())
        })
        .collect()
}

/// The vector of the id of a case, `<vector>.<n>`.
fn vector_of(id: &str) -> &str {
    id.rsplit_once('.').map_or(id, |(vector, _)| vector)
}

/// Replays the cases of one vector and checks their number.
fn replay(vector: &str, cases: usize) {
    let mut seen = 0;
    for (id, input, expected) in lines() {
        if vector_of(&id) == vector {
            let output = case(&input).unwrap_or_else(|| "malformed".to_string());
            assert_eq!(output, expected, "{id}");
            seen += 1;
        }
    }
    assert_eq!(seen, cases, "{vector}");
}

/// A test for each vector of the file, with its number of cases.
macro_rules! vectors {
    ($($(#[$doc:meta])* $test:ident: $vector:literal, $cases:literal;)*) => {
        $(
            $(#[$doc])*
            #[test]
            fn $test() {
                replay($vector, $cases);
            }
        )*

        /// The vectors of the file with their numbers of cases.
        const FILE: &[(&str, usize)] = &[$(($vector, $cases)),*];
    };
}

vectors! {
    /// `scheduler-budget-credit-1`, 38,100 cases: the charge of one record
    /// for the periods, budgets, spents, starts and ends of the property,
    /// against the tick model.
    active_accounting_matches_independent_tick_oracle: "scheduler-budget-credit-1", 38100;
    /// `scheduler-budget-credit-2`, 480 cases: the replenishment across 0 to
    /// 29 boundaries, against the rule of one boundary applied that many
    /// times.
    idle_refill_matches_repeated_capped_credit_without_banking: "scheduler-budget-credit-2", 480;
    /// `scheduler-budget-scopes-accounting-1`, replayed in part, 16 cases: a
    /// stop at each of eight times; the deadline is the scheduler's.
    a_cross_period_stop_matches_independent_credit_at_every_ancestor:
        "scheduler-budget-scopes-accounting-1", 16;
    /// `scheduler-budget-scopes-accounting-2`, 9 cases: siblings charge their
    /// class once for each interval.
    sibling_service_charges_the_shared_ancestor_once_per_elapsed_interval:
        "scheduler-budget-scopes-accounting-2", 9;
    /// `scheduler-budget-scopes-accounting-3`, replayed in part, 6 cases: no
    /// stop refills the credit; the deadline is the scheduler's.
    sleep_wait_and_yield_cannot_refill_parent_credit: "scheduler-budget-scopes-accounting-3", 6;
    /// `scheduler-budget-scopes-accounting-4`, replayed in part, 7 cases: the
    /// class keeps the spending of a reaped thread; the selection is the
    /// scheduler's.
    parent_debt_throttles_replacement_threads_without_harming_other_roots:
        "scheduler-budget-scopes-accounting-4", 7;
    /// `scheduler-budget-scopes-accounting-5`, replayed in part, 4 cases: the
    /// class bounds the credit of a new thread; the deadline is the
    /// scheduler's.
    ancestor_credit_clamps_a_fresh_threads_timer_deadline: "scheduler-budget-scopes-accounting-5", 4;
    /// `scheduler-budget-scopes-accounting-7`, 4 cases: the debt of a class
    /// repaid across $10^{10}$ boundaries in one step.
    huge_idle_gaps_repay_empty_scope_debt_without_banking_credit:
        "scheduler-budget-scopes-accounting-7", 4;
    /// `scheduler-budget-scopes-lifecycle-1`, 5 cases: a reap returns the
    /// holdings at once and the class keeps the spending.
    removing_a_thread_preserves_its_scope_spending_and_reservation_root:
        "scheduler-budget-scopes-lifecycle-1", 5;
    /// `scheduler-budget-scopes-lifecycle-3`, 9 cases: a new thread waits for
    /// the replenishment of the class.
    partial_period_spending_prevents_scope_recreation_before_replenishment:
        "scheduler-budget-scopes-lifecycle-3", 9;
    /// `scheduler-budget-scopes-lifecycle-7`, 14 cases: a chain of six
    /// admissions, one charge and six reaps.
    maximum_tree_depth_has_bounded_charging_and_cleanup: "scheduler-budget-scopes-lifecycle-7", 14;
    /// `scheduler-budget-4`, 3 cases: a class does not use the cap of
    /// another.
    a_high_class_cannot_borrow_unused_lower_class_capacity: "scheduler-budget-4", 3;
    /// `scheduler-budget-6`, replayed in part, 4 cases: no credit beyond the
    /// budget after $10^{10}$ boundaries; the selection is the scheduler's.
    no_positive_credit_accumulates_after_many_idle_periods: "scheduler-budget-6", 4;
    /// `scheduler-budget-8`, replayed in part, 4 cases: the periods of the
    /// epoch 37; the selection is the scheduler's.
    epoch_offsets_align_replenishment_to_one_shared_period: "scheduler-budget-8", 4;
    /// `scheduler-budget-accounting-1`, replayed in part, 6 cases: an overrun
    /// in one period and its debt; the deadlines are the scheduler's.
    same_period_overrun_is_charged_and_repaid_before_full_credit_returns:
        "scheduler-budget-accounting-1", 6;
    /// `scheduler-budget-accounting-2`, replayed in part, 8 cases: a stop
    /// across boundaries as the split charges give it; the deadline is the
    /// scheduler's.
    stop_across_many_boundaries_matches_explicit_split_charges: "scheduler-budget-accounting-2", 8;
    /// `scheduler-budget-accounting-3`, 2 cases: the ticks of the last period
    /// of an interval.
    first_boundary_does_not_forget_service_in_the_final_period: "scheduler-budget-accounting-3", 2;
    /// `scheduler-budget-accounting-4`, 2 cases: a stop at a boundary.
    exact_boundary_replenishes_after_charging_the_old_period: "scheduler-budget-accounting-4", 2;
    /// `scheduler-budget-accounting-5`, 44 cases: twenty short dispatches,
    /// twice.
    short_yields_and_immediate_sleeps_never_refresh_credit: "scheduler-budget-accounting-5", 44;
    /// `scheduler-budget-accounting-6`, replayed in part, 6 cases: debt kept
    /// across a sleep; the deadline is the scheduler's.
    sleeping_preserves_spending_and_period_debt_before_waking: "scheduler-budget-accounting-6", 6;
    /// `scheduler-budget-accounting-7`, 10 cases: every stop charges its
    /// interval.
    every_stop_reason_charges_even_when_before_the_timer_deadline:
        "scheduler-budget-accounting-7", 10;
    /// `scheduler-budget-accounting-8`, 5 cases: other threads and classes
    /// replenish while one carries debt.
    another_thread_and_class_refill_as_idle_while_active_thread_carries_debt:
        "scheduler-budget-accounting-8", 5;
    /// `scheduler-budget-accounting-9`, 2 cases: a charge across $10^{12}$
    /// boundaries.
    trillion_period_active_gap_is_accounted_without_period_iteration:
        "scheduler-budget-accounting-9", 2;
    /// `scheduler-budget-lifecycle-3`, replayed in part, 8 cases: the class
    /// keeps the spending of reaped threads; the deadline is the
    /// scheduler's.
    termination_and_removal_preserve_class_spending_for_new_threads:
        "scheduler-budget-lifecycle-3", 8;
    /// `scheduler-budget-lifecycle-4`, replayed in part, 6 cases: the debt of
    /// a reaped thread stays in its class; the deadline is the scheduler's.
    removed_thread_debt_remains_in_class_ledger_until_repaid: "scheduler-budget-lifecycle-4", 6;
    /// `scheduler-budget-loan-scopes-1`, 10 cases: a borrowed context charges
    /// the caller, whose debt outlives its reap.
    borrowed_execution_debits_caller_ancestors_and_retains_debt_after_recreation:
        "scheduler-budget-loan-scopes-1", 10;
    /// `scheduler-budget-loans-1`, replayed in part, 11 cases: one context
    /// charges the caller; the selection is the scheduler's.
    one_context_bills_caller_and_keeps_service_credit_separate: "scheduler-budget-loans-1", 11;
    /// `scheduler-budget-loans-2`, 12 cases: the ceiling clips the effective
    /// class at each loan, and the charge goes to the class of the owner.
    nested_priority_is_clipped_at_each_hop_but_charges_original_class:
        "scheduler-budget-loans-2", 12;
    /// `scheduler-budget-loans-3`, 7 cases: the withdrawal of a chain.
    withdrawal_of_outer_call_detaches_downstream_without_automatic_relending:
        "scheduler-budget-loans-3", 7;
    /// `scheduler-budget-loans-4`, replayed in part, 6 cases: a spent loan
    /// gives no credit of the borrower; the selection is the scheduler's.
    exhausted_loan_cannot_fall_back_to_own_credit_or_duplicate_refill:
        "scheduler-budget-loans-4", 6;
    /// `scheduler-budget-loans-5`, 6 cases: a late stop charges the owner.
    late_stop_keeps_all_cross_period_debt_on_original_context: "scheduler-budget-loans-5", 6;
    /// `scheduler-budget-loans-7`, 6 cases: the release of a borrower is
    /// refused and changes nothing.
    exact_receipts_and_attached_lifecycle_reject_without_mutation: "scheduler-budget-loans-7", 6;
    /// `scheduler-budget-loans-8`, 5 cases: loans to oneself and to the owner
    /// are refused.
    self_cycles_and_unauthorized_services_fail_atomically: "scheduler-budget-loans-8", 5;
    /// `scheduler-budget-loans-9`, 27 cases: loans of depth 1 to 8, the ninth
    /// refused, and the withdrawal of the chain.
    depth_is_bounded_and_all_downstream_edges_are_withdrawn: "scheduler-budget-loans-9", 27;
    /// `scheduler-budget-loans-10`, replayed in part, 45 cases: a loan for
    /// each pair of classes; the external deadline is the scheduler's.
    class_pairs_never_double_bill_or_move_consumption_to_inherited_priority:
        "scheduler-budget-loans-10", 45;
    /// `scheduler-budget-loans-11`, 3 cases: a second loan to a borrower is
    /// refused.
    second_donor_cannot_reuse_an_existing_recipient_or_identity: "scheduler-budget-loans-11", 3;
    /// `scheduler-budget-waits-1`, 6 cases: blocks between short dispatches
    /// keep the credit.
    external_wait_keeps_credit_and_cannot_launder_repeated_short_dispatches:
        "scheduler-budget-waits-1", 6;
    /// `scheduler-budget-waits-2`, 5 cases: a wait across periods keeps no
    /// unused credit.
    waiting_spans_periods_without_auto_wake_or_accumulating_unused_credit:
        "scheduler-budget-waits-2", 5;
    /// `scheduler-budget-waits-3`, 5 cases: a wait of one period keeps the
    /// unpaid debt.
    waiting_wake_after_one_period_keeps_unpaid_debt_and_reservation: "scheduler-budget-waits-3", 5;
}

/// Every case of the vector file gives its expected output, every vector of
/// the file has its test, and the outputs are written to the result file
/// when `KREPI_VECTOR_RESULTS` names a directory.
#[test]
fn results_of_the_frozen_vectors() {
    let lines = lines();
    assert_eq!(lines.len(), LINES);
    assert_eq!(FILE.iter().map(|(_, n)| n).sum::<usize>(), LINES);
    let mut results = String::new();
    let mut vectors = Vec::new();
    for (id, input, expected) in &lines {
        let output = case(input).unwrap_or_else(|| "malformed".to_string());
        assert_eq!(&output, expected, "{id}");
        results.push_str(&format!("{id}\t{output}\n"));
        if vectors.last() != Some(&vector_of(id)) {
            vectors.push(vector_of(id));
        }
    }
    let named: Vec<&str> = FILE.iter().map(|(vector, _)| *vector).collect();
    assert_eq!(vectors, named);
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(RESULTS);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}

/// Inputs that the notation does not allow are malformed: a number with a
/// sign, beyond 64 bits or of any length beyond it, an unknown call, thread,
/// class or field, a call with the wrong arguments, the admission of a name
/// already taken, a missing field and a selection after an output without
/// fields.
#[test]
fn malformed_inputs_give_no_output() {
    let ledger = "period=100 caps=20/50/20 margin=10 epoch=0";
    let scenario = |calls: &str, call: &str| format!("{ledger} do={calls} call={call}");
    let admitted = "admit(R,T,control,20/0/0,control,0)";
    let digits = "9".repeat(4096);
    let malformed = [
        "period=100 budget=+5 spent=0 call=replenish(0)".to_string(),
        "period=100 budget=18446744073709551616 spent=0 call=replenish(0)".to_string(),
        format!("period=100 budget={digits} spent=0 call=replenish(0)"),
        format!("period={digits} caps=0/0/0 margin=0 epoch=0 do=- call=new()"),
        "period=100 budget=5 spent=0 call=charge(0)".to_string(),
        "period=100 budget=5 spent=0 call=replenish(0).cpu".to_string(),
        "period=100 budget=5 call=replenish(0)".to_string(),
        format!("{ledger} call=new()"),
        format!("{ledger} do=- call=new"),
        scenario("-", "frob()"),
        scenario("-", "cpu_time(T)"),
        scenario("-", "class(urgent,0)"),
        scenario("-", "new().width"),
        scenario("-", "withdraw(R).withdrawn"),
        scenario("-", "record(R,0)."),
        scenario("-", "admit(R,R,control,1/0/0,control,0)"),
        scenario(admitted, admitted),
        scenario("-", "admit(R,T,control,20/0,control,0)"),
        scenario("-", "available(R,-1)"),
        scenario("frob()", "new()"),
        scenario(&format!("{admitted};run(T,0)"), "new()"),
    ];
    for input in &malformed {
        assert_eq!(case(input), None, "{input}");
    }
}

/// The notation writes numbers in decimal without a leading zero, amounts as
/// `c/i/b` and a reference that no name holds as `pool:slot:generation`, so
/// that the outputs compare as text; a selection gives its fields in the
/// order that it names them.
#[test]
fn outputs_are_in_the_canonical_form() {
    assert_eq!(number("0"), Some(0));
    assert_eq!(number("007"), Some(7));
    assert_eq!(number("18446744073709551615"), Some(u64::MAX));
    assert_eq!(
        shown(amounts(0, 10, 18_446_744_073_709_551_615)),
        "0/10/18446744073709551615"
    );
    let output = "remaining=1 debt=2 spent=3".to_string();
    assert_eq!(
        select(output, &["spent", "remaining"]),
        Some("spent=3 remaining=1".to_string())
    );
    let mut store = Store::new();
    let bench = Bench::new(&mut store, FIXTURE, 0);
    let case = Scenario {
        bench,
        names: Vec::new(),
    };
    let unnamed = ObjectRef {
        pool: 2,
        slot: 3,
        generation: 4,
    };
    assert_eq!(case.name_of(unnamed), "2:3:4");
}
