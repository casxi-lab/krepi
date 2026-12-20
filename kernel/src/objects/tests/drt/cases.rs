//! The self-tests of the host side of the differential random tests: one
//! example of each entry and of each operation of the driver in one
//! sequence, the canonical text of the example of the documentation, the
//! requests that cannot run, the line format and the starting record.
//!
//! Feature: krepi.kernel.object-table
//!
//! The expected results are written by hand from the contract: the pages of
//! an allocation are its items times the bytes of an item rounded up to
//! whole pages, the root's limits are the ordinary capacities and the two
//! values that the caller passes, and the canonical text after the new table
//! is the example of `docs/formal-verification.md`.

use super::*;

/// The object part of a record of every capacity 1 and every reserve 0, in
/// hexadecimal: twelve little-endian fields.
fn bytes() -> String {
    "01000000".repeat(7) + &"00000000".repeat(5)
}

/// The capacities of that record with the table pool of the tests and one
/// CPU.
const CAPACITIES: &str = "1/1/1/1/1/1/1/0/0/0/0/0/32/1";

/// The sizes of the core in the order of a request.
const SIZES_TEXT: &str = "224/56/56/56/56/736/64/48648/4096";

/// The owner identities of the core, `0x4f42_4a45_4354_0001` to `..._0008`.
const OWNERS_TEXT: &str = "5711208938801987585/5711208938801987586/5711208938801987587/\
    5711208938801987588/5711208938801987589/5711208938801987590/5711208938801987591/\
    5711208938801987592";

/// The canonical text after `ObjectTable::new` of the record of every
/// capacity 1 from the first pool number 1, as the documentation gives it.
const EXAMPLE: &str = "pool=1:free/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 \
    pool=2:free/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 \
    pool=3:free/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 \
    pool=4:free/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 \
    pool=5:kernel/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 \
    pool=6:free/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 \
    counts=1/0/0;1/0/0;1/0/0;1/0/0;0/1/0;1/0/0 kernel=0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0 \
    ws= audit=0/0;0/0;0/0;0/0;0/0;0/0 records=";

/// One sequence with each entry and each operation of the driver, and the
/// result line of each request; `@BYTES`, `@CAPS`, `@SIZES` and `@OWNERS`
/// stand for the values above.
const SESSION: [(&str, &str); 29] = [
    ("seq 0", "ok"),
    (
        "op objects::validate_capacities bytes=@BYTES free=1000000 table_pool=32 cpus=1 \
         others=0 sizes=@SIZES",
        "ok capacities=1/1/1/1/1/1/1/0/0/0/0/0/32/1",
    ),
    (
        "op Capacities::allocations capacities=@CAPS sizes=@SIZES owners=@OWNERS",
        "ok allocations=1/5711208938801987585,1/5711208938801987586,1/5711208938801987587,\
         1/5711208938801987588,1/5711208938801987589,1/5711208938801987590,\
         1/5711208938801987591,12/5711208938801987592",
    ),
    (
        "op Capacities::root_limits capacities=@CAPS committed=10 loaded=20",
        "ok limits=1/1/1/10/20",
    ),
    (
        "op ObjectTable::new capacities=@CAPS first=1 storage=1/1/1/1/1",
        "ok",
    ),
    (
        "op ObjectTable::resolve reference=r5:0:1 kind=device_directory",
        "ok slot=kernel/1/0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0",
    ),
    ("op ObjectTable::choose pool=1 class=ordinary", "ok slot=0"),
    ("op WriteSet::stage key=slot:process:0", "ok"),
    ("op WriteSet::stage key=counts:process", "ok"),
    (
        "op ObjectTable::occupy pool=1 slot=0 owner=kernel",
        "ok handle=h0 reference=r1:0:1",
    ),
    ("op WriteSet::commit point=none", "ok"),
    ("op ObjectTable::counts pool=process", "ok counts=0/1/0"),
    ("op record", "ok handle=h1"),
    (
        "op QuotaRecord::start_root record=h1 limits=1/1/1/8/8",
        "ok",
    ),
    (
        "op QuotaRecord::charge record=h1 item=committed_pages n=2 class=ordinary",
        "ok",
    ),
    (
        "op QuotaRecord::check record=h1 item=committed_pages n=6",
        "ok",
    ),
    (
        "op QuotaRecord::check record=h1 item=committed_pages n=7",
        "err QuotaExceeded",
    ),
    (
        "op QuotaRecord::usage record=h1 item=committed_pages",
        "ok usage=8.2.0",
    ),
    (
        "op QuotaRecord::credit record=h1 item=committed_pages n=2 class=ordinary",
        "ok",
    ),
    (
        "op start_record capability_slots=1 table_pool=32",
        "ok handle=h2",
    ),
    ("op record", "ok handle=h3"),
    (
        "op QuotaRecord::split parent=h1 child=h3 item=endpoints share=1",
        "ok",
    ),
    ("op QuotaRecord::merge parent=h1 child=h3", "ok"),
    ("op WriteSet::stage key=slot:process:0", "ok"),
    ("op WriteSet::stage key=counts:process", "ok"),
    ("op ObjectTable::release reference=h0 kind=process", "ok"),
    ("op WriteSet::discard", "ok"),
    ("op WriteSet::commit point=armed", "err InjectedFault"),
    (
        "op ObjectTable::resolve reference=h0 kind=thread",
        "err WrongPool",
    ),
];

/// A request with the values that its placeholders stand for.
fn expand(request: &str) -> String {
    let request = request
        .replace("@BYTES", &bytes())
        .replace("@CAPS", CAPACITIES);
    request
        .replace("@SIZES", SIZES_TEXT)
        .replace("@OWNERS", OWNERS_TEXT)
}

/// The response lines to the requests `requests`, each with its request.
fn answered(requests: &[&str]) -> Vec<String> {
    let input: String = requests.iter().map(|r| expand(r) + "\n").collect();
    let mut out = Vec::new();
    answer_all(&input, &mut out).expect("written to memory");
    let text = String::from_utf8(out).expect("ASCII");
    text.lines().map(String::from).collect()
}

#[test]
fn each_entry_answers_as_the_contract_gives() {
    let requests: Vec<&str> = SESSION.iter().map(|(request, _)| *request).collect();
    let lines = answered(&requests);
    assert_eq!(lines.len(), 2 * SESSION.len());
    for (at, (request, expected)) in SESSION.iter().enumerate() {
        assert_eq!(lines[2 * at], *expected, "{request}");
        assert!(lines[2 * at + 1].starts_with("state "), "{request}");
    }
    let new = requests
        .iter()
        .position(|r| r.starts_with("op ObjectTable::new"));
    let new = new.expect("the new table");
    assert_eq!(lines[2 * new + 1], format!("state {EXAMPLE}"));
    // After `occupy` the table is as new, and the buffer holds the copy of
    // the slot allocated with the starting record and that of the counts.
    let occupied = EXAMPLE.replace(
        "ws=",
        "ws=slot:process:0>kernel/1/0.0.0,0.0.0,0.0.0,1.0.0,0.0.0,0.0.0,32.32.0;\
         counts:process>0/1/0",
    );
    let occupy = requests
        .iter()
        .position(|r| r.starts_with("op ObjectTable::occupy"));
    let occupy = occupy.expect("the occupation");
    assert_eq!(lines[2 * occupy + 1], format!("state {occupied}"));
    // The records after the quota entries: `h1` with the root's limits, `h2`
    // in the starting state and `h3` at 0 again after its merge.
    assert!(lines[lines.len() - 1].ends_with(
        "records=h1:1.0.0,1.0.0,1.0.0,0.0.0,8.0.0,8.0.0,0.0.0;\
         h2:0.0.0,0.0.0,0.0.0,1.0.0,0.0.0,0.0.0,32.32.0;\
         h3:0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0"
    ));
}

#[test]
fn requests_that_cannot_run_are_bad_and_change_nothing() {
    let cases = [
        ("seq 1", "ok"),
        ("frob", "bad line"),
        ("op record extra", "bad line"),
        ("op Nope", "bad op"),
        ("op WriteSet::discard x=1", "bad args"),
        (
            "op QuotaRecord::usage record=h0 item=endpoints",
            "bad handle",
        ),
        ("op ObjectTable::counts pool=process", "bad table"),
        (
            "op Capacities::root_limits capacities=1/1 committed=0 loaded=0",
            "bad args",
        ),
        // The sizes of the builder of the specification tests are not those of
        // the core: the driver takes them from the request, and the host side
        // answers others than those of the core with `args`.
        (
            "op Capacities::allocations capacities=@CAPS \
             sizes=256/256/128/64/64/32/64/2048/4096 owners=@OWNERS",
            "bad args",
        ),
        ("op record", "ok handle=h0"),
        ("op QuotaRecord::merge parent=h0 child=h0", "bad handle"),
        (
            "op ObjectTable::resolve reference=h0 kind=process",
            "bad table",
        ),
        (
            "op ObjectTable::new capacities=@CAPS first=1 storage=1/1/1/1/1",
            "ok",
        ),
        (
            "op ObjectTable::new capacities=@CAPS first=7 storage=1/1/1/1/1",
            "bad table",
        ),
        (
            "op ObjectTable::new capacities=@CAPS first=0 storage=1/1/1/1/1",
            "err InvalidConfiguration",
        ),
        (
            "op ObjectTable::resolve reference=h0 kind=process",
            "bad handle",
        ),
        (
            "op ObjectTable::new capacities=@CAPS first=1 storage=65536/1/1/1/1",
            "bad args",
        ),
    ];
    let requests: Vec<&str> = cases.iter().map(|(request, _)| *request).collect();
    let lines = answered(&requests);
    for (at, (request, expected)) in cases.iter().enumerate() {
        assert_eq!(lines[2 * at], *expected, "{request}");
        let unchanged = at == 0 || lines[2 * at + 1] == lines[2 * at - 1];
        assert!(unchanged || !expected.starts_with("bad"), "{request}");
    }
}

#[test]
fn a_request_line_reads_back_as_written() {
    for (request, _) in SESSION.iter().skip(1) {
        let line = expand(request);
        let (op, args) = super::request(&line).expect("a request");
        let pairs = args.0.iter().map(|(key, value)| format!(" {key}={value}"));
        assert_eq!(format!("op {op}{}", pairs.collect::<String>()), line);
    }
    let (op, args) = super::request("seq 18446744073709551615").expect("a sequence");
    assert_eq!((op, args.get("seed")), ("seq", "18446744073709551615"));
    assert!(super::request("seq 18446744073709551616").is_ok());
    let sequence = answered(&["seq 18446744073709551616"]);
    assert_eq!(sequence[0], "bad args");
}

#[test]
fn the_starting_record_is_the_one_that_occupy_writes() {
    let capacities = caps(fields(&[("capability_slots", 3)]));
    let mut store = Store::of(&capacities);
    let table = store.table(capacities, 1);
    let mut set = buffer();
    for key in [
        WriteKey::Slot(Pool::Process, 0),
        WriteKey::Counts(Pool::Process),
    ] {
        set.stage(&table, key).expect("staged");
    }
    let owner = ObjectOwner::Kernel;
    table.occupy(&mut set, 1, 0, owner).expect("occupied");
    let (_, copies, _) = contents(&set);
    let WriteCopy::Slot(slot) = copies[0] else {
        panic!("the copy of the process slot");
    };
    assert_eq!(slot.record, start_record(3, TABLE_POOL));
}
