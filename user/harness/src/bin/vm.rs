//! The root program of the test image of the operations on private memory: it makes
//! them at EL0, with the numbers and the statuses of `krepi-abi`, and uses the memory.
//!
//! Feature: krepi.kernel.private-memory
//!
//! Each self-check starts and ends without a region, so one whose release fails shows
//! in the next; `quota` alone leaves its two regions to `quota-returned`. The bits of
//! a self-check are the steps of its function, in their order; each call is compared
//! in `x0` to `x5`. `first-region` is about the first of these calls that the root
//! makes, and `first-commit` about its first pages, which the image has filled with a
//! pattern before it carved the page pool. A page that is written gets another value
//! in each of its words. From `page-limits` on, the quota and the regions of the
//! process have to be exact, so a refusal or a return before that has miscounted them
//! shows there. The faults are those that the image takes for the program, and the
//! header of the image says why the timer interrupts the release of `long-release`.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod root {
    use krepi_abi::operation::{COMMIT, DECOMMIT, MPROTECT, RELEASE, RESERVE};
    use krepi_abi::protection::{EXECUTE, READ, WRITE};
    use krepi_abi::status::{INVALID_ARGUMENT, INVALID_STATE, OVERFLOW, PERMISSION_DENIED};
    use krepi_harness::{DATA_PERMISSION, DATA_TRANSLATION, HELD, HOLD, INSTRUCTION_PERMISSION};
    use krepi_harness::{INSTRUCTION_TRANSLATION, PAGE, STATE, VM_END, VM_START, call, check};
    use krepi_harness::{commit, finish, first_handles, holds, jump_fault, operate, read_fault};
    use krepi_harness::{release, reserve, reserved, write, write_fault};

    /// The results of a call that passes and gives none.
    const DONE: [u64; 6] = [0; 6];
    /// The instruction `RET`, in each half of a word.
    const RETURNS: u64 = 0xd65f_03c0_d65f_03c0;
    /// The most committed pages of the root, by the cap of the capacity record of the
    /// image, and its regions.
    const CAP: u64 = 256;
    const REGIONS: u64 = 8;

    /// The results of a call that is refused with `status`.
    const fn refused(status: u64) -> [u64; 6] {
        [status, 0, 0, 0, 0, 0]
    }

    /// The address of the page `index` of the window.
    const fn page(index: u64) -> u64 {
        VM_START + index * PAGE
    }

    fn decommit(address: u64, pages: u64) -> [u64; 6] {
        operate(DECOMMIT, [address, pages, 0, 0, 0])
    }

    fn mprotect(address: u64, pages: u64, protection: u64) -> [u64; 6] {
        operate(MPROTECT, [address, pages, protection, 0, 0])
    }

    /// The value of the round `round` for the word at `address`: no two words and no
    /// two rounds have the same, and none is 0.
    fn value(round: u64) -> impl Fn(u64) -> u64 {
        move |address| round << 40 | address
    }

    /// Whether each word of the `pages` pages from `start` on is 0.
    fn zero(start: u64, pages: u64) -> bool {
        holds(start, pages, |_| 0)
    }

    /// Commits the `pages` pages from `start` on, which read 0 then, and writes the
    /// values of the round `round`.
    fn fill(start: u64, pages: u64, round: u64) -> bool {
        commit(start, pages) == DONE && zero(start, pages) && write(start, pages, value(round))
    }

    /// Reserves a first region of `pages` pages and fills it with the round 1.
    fn region(pages: u64) -> bool {
        reserve(0, pages) == reserved(VM_START) && fill(VM_START, pages, 1)
    }

    /// The first call, and its region again.
    fn first_region() -> [bool; 2] {
        [
            reserve(0, 1) == reserved(VM_START),
            release(VM_START) == DONE,
        ]
    }

    /// The first pages, as many as the cap allows.
    fn first_commit() -> [bool; 5] {
        [
            reserve(0, CAP) == reserved(VM_START),
            commit(VM_START, CAP) == DONE,
            zero(VM_START, CAP),
            write(VM_START, CAP, value(1)),
            release(VM_START) == DONE,
        ]
    }

    /// Bits 0 to 4: the five calls `calls` are refused for an argument, with a region of
    /// two pages, of which the first is committed. From bit 5 on, what they have not
    /// changed: the second page has no memory; the first keeps its values and can be
    /// written; the next region starts after the two pages; the root can derive from its
    /// two first capabilities; and it has its value of `TTBR0_EL1`. The other bits: the
    /// region before the calls, and its release.
    fn arguments(calls: [(u64, [u64; 5]); 5]) -> [bool; 13] {
        let mut held = [true; 13];
        held[11] = reserve(0, 2) == reserved(VM_START) && fill(VM_START, 1, 1);
        for (held, (operation, arguments)) in held.iter_mut().zip(calls) {
            *held = operate(operation, arguments) == refused(INVALID_ARGUMENT);
        }
        held[5] = read_fault(page(1)) == (DATA_TRANSLATION, page(1));
        held[6] = holds(VM_START, 1, value(1));
        held[7] = write(VM_START, 1, value(2));
        held[8] = reserve(0, 1) == reserved(page(2)) && release(page(2)) == DONE;
        held[9] = first_handles() == [true; 2];
        held[10] = call(STATE, 0, 0).0 == 0;
        held[12] = release(VM_START) == DONE;
        held
    }

    /// The five operations with 1 in the first register that each does not use.
    const UNUSED: [(u64, [u64; 5]); 5] = [
        (RESERVE, [page(8), 1, 1, 0, 0]),
        (COMMIT, [page(1), 1, 1, 0, 0]),
        (DECOMMIT, [VM_START, 1, 1, 0, 0]),
        (MPROTECT, [VM_START, 1, READ, 1, 0]),
        (RELEASE, [VM_START, 1, 0, 0, 0]),
    ];

    /// An address off a page boundary, no page, a page more than a call may name, a
    /// protection without `READ`, and the end of the window.
    const ILLEGAL: [(u64, [u64; 5]); 5] = [
        (RESERVE, [VM_START + 1, 1, 0, 0, 0]),
        (COMMIT, [VM_START, 0, 0, 0, 0]),
        (DECOMMIT, [VM_START, 513, 0, 0, 0]),
        (MPROTECT, [VM_START, 1, WRITE, 0, 0]),
        (RELEASE, [VM_END, 0, 0, 0, 0]),
    ];

    /// A region where the kernel chooses and one at an address; a page of the first has
    /// no memory yet.
    fn reservations() -> [bool; 5] {
        [
            reserve(0, 4) == reserved(VM_START),
            reserve(page(16), 2) == reserved(page(16)),
            read_fault(VM_START) == (DATA_TRANSLATION, VM_START),
            release(VM_START) == DONE,
            release(page(16)) == DONE,
        ]
    }

    /// Four pages of zeros keep what is written.
    fn committed() -> [bool; 5] {
        [
            reserve(0, 4) == reserved(VM_START),
            commit(VM_START, 4) == DONE,
            zero(VM_START, 4),
            write(VM_START, 4, value(1)),
            release(VM_START) == DONE,
        ]
    }

    /// The two pages in the middle of four go and come back with zeros, and the others
    /// keep their values.
    fn decommitted() -> [bool; 7] {
        [
            region(4),
            decommit(page(1), 2) == DONE,
            commit(page(1), 2) == DONE,
            holds(VM_START, 1, value(1)),
            holds(page(3), 1, value(1)),
            zero(page(1), 2),
            release(VM_START) == DONE,
        ]
    }

    /// Four pages keep their values when they lose the access to write and when they
    /// get it back.
    fn protected() -> [bool; 7] {
        [
            region(4),
            mprotect(VM_START, 4, READ) == DONE,
            holds(VM_START, 4, value(1)),
            mprotect(VM_START, 4, READ | WRITE) == DONE,
            holds(VM_START, 4, value(1)),
            write(VM_START, 4, value(2)),
            release(VM_START) == DONE,
        ]
    }

    /// The range of a region with committed pages can be reserved again.
    fn released() -> [bool; 4] {
        [
            region(4),
            release(VM_START) == DONE,
            reserve(VM_START, 4) == reserved(VM_START),
            release(VM_START) == DONE,
        ]
    }

    /// A region that shares its first page with the last of another is refused, and one
    /// right after that passes.
    fn overlap() -> [bool; 5] {
        [
            reserve(VM_START, 4) == reserved(VM_START),
            reserve(page(3), 2) == refused(INVALID_STATE),
            reserve(page(4), 2) == reserved(page(4)),
            release(VM_START) == DONE,
            release(page(4)) == DONE,
        ]
    }

    /// A region from the end of the window on, one across it, a commit without a region
    /// and one across the end of a region, whose last page still has no memory.
    fn bounds() -> [bool; 7] {
        [
            reserve(VM_END, 1) == refused(INVALID_ARGUMENT),
            reserve(VM_END - PAGE, 2) == refused(INVALID_ARGUMENT),
            commit(VM_START, 1) == refused(INVALID_ARGUMENT),
            reserve(0, 4) == reserved(VM_START),
            commit(page(3), 2) == refused(INVALID_ARGUMENT),
            read_fault(page(3)) == (DATA_TRANSLATION, page(3)),
            release(VM_START) == DONE,
        ]
    }

    /// A page more than the limit of the root, 288, and that limit, which is beyond the
    /// cap, are refused and commit no page; the cap passes.
    fn page_limits() -> [bool; 6] {
        [
            reserve(0, 300) == reserved(VM_START),
            commit(VM_START, 289) == refused(OVERFLOW),
            commit(VM_START, 288) == refused(OVERFLOW),
            read_fault(VM_START) == (DATA_TRANSLATION, VM_START),
            commit(VM_START, CAP) == DONE,
            release(VM_START) == DONE,
        ]
    }

    /// The access to execute is refused, and without `READ` for that first; the page
    /// keeps its value, can be written and does not execute.
    fn no_execution() -> [bool; 7] {
        [
            region(1),
            mprotect(VM_START, 1, READ | WRITE | EXECUTE) == refused(PERMISSION_DENIED),
            mprotect(VM_START, 1, WRITE | EXECUTE) == refused(INVALID_ARGUMENT),
            holds(VM_START, 1, value(1)),
            write(VM_START, 1, |_| RETURNS),
            jump_fault(VM_START) == (INSTRUCTION_PERMISSION, VM_START),
            release(VM_START) == DONE,
        ]
    }

    /// Half of the cap, twice: the second time in the frames of the first.
    fn many_pages() -> [bool; 4] {
        [
            region(CAP / 2),
            release(VM_START) == DONE,
            region(CAP / 2),
            release(VM_START) == DONE,
        ]
    }

    /// A write to a page that can only be read, which changes nothing, and a jump into
    /// a page of returns, while it can be written and once it cannot.
    fn denied_accesses() -> [bool; 9] {
        let (word, code) = (VM_START + 8, page(1));
        [
            region(2),
            mprotect(VM_START, 1, READ) == DONE,
            write_fault(word) == (DATA_PERMISSION, word),
            holds(VM_START, 1, value(1)),
            write(code, 1, |_| RETURNS),
            jump_fault(code) == (INSTRUCTION_PERMISSION, code),
            mprotect(code, 1, READ) == DONE,
            jump_fault(code) == (INSTRUCTION_PERMISSION, code),
            release(VM_START) == DONE,
        ]
    }

    /// The accesses to the two pages in the middle of four after their decommit, with a
    /// jump beside the read and the write, and the use of the two others; then the
    /// reads of the first and the last of the four after the release.
    fn returned_pages() -> [bool; 10] {
        let (read, written, last) = (page(1) + 16, page(3) - 8, page(3));
        [
            region(4),
            decommit(page(1), 2) == DONE,
            read_fault(read) == (DATA_TRANSLATION, read),
            write_fault(written) == (DATA_TRANSLATION, written),
            jump_fault(page(1)) == (INSTRUCTION_TRANSLATION, page(1)),
            holds(VM_START, 1, value(1)) && holds(last, 1, value(1)),
            write(VM_START, 1, value(2)) && write(last, 1, value(2)),
            release(VM_START) == DONE,
            read_fault(VM_START) == (DATA_TRANSLATION, VM_START),
            read_fault(last) == (DATA_TRANSLATION, last),
        ]
    }

    /// A release of 256 pages that the image holds up at its first entry. Bits 1 and 2:
    /// its one result; and its 4 entries, beside the two calls about it and the later
    /// of the two that count. Bits 3 and 4: at least one interrupt between its first
    /// entry and its last, and no fewer up to the call after it. Then the first and the
    /// last page have no memory, and the same range takes as many pages of zeros.
    fn long_release() -> [bool; 9] {
        let filled = region(CAP);
        let before = call(STATE, 0, 0).1;
        call(HOLD, 0, 0);
        let results = release(VM_START);
        let (within, since) = call(HELD, 0, 0);
        let after = call(STATE, 0, 0).1;
        let last = page(CAP - 1);
        [
            filled,
            results == DONE,
            after - before == 4 + 3,
            within >= 1,
            since >= within,
            read_fault(VM_START) == (DATA_TRANSLATION, VM_START),
            read_fault(last) == (DATA_TRANSLATION, last),
            region(CAP),
            release(VM_START) == DONE,
        ]
    }

    /// As many regions as the table has, one more, and one in the place of the fourth;
    /// then a region of the whole window, and one more.
    fn region_limits() -> [bool; 8] {
        [
            (0..REGIONS).all(|index| reserve(0, 1) == reserved(page(index))),
            reserve(0, 1) == refused(OVERFLOW),
            release(page(3)) == DONE,
            reserve(0, 1) == reserved(page(3)),
            (0..REGIONS).all(|index| release(page(index)) == DONE),
            reserve(0, (VM_END - VM_START) / PAGE) == reserved(VM_START),
            reserve(0, 1) == refused(INVALID_STATE),
            release(VM_START) == DONE,
        ]
    }

    /// The start of the second region of the next two self-checks, of 100 pages, after
    /// a first one of 200.
    const SECOND: u64 = page(200);

    /// With 200 pages committed: 100 more are refused, have no memory and change no
    /// value of the 200; one page more than the cap leaves is refused, and what it
    /// leaves passes, and is given back.
    fn quota() -> [bool; 9] {
        let last = page(299);
        [
            region(200),
            reserve(0, 100) == reserved(SECOND),
            commit(SECOND, 100) == refused(OVERFLOW),
            read_fault(SECOND) == (DATA_TRANSLATION, SECOND),
            read_fault(last) == (DATA_TRANSLATION, last),
            holds(VM_START, 200, value(1)),
            commit(SECOND, CAP - 199) == refused(OVERFLOW),
            commit(SECOND, CAP - 200) == DONE,
            decommit(SECOND, CAP - 200) == DONE,
        ]
    }

    /// It goes on with the regions of [`quota`]: once 44 of the 200 pages are given back
    /// the same 100 pages pass, read 0 and keep their values, and so do the other 156.
    fn quota_returned() -> [bool; 5] {
        [
            decommit(page(156), 44) == DONE,
            fill(SECOND, 100, 2),
            holds(VM_START, 156, value(1)),
            release(VM_START) == DONE,
            release(SECOND) == DONE,
        ]
    }

    /// The program's entry, which `_start` calls.
    #[unsafe(no_mangle)]
    extern "C" fn root_main(_registers: u64, _stack: u64, _flags: u64) -> ! {
        check("first-region", &first_region());
        check("first-commit", &first_commit());
        check("unused-registers", &arguments(UNUSED));
        check("bad-arguments", &arguments(ILLEGAL));
        check("reserve", &reservations());
        check("commit", &committed());
        check("decommit", &decommitted());
        check("mprotect", &protected());
        check("release", &released());
        check("overlap", &overlap());
        check("bounds", &bounds());
        check("no-execution", &no_execution());
        check("many-pages", &many_pages());
        check("denied-accesses", &denied_accesses());
        check("returned-pages", &returned_pages());
        check("long-release", &long_release());
        check("page-limits", &page_limits());
        check("region-limits", &region_limits());
        check("quota", &quota());
        check("quota-returned", &quota_returned());
        finish()
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
