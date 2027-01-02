//! The EL0 test harness of krepi: the entry, the calls and the checks of
//! the root programs of the test images of the QEMU boot suite, which the
//! kernel of such an image enters at EL0 from its boot bundle.
//!
//! Feature: krepi.kernel.user-execution
//!
//! A root program starts at `_start`, the first byte of its code and the
//! root entry, which folds the registers `x0` to `x30` that the program
//! found into one value with OR and calls `root_main` of the program with
//! that value, the stack pointer and `NZCV`. The program reports through
//! `SVC #0` with the version 1 in `x7` and a diagnostic operation of the
//! test images in `x8`, the interface of the testing conventions: [`check`],
//! `0x8001`, gives the kernel a self-check, the mask of its failed checks in
//! `x0` and its name in `x1` and `x2`, and [`finish`], `0x8002`, ends the
//! case. A panic executes `BRK #0`, a user fault, for which the image writes a
//! failed self-check, so it fails the case for a child too, which ends alone. The
//! programs of the images whose root the core dispatches, and those of their
//! children, also make operations of the ABI, with the numbers and the statuses of
//! `krepi-abi`. `creation-child` and `roles` are programs of children, in the bundles
//! of their roots. The first registers of a child are 0, so its creator gives it a role
//! by its entry, one of a table at `_start`, 8 bytes each, and `root_main` gets that.
//!
//! The values of the address-space contract that a root reads, the layout of
//! the directory of the boot bundle among them, are repeated here, as user
//! space reaches the kernel workspace only through the ABI crate, which does
//! not give them. On the host the crate holds its pure
//! functions alone, with their tests.

#![cfg_attr(target_os = "none", no_std)]

mod image;

pub use image::{ENTRY_BYTES, HEADER_BYTES, images, le32, le64, load_segments};
use krepi_abi::{IMAGE_BASE, PROCESS_SLOT, THREAD_SLOT};

/// The page of the boot information of the root.
pub const BOOT_INFO: u64 = 0x40_0000_0000;
/// The top of the root's initial stack.
pub const ROOT_STACK_TOP: u64 = 0x40_0020_0000;
/// The pages of the root's initial stack, below its top.
pub const ROOT_STACK_PAGES: u64 = 16;
/// The start of the bundle window, where the root reads its boot bundle.
pub const BUNDLE_WINDOW: u64 = 0x40_0020_0000;
/// A page, 4 KiB.
pub const PAGE: u64 = 0x1000;
/// The access of a root's segment that executes, RX.
pub const RX: u64 = 1;
/// The access of a read-only root's segment, RO.
pub const RO: u64 = 2;
/// The access of a writable root's segment, RW.
pub const RW: u64 = 3;
/// The version of the ABI that `x7` holds at a call.
pub const VERSION: u64 = 1;
/// The diagnostic operation of the test images that writes a self-check.
pub const CHECK: u64 = 0x8001;
/// The diagnostic operation of the test images that ends the case.
pub const FINISH: u64 = 0x8002;
/// The diagnostic operation of the test image `el0-processes` whose
/// registers the kernel checks before it lets the other process run.
pub const REGISTERS: u64 = 0x8003;
/// The diagnostic operation that lets the other process run.
pub const YIELD: u64 = 0x8004;
/// The diagnostic operation whose entry the kernel writes as a record.
pub const RECORD: u64 = 0x8005;
/// The diagnostic operation that arms the timer, whose registers the test
/// image `el0-processes` checks first and whose `x0`, in `context-switch`,
/// is the address of the branch to itself in which the process waits.
pub const SPIN: u64 = 0x8006;
/// The diagnostic operation that blocks until the other process completes
/// it.
pub const BLOCK: u64 = 0x8007;
/// The diagnostic operation that completes the blocked call of the other
/// process with `x0` and `x1`.
pub const COMPLETE: u64 = 0x8008;
/// The diagnostic operation that runs a process of the role `x0` and blocks
/// until its user fault, whose record it returns.
pub const RUN: u64 = 0x8009;
/// The diagnostic operation that ends the process.
pub const EXIT: u64 = 0x800a;
/// The diagnostic operation that returns the address of the kernel
/// sentinel.
pub const SENTINEL: u64 = 0x800b;
/// The diagnostic operation of the test image `context-switch` that writes
/// the number of the calling process into `x0` and 0 into `x1` to `x5`,
/// and a value of no round into `TPIDRRO_EL0` of its saved context.
pub const NUMBER: u64 = 0x800c;
/// The diagnostic operation of the test image `context-validate` after
/// which the image changes the saved context of the calling process, unless
/// that is the control, so that `validate` refuses it at the return.
pub const REFUSE: u64 = 0x800d;
/// The diagnostic operation of the test images whose root the core dispatches
/// that gives in `x0` 0 while the root has its value of `TTBR0_EL1`, and else 1,
/// and in `x1` the number of the entries of the calling thread by an `SVC` so far,
/// this one among them.
pub const STATE: u64 = 0x800e;
/// The diagnostic operation of the test images whose root the core dispatches
/// that gives in `x1` the numbers of the allocated slots of the pools of
/// processes, threads, endpoints and notifications, each in 16 bits, from bit 0
/// on, and in `x2` those of the pages in use, in 32 bits, and of the capabilities and the
/// ASIDs, in 16 bits each.
pub const COUNTS: u64 = 0x800f;
/// The diagnostic operation of the test image `vm` that lets the image take the next
/// data or instruction fault of the program by the translation or by the access,
/// after which the program goes on.
pub const ARM: u64 = 0x8010;
/// The diagnostic operation of the test image `vm` that gives in `x0` the cause of
/// the fault taken since [`ARM`], from [`DATA_TRANSLATION`] on, and in `x1` its
/// address, and 0 in both for none.
pub const FAULT: u64 = 0x8011;
/// The diagnostic operation of the test image `vm` that has the image hold up the next
/// `release` at its first entry, until the budget of the thread is used up. In the image
/// `process-end` it begins the record of the next kill by a child, which the image holds up
/// before its second step, or for `x0` 1 before each after the first until the root has read both
/// the state and the fault. `x1` is 1 for a target that changes its word all the time.
pub const HOLD: u64 = 0x8012;
/// The diagnostic operation of the test image `vm` that gives in `x0` the number of
/// the interrupts from the first entry of the release that [`HOLD`] chose to its last
/// entry, and in `x1` those from the first entry to this call. In the image `process-end` it
/// gives the record of that kill: in `x0` bit 0 for a word that changed after it and bit 1 for
/// one that did not become 0, in `x1` the steps, in `x2` the entries of the threads with a
/// word, in `x3` the calls of the first of them and in `x4` its thread and its process slot, the
/// second from bit 32 on; and in `x5` the time of the last interrupt if the timer was set to `x0`.
pub const HELD: u64 = 0x8013;
/// The diagnostic operation of the test image `budget-schedule` that gives the entry
/// from EL0 before this one: in `x0` twice the number of the thread, 0 for the root and
/// the role for a child, plus 1 for an interrupt, and in `x1` the deadline of its dispatch;
/// and for a role in `x0` the number of the calls of that child so far in `x0`.
pub const LAST: u64 = 0x8014;
/// The diagnostic operation of the test image `budget-schedule` that judges the schedule
/// of whole periods, anew for `x0` 1: it gives in `x0` 1 once every check holds or 10 s
/// have passed, and in `x1` 1 once the caller has run beyond its budget in a period.
pub const WATCH: u64 = 0x8015;
/// In the image `process-faults`, has the next call, which blocks, arm a software step.
pub const STEP: u64 = 0x8016;
/// In that image, misaligns the saved stack pointer of the caller, which the kernel refuses.
pub const SPOIL: u64 = 0x8017;
/// In that image, gives the address and the value of a word that EL0 cannot write.
pub const WORD: u64 = 0x8018;
/// In that image and in `process-end`, writes the self-checks `ended-threads` and `stack-depth`.
pub const DEPTH: u64 = 0x8019;
/// In the image `process-end`, gives the image the address of a word that the caller changes
/// whenever it runs, which the image reads at each step of a kill; 0 in `x0` when it has it.
pub const MARK: u64 = 0x801a;
/// In that image, writes the record `CASXI_SETTLE`: the waits that one transition has ended, its
/// ticks when it ends one alone, and those for all.
pub const SETTLED: u64 = 0x801b;
/// The role of the client in the program `roles`, a place in the table of entries.
pub const CLIENT: u64 = 1;
/// The role of the waiter.
pub const WAITER: u64 = 2;
/// The role that calls the root with the number of the call, over and over.
pub const COUNTER: u64 = 3;
/// The role that exits with the largest code, after the refusal of a larger one.
pub const EXITING: u64 = 4;
/// The role that makes the call [`SPOIL`].
pub const SPOILED: u64 = 5;
/// The role that exits at once, for a step before its first instruction.
pub const STEPPED: u64 = 6;
/// The role that kills the process of the capability in its slot 2.
pub const KILLER: u64 = 7;
/// The first of ten roles that are code at their entry in the table, each with a fault: a
/// read below the stack; a jump to the stack, to [`UNMAPPED`] and to an address that is no
/// multiple of 4; an undefined instruction; a read of `PMCCNTR_EL0`; `BRK #0x76`; `HVC #0`;
/// `BRK #1`, that of an abort of a Rust program; and a write to the word of [`WORD`].
pub const FAULTING: u64 = 8;
/// The role that makes objects, commits pages and marks a word, and then works. After the code
/// of the last fault, of two places.
pub const TARGET: u64 = 19;
/// The role that does only what the replies to its calls to the root ask for.
pub const WORKER: u64 = 20;
/// The role that kills the process of the capability in its slot 2 and exits with 0 if that passed.
pub const ENDER: u64 = 21;
/// What a reply asks of a worker, beside the numbers of operations: to spin for ever for the
/// argument 0, and else for 10 ms after a sleep until then.
pub const BUSY: u64 = 1 << 16;
/// To create a child, unless the low 8 bits of the argument are 0, from the image whose number
/// is in the others, and to wait then.
pub const PARENT: u64 = 1 << 17;
/// The first word of a call that asks for the segment of a child whose number is the second.
pub const SEGMENT: u64 = u64::MAX;
/// The last page of the addresses of EL0, which nothing maps.
pub const UNMAPPED: u64 = 0x7f_ffff_f000;
/// The two words of a call, which the reply gives in the other order.
pub const WORDS: [u64; 2] = [0x5741_4954, 0x4341_4c4c_0000_0001];
/// Two bits of a notification.
pub const BITS: u64 = 1 << 63 | 1;
/// The cause of a fault of an access to a page without a mapping.
pub const DATA_TRANSLATION: u64 = 1;
/// The cause of a fault of an access that its page does not allow.
pub const DATA_PERMISSION: u64 = 2;
/// The cause of a fault of a fetch from a page without a mapping.
pub const INSTRUCTION_TRANSLATION: u64 = 3;
/// The cause of a fault of a fetch from a page that does not execute.
pub const INSTRUCTION_PERMISSION: u64 = 4;
/// The start of the window for private memory, that of the contract of the VM
/// component.
pub const VM_START: u64 = 0x40_4000_0000;
/// The end of that window.
pub const VM_END: u64 = 0x40_8000_0000;
/// What an `SVC` that is not a call gets in `x0`; no status of the ABI.
pub const NOT_A_CALL: u64 = u64::MAX;
/// What the test image `context-validate` returns for a field of a fault
/// record that the record does not hold: an exception class or an address.
pub const NONE: u64 = u64::MAX;
/// The FPCR of a new thread, `DEFAULT_FPCR` of the context contract.
pub const DEFAULT_FPCR: u64 = 0;
/// The handle of the root's process, which the root has from its boot.
pub const ROOT: u64 = handle(PROCESS_SLOT, 1);
/// The handle of the root's thread, which it has from its boot too.
pub const THREAD: u64 = handle(THREAD_SLOT, 1);

/// The words of the record of a round of the test image `context-switch`:
/// `x0` to `x30` at their numbers, `SP_EL0`, `NZCV`, `TPIDR_EL0`,
/// `TPIDRRO_EL0`, FPCR and FPSR from [`ROUND_SP`], a word 0, and `q0` to
/// `q31` from [`ROUND_Q`], each as its low and then its high 64 bits.
pub const ROUND_WORDS: usize = 102;
/// The word of `SP_EL0` in the record of a round.
pub const ROUND_SP: usize = 31;
/// The word of `NZCV`.
pub const ROUND_NZCV: usize = 32;
/// The word of `TPIDR_EL0`.
pub const ROUND_TPIDR: usize = 33;
/// The word of `TPIDRRO_EL0`.
pub const ROUND_TPIDRRO: usize = 34;
/// The word of FPCR.
pub const ROUND_FPCR: usize = 35;
/// The word of FPSR.
pub const ROUND_FPSR: usize = 36;
/// The word of the low 64 bits of `q0`, at 16 bytes from the start of the
/// record, as an `STP` of two Q registers needs.
pub const ROUND_Q: usize = 38;
/// The bits of FPCR that a round sets, those that the Cortex-A76 has: FZ16,
/// RMode, FZ, DN and AHP.
const FPCR_BITS: [u32; 6] = [19, 22, 23, 24, 25, 26];
/// The bits of FPSR that a round sets, the cumulative flags: IOC, DZC, OFC,
/// UFC, IXC, IDC and QC.
const FPSR_BITS: [u32; 7] = [0, 1, 2, 3, 4, 7, 27];

/// The value of word `item` of round `round` of process `process` in the
/// test image `context-switch`, which the test image computes by the same
/// formula for `TPIDRRO_EL0`: `0x5c` in the top byte, the process, the
/// round and the item in the fields below it, and 36 bits mixed from them.
pub const fn round_word(process: u64, round: u64, item: u64) -> u64 {
    let mixed = (item ^ round << 7 ^ process << 13).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 28;
    0x5c00_0000_0000_0000
        | (process & 0xf) << 52
        | (round & 0xff) << 44
        | (item & 0xff) << 36
        | mixed
}

/// The bits of `bits` set from the low bits of `value`, in order.
fn spread(value: u64, bits: &[u32]) -> u64 {
    (bits.iter().enumerate()).fold(0, |word, (index, bit)| word | (value >> index & 1) << bit)
}

/// The record of round `round` of process `process` in the test image
/// `context-switch`, the values with which the round loads the registers
/// and which it compares after the switch back: [`round_word`] of each
/// word, but `SP_EL0`, 16-aligned in the stack below the frames of the
/// program, `NZCV`, FPCR and FPSR, with values of the round in the bits
/// that they hold, and the word 0; in an even round, which ends with
/// `YIELD`, `x7` and `x8` hold the version and the operation.
pub fn round_record(process: u64, round: u64) -> [u64; ROUND_WORDS] {
    let (process, round) = (process & 1, round & 63);
    let mut record: [u64; ROUND_WORDS] =
        core::array::from_fn(|item| round_word(process, round, item as u64));
    record[ROUND_SP] = ROOT_STACK_TOP - 0x8000 - 16 * (64 * process + round);
    record[ROUND_NZCV] = ((round + 8 * process + 1) & 0xf) << 28;
    record[ROUND_FPCR] = spread(7 * round + 13 * process + 1, &FPCR_BITS);
    record[ROUND_FPSR] = spread(5 * round + 11 * process + 1, &FPSR_BITS);
    record[ROUND_FPSR + 1] = 0;
    if round.is_multiple_of(2) {
        (record[7], record[8]) = (VERSION, YIELD);
    }
    record
}

/// The value of the register `x<register>` of a process of the role `role`
/// at the calls whose registers the kernel checks.
pub const fn pattern(role: u64, register: u64) -> u64 {
    0x5a00_0000_0000_0000 | role << 40 | register << 32 | (0xa500 + register)
}

/// The flags `NZCV` of a process of the role `role` at those calls: N and
/// C for an even role, Z and V for an odd one.
pub const fn flags(role: u64) -> u64 {
    if role.is_multiple_of(2) {
        0xa000_0000
    } else {
        0x5000_0000
    }
}

/// The handle of the slot `slot` of a capability table at the generation
/// `generation`.
pub const fn handle(slot: u64, generation: u64) -> u64 {
    generation << 16 | slot
}

/// The registers of a call that ends with `status` and no result.
pub const fn ended(status: u64) -> [u64; 6] {
    [status, 0, 0, 0, 0, 0]
}

/// The shares of a [`TARGET`] with `tasks` - 1 generations below it, one child in each: of
/// pages and of objects, as `spawn_begin` takes them. Each has 4 endpoints and notifications
/// and 3 pages, and its image at most 8 private ones.
pub const fn shares(tasks: u64) -> [u64; 2] {
    let objects = 4 * tasks;
    let pages = (2 * objects) << 32 | objects;
    [pages, objects << 42 | objects << 21 | (tasks - 1)]
}

/// The segment of `spawn_segment` in the two words of a reply.
pub const fn pack([offset, file, address, memory, flags]: [u64; 5]) -> [u64; 2] {
    [
        offset << 32 | file,
        (address - IMAGE_BASE) << 32 | memory | flags,
    ]
}

/// The arguments of [`pack`] again, whose size in memory is a multiple of a page.
pub const fn unpack([first, second]: [u64; 2]) -> [u64; 5] {
    let (low, memory) = (u32::MAX as u64, 0xffff_f000);
    let address = IMAGE_BASE + (second >> 32);
    [
        first >> 32,
        first & low,
        address,
        second & memory,
        second & 0xfff,
    ]
}

/// The four counts of the result `word` of [`COUNTS`].
pub fn counts_of(word: u64) -> [u64; 4] {
    core::array::from_fn(|pool| word >> (16 * pool) & 0xffff)
}

/// The two words of the name of a self-check: its at most 16 ASCII bytes,
/// little-endian, padded with zero bytes.
///
/// # Panics
///
/// Panics when the name has more than 16 bytes.
pub const fn name_words(name: &str) -> [u64; 2] {
    let bytes = name.as_bytes();
    assert!(bytes.len() <= 16, "a self-check name has at most 16 bytes");
    let mut words = [0; 2];
    let mut index = 0;
    while index < bytes.len() {
        words[index / 8] |= (bytes[index] as u64) << (8 * (index % 8));
        index += 1;
    }
    words
}

/// The mask of the failed checks of `held`, at most 64: bit `i` is set
/// when check `i` did not hold.
pub fn failures(held: &[bool]) -> u64 {
    (held.iter().take(64).enumerate())
        .filter(|(_, held)| !**held)
        .fold(0, |mask, (bit, _)| mask | 1 << bit)
}

/// A root's segment of a directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    /// The access: [`RX`], [`RO`] or [`RW`].
    pub access: u64,
    /// The start of its bytes in the bundle.
    pub offset: u64,
    /// Its bytes in the bundle.
    pub file_bytes: u64,
    /// Its bytes in memory.
    pub memory_bytes: u64,
    /// Its address.
    pub address: u64,
}

impl Segment {
    /// Whether `address` lies in the memory of the segment.
    pub fn holds(&self, address: u64) -> bool {
        address >= self.address && address - self.address < self.memory_bytes
    }
}

/// The root's segments of the bundle `bundle`, which starts with its
/// directory: each entry of kind 1, in order.
pub fn segments(bundle: &[u8]) -> impl Iterator<Item = Segment> + '_ {
    (0..le32(bundle, 12))
        .map(|index| HEADER_BYTES + ENTRY_BYTES * index)
        .filter(|&at| le32(bundle, at) == 1)
        .map(|at| Segment {
            access: le32(bundle, at + 4),
            offset: le64(bundle, at + 8),
            file_bytes: le64(bundle, at + 16),
            memory_bytes: le64(bundle, at + 24),
            address: le64(bundle, at + 32),
        })
}

/// The checks of `first-registers` for the OR of `x0` to `x30`, the stack
/// pointer and `NZCV` at the first instruction: all registers 0, the stack
/// pointer the stack top and the flags clear.
pub fn first_registers(registers: u64, stack: u64, flags: u64) -> [bool; 3] {
    [registers == 0, stack == ROOT_STACK_TOP, flags == 0]
}

/// The checks of `boot-information` for the first 64 bytes `info` of the
/// boot information and the bundle `bundle`: its magic `KREPIBI1`, the
/// version 1, no initial capability, its bytes, the bundle window, the
/// bytes and the entry count of the bundle, the offset of the capability
/// table and its reserved bytes 0.
pub fn boot_information(info: &[u8], bundle: &[u8]) -> [bool; 8] {
    [
        info.get(..8) == Some(&b"KREPIBI1"[..]),
        le32(info, 8) == 1,
        le32(info, 12) == 0,
        le64(info, 16) == HEADER_BYTES,
        le64(info, 24) == BUNDLE_WINDOW,
        le64(info, 32) == bundle.len() as u64,
        le32(info, 40) == le32(bundle, 12),
        le32(info, 44) == HEADER_BYTES && info.get(48..64).is_some_and(|b| b == [0; 16]),
    ]
}

/// The checks of `bundle-directory` for the bundle `bundle` and the
/// address `entry` of `_start`: its magic `KREPIBB1`, the version 1, the
/// bytes of the directory for its entries, its own bytes, a page multiple,
/// the root entry `entry`, and an RX segment that holds it.
pub fn bundle_directory(bundle: &[u8], entry: u64) -> [bool; 6] {
    let count = le32(bundle, 12);
    [
        bundle.get(..8) == Some(&b"KREPIBB1"[..]),
        le32(bundle, 8) == 1,
        count > 0 && le64(bundle, 16) == HEADER_BYTES + ENTRY_BYTES * count,
        le64(bundle, 24) == bundle.len() as u64 && le64(bundle, 24).is_multiple_of(PAGE),
        le64(bundle, 32) == entry,
        segments(bundle).any(|segment| segment.access == RX && segment.holds(entry)),
    ]
}

/// Whether `memory`, the memory of `segment`, holds the bytes of the
/// segment in `bundle` and zeros after them.
pub fn loaded(bundle: &[u8], segment: &Segment, memory: &[u8]) -> bool {
    let (offset, file) = (segment.offset as usize, segment.file_bytes as usize);
    let bytes = bundle.get(offset..).and_then(|rest| rest.get(..file));
    memory.len() as u64 == segment.memory_bytes
        && bytes.is_some_and(|bytes| memory.get(..file) == Some(bytes))
        && memory.iter().skip(file).all(|&byte| byte == 0)
}

#[cfg(target_os = "none")]
mod bare {
    use super::{ARM, BUNDLE_WINDOW, CHECK, COUNTS, FAULT, FINISH, HEADER_BYTES, IMAGE_BASE, PAGE};
    use super::{ROOT, THREAD, VERSION, VM_END, VM_START, counts_of, ended, failures};
    use super::{images, le64, load_segments, name_words};
    use core::arch::{asm, global_asm};
    use core::ptr::{read_volatile, with_exposed_provenance_mut, write_volatile};
    use krepi_abi::operation::{CALL, CLOSE, COMMIT, CREATE_ENDPOINT, DERIVE, RECEIVE};
    use krepi_abi::operation::{RELEASE, REPLY, RESERVE, SIGNAL, SPAWN_BEGIN, SPAWN_COMMIT};
    use krepi_abi::operation::{SPAWN_GRANT, SPAWN_SEGMENT, WAIT, WAIT_SET_ADD};
    use krepi_abi::operation::{WAIT_SET_REMOVE, WAIT_SET_WAIT};
    use krepi_abi::right::{CONTROL, CREATE, GRANT, OBSERVE, REVOKE};
    use krepi_abi::status::OK;

    // The root entry: the OR of x0 to x30 into x30, which the first ORR
    // reads as it is, then `root_main(registers, sp, nzcv)`, which does not
    // return. No instruction before the `MRS` changes the flags.
    // An entry of the table gives its role in place of that OR.
    // From the role 8 to 17 it is the code of the role, of 8 bytes, and of 16 for the last one.
    global_asm!(
        r#"
        .section .text.start, "ax"
        .global _start
        .type _start, %function
    _start:
        b 1f
        nop
        .irp role, 1, 2, 3, 4, 5, 6, 7
        mov x0, #\role
        b 2f
        .endr
        sub x10, sp, #4, lsl #12; ldr x0, [x10, #-8]
        sub x10, sp, #16; br x10
        mov x10, #{unmapped}; br x10
        adr x10, . + 2; br x10
        udf #0; nop
        mrs x0, pmccntr_el0; nop
        brk #0x76; nop
        hvc #0; nop
        brk #1; nop
        mov x7, #{version}; mov x8, #{word}
        svc #0; str xzr, [x0]
        .irp role, 19, 20, 21
        mov x0, #\role
        b 2f
        .endr
    1:
        .irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29
        orr x30, x30, x\n
        .endr
        mov x0, x30
    2:
        mov x1, sp
        mrs x2, nzcv
        bl root_main
        brk #1
        .size _start, . - _start
        "#,
        unmapped = const super::UNMAPPED, version = const super::VERSION, word = const super::WORD
    );

    /// Gives the kernel the self-check `name` with the failed checks of
    /// `held`, and returns after the kernel wrote it.
    ///
    /// # Panics
    ///
    /// Panics when the name has more than 16 bytes.
    pub fn check(name: &str, held: &[bool]) {
        let [low, high] = name_words(name);
        // SAFETY: the call passes its values in registers and changes no
        // memory of the program; the kernel returns after the `SVC` with
        // every register as the call left it, of which `x0` is declared
        // clobbered for the results of later operations.
        unsafe {
            asm!(
                "svc #0",
                inlateout("x0") failures(held) => _,
                in("x1") low,
                in("x2") high,
                in("x7") VERSION,
                in("x8") CHECK,
                options(nostack),
            );
        }
    }

    /// The diagnostic call `operation` with `x0` and `x1`: the `x0` and `x1`
    /// that the kernel returns.
    pub fn call(operation: u64, x0: u64, x1: u64) -> (u64, u64) {
        let (first, second);
        // SAFETY: the call passes its values in registers and changes no
        // memory of the program; the kernel returns after the `SVC` with
        // every register as the call left it but `x0` and `x1`.
        unsafe {
            asm!(
                "svc #0",
                inlateout("x0") x0 => first,
                inlateout("x1") x1 => second,
                in("x7") VERSION,
                in("x8") operation,
                options(nostack),
            );
        }
        (first, second)
    }

    /// The call `SVC #IMMEDIATE` with `registers` in `x0` to `x8`: the `x0` to
    /// `x5` that the kernel returns.
    pub fn svc<const IMMEDIATE: u16>(registers: [u64; 9]) -> [u64; 6] {
        let [mut x0, mut x1, mut x2, mut x3, mut x4, mut x5, x6, x7, x8] = registers;
        // SAFETY: no operation that the kernel has reads or writes an object of the
        // program or its stack by a call. Those on private memory change the pages
        // of a window in which no object lies, and without `nomem` the compiler
        // moves no access to them across the call. The kernel returns after the
        // `SVC` with every register as the call left it but `x0` to `x5`.
        unsafe {
            asm!(
                "svc #{immediate}",
                immediate = const IMMEDIATE,
                inlateout("x0") x0,
                inlateout("x1") x1,
                inlateout("x2") x2,
                inlateout("x3") x3,
                inlateout("x4") x4,
                inlateout("x5") x5,
                in("x6") x6,
                in("x7") x7,
                in("x8") x8,
                options(nostack),
            );
        }
        [x0, x1, x2, x3, x4, x5]
    }

    /// The call of the operation `operation` of the ABI with `x0` to `x4`, and 0
    /// in `x5` and `x6`: the `x0` to `x5` that the kernel returns.
    pub fn operate(operation: u64, [x0, x1, x2, x3, x4]: [u64; 5]) -> [u64; 6] {
        svc::<0>([x0, x1, x2, x3, x4, 0, 0, VERSION, operation])
    }

    /// The `call` of `endpoint` with the transfer of a source by its rights and mode.
    pub fn ipc_call(endpoint: u64, words: [u64; 2], deadline: u64, transfer: [u64; 2]) -> [u64; 6] {
        let ([x1, x2], [x4, x5]) = (words, transfer);
        svc::<0>([endpoint, x1, x2, deadline, x4, x5, 0, VERSION, CALL])
    }

    /// The `receive` from `endpoint` until `deadline`, into two slots.
    pub fn receive(endpoint: u64, deadline: u64, reply: u64, transfer: u64) -> [u64; 6] {
        operate(RECEIVE, [endpoint, deadline, reply, transfer, 0])
    }

    /// The `reply` to the call of the capability `reply` with two words.
    pub fn reply(reply: u64, [word0, word1]: [u64; 2]) -> [u64; 6] {
        operate(REPLY, [reply, word0, word1, 0, 0])
    }

    /// The `signal` of `bits` to `notification`.
    pub fn signal(notification: u64, bits: u64) -> [u64; 6] {
        operate(SIGNAL, [notification, bits, 0, 0, 0])
    }

    /// The `wait` on `notification` until `deadline`.
    pub fn wait(notification: u64, deadline: u64) -> [u64; 6] {
        operate(WAIT, [notification, deadline, 0, 0, 0])
    }

    /// The `wait_set_add` of `source` at `position`.
    pub fn wait_set_add(position: u64, source: u64) -> [u64; 6] {
        operate(WAIT_SET_ADD, [position, source, 0, 0, 0])
    }

    /// The `wait_set_remove` at `position`.
    pub fn wait_set_remove(position: u64) -> [u64; 6] {
        operate(WAIT_SET_REMOVE, [position, 0, 0, 0, 0])
    }

    /// The `wait_set_wait` until `deadline`.
    pub fn wait_set_wait(deadline: u64) -> [u64; 6] {
        operate(WAIT_SET_WAIT, [deadline, 0, 0, 0, 0])
    }

    /// A child to create.
    pub struct Child<'g> {
        /// Its place in the table of entries.
        pub role: u64,
        /// The slot of its creator for the capability to it, before that for its thread.
        pub slot: u64,
        /// Its class.
        pub class: u64,
        /// Its budgets of the three classes, from the highest.
        pub budgets: [u64; 3],
        /// The registers `page_shares` and `object_shares`.
        pub shares: [u64; 2],
        /// The arguments of each `spawn_grant`.
        pub grants: &'g [[u64; 5]],
    }

    impl Child<'_> {
        /// Creates the child from the image `image` with `segments`, the arguments of each
        /// `spawn_segment`: the handles of its process and its thread, or none.
        pub fn create(
            &self,
            image: u64,
            mut segments: impl Iterator<Item = [u64; 5]>,
        ) -> Option<[u64; 2]> {
            let slots = self.slot | (self.slot + 1) << 16 | 31 << 32 | 15 << 37;
            let passes = |operation, arguments| operate(operation, arguments) == ended(OK);
            let ([pages, objects], [x3, x4, x5]) = (self.shares, self.budgets);
            let begun = passes(SPAWN_BEGIN, [ROOT, slots, pages, objects, image]);
            let loaded = begun && segments.all(|segment| passes(SPAWN_SEGMENT, segment));
            let mut grants = self.grants.iter();
            let granted = loaded && grants.all(|grant| passes(SPAWN_GRANT, *grant));
            let (entry, classes) = (IMAGE_BASE + 8 * self.role, self.class | self.class << 8);
            let commit = [ROOT, entry, classes, x3, x4, x5, 0, VERSION, SPAWN_COMMIT];
            let [status, process, thread, ..] = if granted {
                svc::<0>(commit)
            } else {
                [u64::MAX; 6]
            };
            (status == OK).then_some([process, thread])
        }
    }

    /// The first image of the bundle, that of the children, with its number.
    pub fn first_image() -> (u64, &'static [u8]) {
        // SAFETY: the window is not at 0. The kernel maps the bundle there, from its
        // directory, for reads at EL0, with the bytes that its header gives, which are then
        // at most `isize::MAX`, and nothing writes it.
        let bundle = unsafe {
            let header = mapped(BUNDLE_WINDOW, HEADER_BYTES);
            mapped(BUNDLE_WINDOW, le64(header, 24))
        };
        images(bundle).next().expect("an image")
    }

    /// Creates a [`Child`] from the first image, or panics. Its one share is that of private
    /// pages of its image.
    pub fn spawn(role: u64, slot: u64, class: u64, budgets: [u64; 3], grants: &[[u64; 5]]) {
        let (image, file) = first_image();
        let child = Child {
            role,
            slot,
            class,
            budgets,
            shares: [8 << 32, 0],
            grants,
        };
        assert!(child.create(image, load_segments(file)).is_some());
    }

    /// The time `parts` times 5 ms from now.
    pub fn later(parts: u64) -> u64 {
        let (now, _, frequency) = counter();
        now + parts * frequency / 200
    }

    /// The numbers of the allocated slots of the pools of processes, threads,
    /// endpoints and notifications.
    pub fn counts() -> [u64; 4] {
        counts_of(operate(COUNTS, [0; 5])[1])
    }

    /// Whether the call that gave `results` passed with the handle in `x1`, and
    /// the close of that capability passes.
    fn made(results: [u64; 6]) -> bool {
        results[0] == OK && operate(CLOSE, [results[1], 0, 0, 0, 0]) == [0; 6]
    }

    /// Whether a derivation with every right passes from [`ROOT`] and from
    /// [`THREAD`], each into slot 254 of the table, which is empty again after it.
    pub fn first_handles() -> [bool; 2] {
        let thread = OBSERVE | CONTROL | GRANT | REVOKE;
        [(ROOT, thread | CREATE), (THREAD, thread)]
            .map(|(source, rights)| made(operate(DERIVE, [source, rights, 254, 0, 0])))
    }

    /// Reports the self-check `root-handles`. Bits 0 and 1 are those of
    /// [`first_handles`]. Bit 2: the root creates an endpoint by the right of
    /// [`ROOT`], bound to [`THREAD`], so these are its own process and a thread.
    pub fn check_root_handles() {
        let [process, thread] = first_handles();
        let bound = made(operate(CREATE_ENDPOINT, [ROOT, THREAD, 254, 0, 0]));
        check("root-handles", &[process, thread, bound]);
    }

    /// Ends the case: the kernel writes `CASXI_RESUMED` and halts.
    pub fn finish() -> ! {
        // SAFETY: the call passes its values in registers and does not
        // return.
        unsafe { asm!("svc #0", in("x7") VERSION, in("x8") FINISH, options(noreturn, nostack)) }
    }

    /// The `length` bytes of the root's address space from `address`.
    ///
    /// # Safety
    ///
    /// `address` is not zero and `length` is at most `isize::MAX`; the
    /// kernel maps the bytes for reads at EL0, and nothing writes them while
    /// the slice lives.
    pub unsafe fn mapped(address: u64, length: u64) -> &'static [u8] {
        let start = core::ptr::with_exposed_provenance::<u8>(address as usize);
        // SAFETY: the caller states that the address is not zero, the
        // length at most `isize::MAX`, and the bytes mapped and not written
        // while the slice lives.
        unsafe { core::slice::from_raw_parts(start, length as usize) }
    }

    /// Two reads of the virtual counter in order, and its frequency.
    pub fn counter() -> (u64, u64, u64) {
        let (first, second, frequency): (u64, u64, u64);
        // SAFETY: the reads change no memory and no register but their
        // outputs; the kernel gives EL0 the virtual counter.
        unsafe {
            asm!(
                "isb",
                "mrs {first}, cntvct_el0",
                "isb",
                "mrs {second}, cntvct_el0",
                "mrs {frequency}, cntfrq_el0",
                first = out(reg) first,
                second = out(reg) second,
                frequency = out(reg) frequency,
                options(nomem, nostack, preserves_flags),
            );
        }
        (first, second, frequency)
    }

    /// The value that [`round_trip`] writes.
    const WRITTEN: u64 = 0x5752_4954_5445_4e21;

    /// Whether the value at `pointer` is `value`, and another one after the
    /// function writes that there.
    ///
    /// # Safety
    ///
    /// `pointer` is valid for reads and writes and nothing else uses it.
    pub unsafe fn round_trip(pointer: *mut u64, value: u64) -> bool {
        // SAFETY: as the caller states.
        unsafe {
            let read = read_volatile(pointer);
            write_volatile(pointer, WRITTEN);
            read == value && read_volatile(pointer) == WRITTEN
        }
    }

    /// The results of a call that reserves a region from `start` on.
    pub const fn reserved(start: u64) -> [u64; 6] {
        [OK, start, 0, 0, 0, 0]
    }

    /// The `reserve` of `pages` pages at `address`, or where the kernel chooses for 0.
    pub fn reserve(address: u64, pages: u64) -> [u64; 6] {
        operate(RESERVE, [address, pages, 0, 0, 0])
    }

    /// The `commit` of `pages` pages from `address` on.
    pub fn commit(address: u64, pages: u64) -> [u64; 6] {
        operate(COMMIT, [address, pages, 0, 0, 0])
    }

    /// The `release` of the region at `address`.
    pub fn release(address: u64) -> [u64; 6] {
        operate(RELEASE, [address, 0, 0, 0, 0])
    }

    /// The word at `address`, as a pointer.
    ///
    /// # Panics
    ///
    /// Panics when it is not a word of the window for private memory.
    fn word(address: u64) -> *mut u64 {
        assert!((VM_START..VM_END).contains(&address) && address.is_multiple_of(8));
        with_exposed_provenance_mut(address as usize)
    }

    /// The addresses of the words of `pages` pages from `start` on.
    fn words(start: u64, pages: u64) -> impl Iterator<Item = u64> {
        (start..start + pages * PAGE).step_by(8)
    }

    /// Whether each word of the `pages` pages of private memory from `start` on holds
    /// what `value` gives for its address. A page that is not committed is a user
    /// fault, which ends the case.
    pub fn holds(start: u64, pages: u64, value: impl Fn(u64) -> u64) -> bool {
        // SAFETY: `word` gives the address of a word of the window for private memory,
        // in which no object of the program lies. The program names pages that it has
        // committed; at any other the access is the user fault that ends the case.
        words(start, pages).all(|at| unsafe { read_volatile(word(at)) } == value(at))
    }

    /// Writes what `value` gives for its address into each word of the `pages` pages of
    /// private memory from `start` on, and then tells whether each still holds it.
    pub fn write(start: u64, pages: u64, value: impl Fn(u64) -> u64) -> bool {
        for at in words(start, pages) {
            // SAFETY: as in `holds`; a page that may only be read is such a fault too.
            unsafe { write_volatile(word(at), value(at)) }
        }
        holds(start, pages, value)
    }

    /// The cause and the address of the fault that the test image `vm` takes in
    /// `access`, 0 for none.
    fn taken(access: impl FnOnce()) -> (u64, u64) {
        call(ARM, 0, 0);
        access();
        call(FAULT, 0, 0)
    }

    /// The fault of a read of the word of private memory at `address`.
    pub fn read_fault(address: u64) -> (u64, u64) {
        // SAFETY: as in `holds`. The image goes on after the one instruction, and what
        // it loads is not used.
        taken(|| unsafe {
            asm!("ldr {0}, [{0}]", inout(reg) word(address) => _, options(nostack, readonly));
        })
    }

    /// The fault of a write of 0 to the word of private memory at `address`.
    pub fn write_fault(address: u64) -> (u64, u64) {
        // SAFETY: as in `read_fault`.
        taken(|| unsafe {
            asm!("str xzr, [{0}]", in(reg) word(address), options(nostack));
        })
    }

    /// The fault of a call of the code at `address` in private memory, whose first
    /// instruction is `RET` where the page can be read.
    pub fn jump_fault(address: u64) -> (u64, u64) {
        // SAFETY: the image goes on at the return address of the call, the instruction
        // after it. Without a fault the `RET` does, and neither changes a register but
        // `x30`.
        taken(|| unsafe {
            asm!("blr {0}", in(reg) word(address), out("x30") _, options(nostack));
        })
    }

    /// Ends the program with a user fault, `BRK #2`, which no panic makes and for
    /// which the core halts when the program is the root.
    pub fn fault() -> ! {
        loop {
            // SAFETY: the breakpoint changes no memory; the kernel does not
            // return after it.
            unsafe { asm!("brk #2", options(nomem, nostack)) }
        }
    }

    #[panic_handler]
    fn panic(_: &core::panic::PanicInfo) -> ! {
        loop {
            // SAFETY: the breakpoint changes no memory; the kernel does not
            // return after it.
            unsafe { asm!("brk #0", options(nomem, nostack)) }
        }
    }
}

#[cfg(target_os = "none")]
pub use bare::{Child, first_image};
#[cfg(target_os = "none")]
pub use bare::{call, check, check_root_handles, counter, counts, fault, finish};
#[cfg(target_os = "none")]
pub use bare::{commit, holds, jump_fault, read_fault, release, reserve, reserved, write};
#[cfg(target_os = "none")]
pub use bare::{first_handles, mapped, operate, round_trip, svc, write_fault};
#[cfg(target_os = "none")]
pub use bare::{ipc_call, later, receive, reply, signal, spawn, wait};
#[cfg(target_os = "none")]
pub use bare::{wait_set_add, wait_set_remove, wait_set_wait};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_segment_is_the_same_after_its_two_words() {
        let code = [0x1_0000, 0x3000, IMAGE_BASE, 0x3000, 5];
        let data = [0x1_4000, 0x18, IMAGE_BASE + 0x4000, 0x1000, 6];
        assert_eq!(
            [code, data].map(|segment| unpack(pack(segment))),
            [code, data]
        );
        assert_eq!(pack(data), [0x1_4000_0000_0018, 0x4000_0000_1006]);
    }

    /// A bundle of the size `length` whose directory holds `segments`, each
    /// `(access, offset, file, memory, address)`, and the root entry
    /// `entry`.
    fn bundle(length: usize, entry: u64, segments: &[(u64, u64, u64, u64, u64)]) -> Vec<u8> {
        let mut bytes = vec![0; length];
        let count = segments.len() as u64;
        bytes[..8].copy_from_slice(b"KREPIBB1");
        bytes[8..12].copy_from_slice(&1u32.to_le_bytes());
        bytes[12..16].copy_from_slice(&(count as u32).to_le_bytes());
        bytes[16..24].copy_from_slice(&(HEADER_BYTES + ENTRY_BYTES * count).to_le_bytes());
        bytes[24..32].copy_from_slice(&(length as u64).to_le_bytes());
        bytes[32..40].copy_from_slice(&entry.to_le_bytes());
        for (index, fields) in segments.iter().enumerate() {
            let at = 64 + 48 * index;
            let (access, offset, file, memory, address) = *fields;
            bytes[at..at + 4].copy_from_slice(&1u32.to_le_bytes());
            bytes[at + 4..at + 8].copy_from_slice(&(access as u32).to_le_bytes());
            for (field, value) in [(8, offset), (16, file), (24, memory), (32, address)] {
                bytes[at + field..at + field + 8].copy_from_slice(&value.to_le_bytes());
            }
        }
        bytes
    }

    const START: u64 = 0x40_0000_1000;

    fn example() -> Vec<u8> {
        let mut bytes = bundle(
            0x4000,
            START,
            &[
                (RX, 0x1000, 0x10, 0x10, START),
                (RO, 0x2000, 0x8, 0x8, START + 0x1000),
                (RW, 0x3000, 0x4, 0x20, START + 0x2000),
            ],
        );
        bytes[0x1000..0x1010].fill(0xd5);
        bytes[0x3000..0x3004].fill(7);
        bytes
    }

    #[test]
    fn a_name_is_two_little_endian_words_padded_with_zeros() {
        assert_eq!(name_words(""), [0, 0]);
        assert_eq!(name_words("ab"), [0x6261, 0]);
        let words = name_words("boot-information");
        let mut bytes = [0; 16];
        bytes[..8].copy_from_slice(&words[0].to_le_bytes());
        bytes[8..].copy_from_slice(&words[1].to_le_bytes());
        assert_eq!(&bytes, b"boot-information");
    }

    #[test]
    #[should_panic(expected = "at most 16 bytes")]
    fn a_name_of_more_than_sixteen_bytes_is_refused() {
        let _ = name_words("seventeen-letters");
    }

    #[test]
    fn the_patterns_differ_by_role_and_register() {
        assert_eq!(pattern(0, 0), 0x5a00_0000_0000_a500);
        assert_eq!(pattern(1, 30), 0x5a00_011e_0000_a51e);
        let all: Vec<u64> = (0..2)
            .flat_map(|role| (0..31).map(move |n| pattern(role, n)))
            .collect();
        assert!(
            all.iter()
                .enumerate()
                .all(|(i, a)| !all[i + 1..].contains(a))
        );
        assert_eq!(
            [flags(0), flags(1), flags(14)],
            [0xa000_0000, 0x5000_0000, 0xa000_0000]
        );
    }

    #[test]
    fn the_records_of_the_rounds_differ_by_process_round_and_word() {
        let records: Vec<[u64; ROUND_WORDS]> = (0..2)
            .flat_map(|process| (0..64).map(move |round| round_record(process, round)))
            .collect();
        // The words of the formula differ from each other and from those of
        // every other round of either process.
        let formula = |item: usize, round: usize| match item {
            7 | 8 => !round.is_multiple_of(2),
            ROUND_SP..ROUND_TPIDR | ROUND_FPCR..ROUND_Q => false,
            _ => true,
        };
        let mut words: Vec<u64> = (records.iter().enumerate())
            .flat_map(|(at, record)| {
                (0..ROUND_WORDS)
                    .filter(move |&item| formula(item, at % 64))
                    .map(move |item| record[item])
            })
            .collect();
        let count = words.len();
        words.sort_unstable();
        words.dedup();
        assert_eq!(words.len(), count);
        for (at, record) in records.iter().enumerate() {
            let (process, round) = ((at / 64) as u64, (at % 64) as u64);
            let other = &records[(at + 64) % 128];
            let stack = record[ROUND_SP];
            assert!(stack.is_multiple_of(16));
            assert!((ROOT_STACK_TOP - 0x10000 + 16..=ROOT_STACK_TOP - 0x8000).contains(&stack));
            assert_eq!(record[ROUND_NZCV] & !0xf000_0000, 0);
            assert_eq!(record[ROUND_FPCR] & !0x07c8_0000, 0);
            assert_eq!(record[ROUND_FPSR] & !0x0800_009f, 0);
            assert_eq!(record[ROUND_FPSR + 1], 0);
            assert_ne!(record[ROUND_TPIDRRO], 0);
            for item in [ROUND_SP, ROUND_NZCV, ROUND_FPCR, ROUND_FPSR] {
                assert_ne!(record[item], other[item], "{item}");
                if round > 0 {
                    assert_ne!(record[item], records[at - 1][item], "{item}");
                }
            }
            assert_eq!(record[30], round_word(process, round, 30));
            if round.is_multiple_of(2) {
                assert_eq!([record[7], record[8]], [VERSION, YIELD]);
            }
        }
        assert_eq!(round_word(1, 63, 101) >> 36, 0x5c1_3f65);
    }

    #[test]
    fn the_mask_sets_the_bit_of_each_failed_check() {
        assert_eq!(failures(&[true; 3]), 0);
        assert_eq!(failures(&[false, true, false]), 0b101);
        assert_eq!(failures(&[false; 70]), u64::MAX);
    }

    #[test]
    fn a_handle_and_the_counts_hold_their_fields_from_bit_0_on() {
        assert_eq!(
            [ROOT, THREAD, handle(65_535, 3)],
            [0x1_0000, 0x1_0001, 0x3_ffff]
        );
        assert_eq!(counts_of(0x0004_0003_0002_0001), [1, 2, 3, 4]);
        assert_eq!(counts_of(u64::MAX), [0xffff; 4]);
    }

    #[test]
    fn the_first_registers_are_zero_at_the_stack_top_with_clear_flags() {
        assert_eq!(first_registers(0, ROOT_STACK_TOP, 0), [true; 3]);
        assert_eq!(first_registers(1, ROOT_STACK_TOP - 16, 1 << 30), [false; 3]);
    }

    #[test]
    fn the_boot_information_matches_the_bundle() {
        let bundle = example();
        let mut info = vec![0; 64];
        info[..8].copy_from_slice(b"KREPIBI1");
        info[8] = 1;
        info[16] = 64;
        info[24..32].copy_from_slice(&BUNDLE_WINDOW.to_le_bytes());
        info[32..40].copy_from_slice(&0x4000u64.to_le_bytes());
        info[40] = 3;
        info[44] = 64;
        assert_eq!(boot_information(&info, &bundle), [true; 8]);
        info[12] = 1;
        info[40] = 2;
        info[50] = 1;
        let held = boot_information(&info, &bundle);
        assert_eq!(failures(&held), 0b1100_0100);
    }

    #[test]
    fn the_directory_names_the_entry_in_its_code() {
        let bundle = example();
        assert_eq!(bundle_directory(&bundle, START), [true; 6]);
        let held = bundle_directory(&bundle, START + 0x1000);
        assert_eq!(failures(&held), 0b11_0000);
        assert_eq!(
            failures(&bundle_directory(&bundle[..0x3000], START)),
            0b1000
        );
        let segments: Vec<Segment> = segments(&bundle).collect();
        assert_eq!(segments.len(), 3);
        assert_eq!(
            segments[2],
            Segment {
                access: RW,
                offset: 0x3000,
                file_bytes: 4,
                memory_bytes: 0x20,
                address: START + 0x2000,
            }
        );
        assert!(segments[2].holds(START + 0x201f) && !segments[2].holds(START + 0x2020));
    }

    /// The images are the entries of kind 4, and the arguments are those of the
    /// program headers of the type 1 with bytes in memory.
    #[test]
    fn an_image_is_found_in_the_directory_and_gives_the_arguments_of_its_segments() {
        const BASE: u64 = 0x40_2000_0000;
        let entry = (0, 0x2000, 0x1c8, 0x1c8, 0);
        let mut bundle = bundle(0x4000, START, &[entry; 4]);
        (bundle[64 + 48], bundle[64 + 96], bundle[64 + 144]) = (4, 3, 5);
        // The type and the flags, the offset, the two addresses, the bytes in the
        // file and in memory, and the alignment of each program header, of which the
        // last is beyond their number; and before them their offset and their number.
        let headers = [
            [5 << 32 | 1, 0x1000, BASE, 0, 0x1234, 0x1234, 0],
            [4 << 32 | 1, 0x3000, BASE + 0x2000, 0, PAGE, PAGE, 0],
            [6 << 32 | 0x6474_e551, 0, 0, 0, 0, 8, 0],
            [6 << 32 | 1, 0x4000, BASE + 0x3000, 0, 8, 0x1208, 0],
            [6 << 32 | 1, 0x5000, BASE + 0x5000, 0, 0, 0, 0],
            [6 << 32 | 1, 0x6000, BASE + 0x6000, 0, 8, 8, 0],
        ];
        let words = (72..).step_by(8).zip(headers.into_iter().flatten());
        for (at, word) in words.chain([(32, 72), (56, 64 << 16 | 5)]) {
            bundle[0x2000 + at..][..8].copy_from_slice(&u64::to_le_bytes(word));
        }
        let image = &bundle[0x2000..0x21c8];
        assert_eq!(images(&bundle).collect::<Vec<_>>(), [(1, image)]);
        let expected = [
            [0x1000, 0x2000, BASE, 0x2000, 5],
            [0x3000, PAGE, BASE + 0x2000, PAGE, 4],
            [0x4000, 8, BASE + 0x3000, 0x2000, 6],
        ];
        assert_eq!(load_segments(image).collect::<Vec<_>>(), expected);
    }

    #[test]
    fn a_segment_is_loaded_with_its_file_bytes_and_zeros_after_them() {
        let bundle = example();
        let segment = segments(&bundle).nth(2).expect("the RW segment");
        let mut memory = [0; 0x20];
        memory[..4].fill(7);
        assert!(loaded(&bundle, &segment, &memory));
        memory[0x1f] = 1;
        assert!(!loaded(&bundle, &segment, &memory));
        memory[0x1f] = 0;
        memory[3] = 6;
        assert!(!loaded(&bundle, &segment, &memory));
        assert!(!loaded(&bundle, &segment, &memory[..0x10]));
    }
}
