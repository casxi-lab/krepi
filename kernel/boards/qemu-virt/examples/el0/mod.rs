//! What the test images that boot a root share: the boot of the root plan
//! from the boot bundle of the image, the creation of a process of that
//! plan, the return to EL0 that they compose, and the diagnostic calls of
//! the EL0 test harness.
//!
//! Feature: krepi.kernel.user-execution
//!
//! [`boot`] writes the start record and runs the boot wiring of memory,
//! which turns the MMU on, checks the directory of the bundle with
//! `Directory::parse` and gives the root plan with `root_plan`, the tables
//! of the lower kernel set being $K$. It checks the default capacity record
//! of the board, or with [`boot_with`] one of the image, as the bundle holds
//! none, and carves the storage of the object table, with the private
//! allocations of the image as the pages for other holders, which [`Boot`]
//! keeps for an image that builds the table on it; then it carves the table
//! pool, which [`Boot`] keeps as well, and the first private allocation, and
//! the others in the same way, builds the ASID allocator and writes the
//! EL0 controls. [`create`] takes the steps that the module `creation`
//! takes for a process of its own, for the address space and the initial
//! context of a process: it takes the lowest free ASID, builds the record
//! of the address space, copies the RW segments and the boot information
//! into a private allocation, copies the lower kernel set into lower tables
//! of the image, a static, maps the pages of the root plan and writes the
//! initial context of the contract of the context component, which
//! `Context::new` gives for the root entry and the stack top, with `x0` the
//! value that the image gives, which `set_return_values` writes.
//!
//! The images that create their processes themselves compose each return to
//! EL0 as the composer of the return of the address-space contract does:
//! [`enter`] runs `Context::validate` on
//! the saved context with [`bounds`], those of the EL0 window, and calls
//! `__el0_return` only when it passes, after the last write of the context.
//! When `validate` refuses the context, the thread's process ends and the
//! thread never returns to EL0: the image `context-validate` ends the
//! processes whose contexts it changes by a user fault, and where an image
//! has no case of the refusal, [`refused`] ends it by halting the image
//! with a panic. The images `root-boot`, `dispatch`, `creation` and `vm` return
//! with the module `transition` of the board crate.
//!
//! A call of the harness is `SVC #0` with the version 1 in `x7` and a
//! diagnostic operation of the test images in `x8`: `0x8001` gives a
//! self-check, whose name `x1` and `x2` hold, 16 ASCII bytes little-endian
//! padded with zeros, with the mask of its failed checks in `x0`; `0x8002`
//! ends the case; other images define others. An image takes these calls before
//! it enters the core, which has none of them.

use krepi_arch::el0;
use krepi_arch::el0::__el0_return;
use krepi_arch::exception::Frame;
use krepi_arch::mmu::{self, Pool, WriteSteps};
use krepi_kernel::address_space::{
    Asids, BootInfo, Directory, EL0_END, EL0_START, Exception, OWNER_ROOT_PAGES, ROOT_STACK_TOP,
    RootPlan, Space, TABLES_PER_SPACE, asid_capacity, classify,
};
use krepi_kernel::context::{Bounds, Context, ContextError};
use krepi_kernel::page_tables::{Direction, ENTRIES, KERNEL_TABLES, PhysRange, Placement, Tables};
use krepi_qemu_virt::boot_memory::Wired;
use krepi_qemu_virt::object_table::{self, Carved, DEFAULT_CAPACITIES, Record};
use krepi_qemu_virt::{root, uart};

use crate::{common, memory};

/// The version of the ABI that `x7` holds at a call.
const VERSION: u64 = 1;
/// The diagnostic operation of the test images that writes a self-check.
const CHECK: u64 = 0x8001;
/// The diagnostic operation of the test images that ends the case.
const FINISH: u64 = 0x8002;
/// The CPU of the image, the boot CPU.
pub const CPU: u32 = 0;

const _: () = assert!(KERNEL_TABLES as u64 == TABLES_PER_SPACE);

/// A value at the alignment of a page.
#[repr(C, align(4096))]
pub struct Aligned<T>(pub T);

/// The lower tables of a process, a set with its record of tables in use
/// after its 32 tables, 33 pages. An image holds the set of each of its
/// processes in a static, not in a segment of the table pool, since the
/// module `creation` does not create these processes.
pub type Lower = Aligned<Tables<KERNEL_TABLES, false>>;

/// Lower tables that map nothing, with only their root in use.
pub const fn lower() -> Lower {
    Aligned(Tables::new([[0; ENTRIES]; KERNEL_TABLES]))
}

/// A context before [`create`] writes it, every field 0.
pub const EMPTY: Context = Context {
    x: [0; 31],
    sp: 0,
    elr: 0,
    spsr: 0,
    tpidr: 0,
    tpidrro: 0,
    q: [0; 32],
    fpcr: 0,
    fpsr: 0,
};

/// What the boot of an image gives the creation of its processes.
pub struct Boot<const N: usize> {
    /// The boot wiring of memory and of the object table.
    pub wired: Wired,
    /// The directory of the boot bundle.
    pub directory: Directory<'static>,
    /// The root plan of the directory.
    pub plan: RootPlan,
    /// The ASID allocator of the capacity record.
    pub asids: Asids,
    /// The private allocations of the image, each of the pages of the plan.
    pub private: [PhysRange; N],
    /// The boot bundle.
    pub bundle: &'static [u8],
    /// The storage of the object table that the boot carved.
    // Read by the test images that build the object table on it.
    #[allow(dead_code)]
    pub carved: Carved,
    /// The table pool that the boot carved.
    // Read by the test images whose root has its lower tables in the pool.
    #[allow(dead_code)]
    pub table_pool: PhysRange,
}

/// The top of the kernel stack of the boot CPU, `__stack_top`.
pub fn stack_top() -> u64 {
    unsafe extern "C" {
        static __stack_top: u8;
    }
    (&raw const __stack_top).addr() as u64
}

/// [`boot_with`] on the default capacity record of the board.
// Always inlined, as that one.
#[inline(always)]
pub fn boot<const N: usize>(image: &str, bundle: &'static [u8]) -> Boot<N> {
    boot_with(image, bundle, &DEFAULT_CAPACITIES)
}

/// Boots the image `image` with the boot bundle `bundle` and `N` private
/// allocations on the capacity record `record`, as the module states.
///
/// # Panics
///
/// Panics when the bundle is not at its link symbols, when the bundle holds
/// a capacity record, and as the steps of the boot do.
// Always inlined into the entry of the image, its only user: `Boot` takes
// about 5 KiB, and without that the frame of the entry and that of this
// function each hold one at the deepest point of the boot stack.
#[inline(always)]
pub fn boot_with<const N: usize>(image: &str, bundle: &'static [u8], record: &Record) -> Boot<N> {
    common::start(image);
    let tree = memory::device_tree();
    let mut wired = memory::wire();
    assert!(
        bundle.as_ptr().addr() as u64 == wired.bundle.start
            && bundle.len() as u64 == wired.bundle.size,
        "boot bundle not at its link symbols"
    );
    let directory =
        Directory::parse(bundle, wired.bundle.start).unwrap_or_else(|error| root::stop(error));
    let plan =
        (directory.root_plan(wired.lower.tables as u64)).unwrap_or_else(|error| root::stop(error));
    let bytes = match directory.capacity_record() {
        Some(_) => panic!("capacity record of the bundle unused"),
        None => record.encode(),
    };
    let pages = plan.private_pages();
    let others = N as u64 * pages;
    // SAFETY: the image calls the wiring once, on CPU 0, right after the
    // boot wiring of memory turned the MMU on with the direct map of the
    // usable ranges; the free pages of the page ownership table are used
    // by nothing else, and `tree` is the tree of that wiring.
    let carved = unsafe { object_table::carve(tree, &mut wired, &bytes, others, Some(&directory)) };
    // SAFETY: as for the object table, after it.
    let [table_pool, first] = unsafe { root::carve_storage(&mut wired, record.processes, &plan) };
    let private = core::array::from_fn(|index| match index {
        0 => first,
        _ => carve_private(&mut wired, pages),
    });
    let (asid_bits, asid_size) = el0::asid_fields();
    let asids = Asids::new(record.processes, asid_capacity(asid_bits, asid_size))
        .unwrap_or_else(|error| root::stop(error));
    // SAFETY: the boot CPU has not entered EL0 yet.
    unsafe { el0::write_controls() };
    Boot {
        wired,
        directory,
        plan,
        asids,
        private,
        bundle,
        carved,
        table_pool,
    }
}

/// Carves one more private allocation of `pages` pages from the page
/// ownership table of `wired`, as `root::carve_storage` carves the first.
fn carve_private(wired: &mut Wired, pages: u64) -> PhysRange {
    let low = Placement {
        direction: Direction::Low,
        window: None,
    };
    let choice = (wired.ownership.choose(OWNER_ROOT_PAGES, pages, 1, low))
        .unwrap_or_else(|error| root::stop_ownership(error));
    // SAFETY: the MMU is on with the direct map, which maps the usable
    // ranges `ReadWrite`; the chosen pages are free pages of the table,
    // which nothing uses until `assign` publishes them.
    unsafe { mmu::zero_frames(choice.range()) };
    match wired.ownership.assign(choice, true) {
        Ok(allocation) => allocation.range,
        Err(error) => root::stop_ownership(error),
    }
}

/// Creates a process of the root plan of `boot`, as the module states, with
/// the private allocation `private` of `boot`, the lower tables `tables`
/// and the context `context`, whose `x0` is `x0`, and joins the boot CPU to
/// its address space: the address space and its value of `TTBR0_EL1`.
///
/// # Panics
///
/// Panics as the steps do, and with `root tables rejected` when the core
/// refuses a plan of the tables.
pub fn create<const N: usize>(
    boot: &mut Boot<N>,
    tables: *mut Lower,
    private: usize,
    context: *mut Context,
    x0: u64,
) -> (Space, u64) {
    let choice = boot
        .asids
        .choose()
        .unwrap_or_else(|error| root::stop(error));
    let mut space = Space::new(boot.asids.take(choice));
    let range = boot.private[private];
    let info = BootInfo::new(&boot.directory, &[]);
    // SAFETY: the allocation was carved at boot, and no process that runs
    // uses it, as the image ensures; the direct map maps it `ReadWrite`.
    // The bundle is that of the directory.
    unsafe {
        mmu::zero_frames(range);
        root::fill_private(&boot.directory, &boot.plan, boot.bundle, range, &info)
    };
    let base = map(&boot.wired, &boot.plan, range.start(), tables);
    let mut initial = Context::new(boot.plan.entry(), ROOT_STACK_TOP);
    if let Err(error) = initial.set_return_values(&bounds(), x0, 0) {
        refused(error)
    }
    // SAFETY: no reference to the context exists, as the image ensures, and
    // only the boot CPU runs.
    unsafe { *context = initial };
    space.join(CPU);
    let ttbr0 = space.ttbr0(base);
    (space, ttbr0)
}

/// The bounds of every thread of the images, those of the EL0 window, with
/// which the composer of the return of the address-space contract checks a
/// saved context: the code range `[EL0_START, EL0_END)` and the stack range
/// `[EL0_START, EL0_END]`.
pub fn bounds() -> Bounds {
    let window = EL0_END - EL0_START;
    Bounds::new(EL0_START, window, EL0_START, window).unwrap_or_else(|error| refused(error))
}

/// Returns to EL0 with the saved context `context` of the thread that is to
/// run, as the composer of the return does: `Context::validate` with
/// [`bounds`] and, when it passes, `__el0_return` with `ttbr0` and the top
/// of the kernel stack of the boot CPU. It returns only when `validate`
/// refuses the context, with the error, and then the context is not
/// restored.
///
/// # Safety
///
/// Every exception is masked. `context` is the saved context of the thread,
/// a static of the image, aligned to 16 bytes, which the lower kernel set
/// and so the tables of each process map for reads and writes at EL1, to
/// which no reference exists and none is used after the call; `ttbr0` is
/// the value of the address space of the thread's process, whose tables
/// copy the lower kernel set and which the boot CPU joined. The call
/// abandons the frames of the kernel stack when it enters EL0.
pub unsafe fn enter(context: *mut Context, ttbr0: u64) -> ContextError {
    // SAFETY: as the caller states, no reference to the context exists.
    let checked = unsafe { (*context).validate(&bounds()) };
    match checked {
        // SAFETY: as the caller states; `validate` passed after the last
        // write of the context, and the stack top is that of the boot CPU.
        Ok(()) => unsafe { __el0_return(context, ttbr0, stack_top()) },
        Err(error) => error,
    }
}

/// Ends the process of a thread whose saved context the context entries
/// refused with `error`, where the image has no case of that refusal, as
/// for the supervisor of `context-validate`: the thread does not return to
/// EL0, and the end halts the image with a panic whose static message is
/// `context: ` and the name of the error, which fails the case.
pub fn refused(error: ContextError) -> ! {
    match error {
        ContextError::CodeRange => panic!("context: CodeRange"),
        ContextError::StackRange => panic!("context: StackRange"),
        ContextError::ProgramCounter => panic!("context: ProgramCounter"),
        ContextError::StackPointer => panic!("context: StackPointer"),
        ContextError::Pstate => panic!("context: Pstate"),
    }
}

/// The steps that a creation takes for the lower tables `tables` of a
/// process: the copy of the lower kernel set and the pages of each mapping
/// of `plan`, the private pages from `private`. The address of the tables.
fn map(wired: &Wired, plan: &RootPlan, private: u64, tables: *mut Lower) -> u64 {
    let base = tables.expose_provenance() as u64;
    // SAFETY: no CPU holds the tables, which map nothing, as the image
    // ensures. Their pool is the first field of the static at offset 0,
    // aligned to 4 KiB, whose provenance the line above exposed, in the
    // data of the image, which the lower kernel set maps `ReadWrite` at its
    // physical address; only the plans below write it, through the pool.
    // Each reference to the tables below is formed anew from the static for
    // one plan and is not used after `apply` executes that plan, as
    // `Pool::new` asks: the copy holds its reference until it is executed,
    // as the plans of `wire` do, and the steps of `map_page` borrow nothing.
    let mut pool = unsafe { Pool::<KERNEL_TABLES>::new(base) };
    // SAFETY: as above.
    let set = unsafe { &mut (*tables).0 };
    let Ok(copy) = set.clone_kernel_from(wired.kernel_tables, wired.kernel_base, base, wired.bits)
    else {
        panic!("root tables rejected")
    };
    mmu::apply(&mut pool, copy);
    for mapping in plan.mappings() {
        for page in 0..mapping.pages {
            let physical = root::physical_page(mapping, page, wired.bundle.start, private);
            let address = mapping.address + page * 0x1000;
            let kind = root::kind(mapping.access);
            // SAFETY: as above.
            let set = unsafe { &mut (*tables).0 };
            let Ok(steps) = set.map_page(address, physical, kind, base, wired.bits) else {
                panic!("root tables rejected")
            };
            mmu::apply(&mut pool, WriteSteps::new(steps));
        }
    }
    base
}

/// A diagnostic call of the harness.
pub enum Call<'b> {
    /// `0x8001`: the self-check of a name, or `invalid-name`, and a mask.
    Check(&'b str, u64),
    /// `0x8002`: the end of the case.
    Finish,
    /// Another operation, which `x8` holds.
    Other,
}

/// The diagnostic call of the entry from EL0 at `vector` with `esr` and the
/// registers `x` that the entry saved, the name of a self-check decoded
/// into `bytes`; none for an entry that is not `SVC #0` with the version 1.
pub fn call<'b>(vector: u64, esr: u64, x: &[u64; 31], bytes: &'b mut [u8; 16]) -> Option<Call<'b>> {
    let svc = matches!(classify(vector, esr), Some((Exception::Svc, None)));
    if !svc || esr & 0xffff != 0 || x[7] != VERSION {
        return None;
    }
    Some(match x[8] {
        CHECK => Call::Check(name(x[1], x[2], bytes).unwrap_or("invalid-name"), x[0]),
        FINISH => Call::Finish,
        _ => Call::Other,
    })
}

/// The name of a self-check from the 16 bytes of `low` and `high`, up to
/// the first zero byte: lowercase letters, digits and hyphens, or none.
fn name(low: u64, high: u64, bytes: &mut [u8; 16]) -> Option<&str> {
    bytes[..8].copy_from_slice(&low.to_le_bytes());
    bytes[8..].copy_from_slice(&high.to_le_bytes());
    let length = bytes.iter().position(|&byte| byte == 0).unwrap_or(16);
    let text = &bytes[..length];
    let valid = |byte: &u8| byte.is_ascii_lowercase() || byte.is_ascii_digit() || *byte == b'-';
    (length > 0 && text.iter().all(valid)).then(|| core::str::from_utf8(text).ok())?
}

/// Writes the record of the self-check `name` whose failed checks are the
/// bits set in `mask`.
pub fn report(name: &str, mask: u64) {
    let held: [bool; 64] = core::array::from_fn(|bit| mask & (1 << bit) == 0);
    common::check(name, &held);
}

/// Reports the entry from EL0 at `vector` with `esr` and `far`, whose
/// registers the entry saved into `context`, as an exception record, with
/// `CASXI_HALTED`.
///
/// # Safety
///
/// The entry wrote the context, and no other reference to it exists.
pub unsafe fn fatal(context: *const Context, vector: u64, esr: u64, far: u64) -> ! {
    let mut frame = Frame::ZERO;
    // SAFETY: as the caller states.
    let saved = unsafe { &*context };
    frame.x = saved.x;
    frame.sp = saved.sp;
    frame.elr = saved.elr;
    frame.spsr = saved.spsr;
    frame.esr = esr;
    frame.far = far;
    frame.vector = vector;
    uart::report_fatal(&frame)
}
