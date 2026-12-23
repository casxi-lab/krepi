//! The test image of budgets and scheduling on QEMU virt: it runs three
//! threads, each in a process of the program `budget-schedule` of the EL0
//! test harness, which spin at EL0, and schedules them by the budget ledger
//! and the scheduler of the core with the platform parameters of the board,
//! through the per-CPU record and the test composition `scheduling_rig`,
//! for several periods of replenishment.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The image boots with three private allocations, as the module `el0`
//! states, creates the three processes, publishes the code of the RX
//! segment, sets the interrupts up with the timer stopped and builds the
//! object table on the storage that the boot carved. It writes the per-CPU
//! record with `percpu::install`, the platform parameters of the board and
//! the virtual count, the epoch of the ledger. In the first lend of the
//! record by `enter_masked` it calls `enter_masked` again, which must give
//! none, and spawns the threads with `scheduling_rig::spawn`: the root's
//! thread of the class control, which the kernel domain admits with every
//! holding of the ledger, then, created by it, a thread of the class
//! interactive and one of the class background, each with the whole holding
//! of its class, so that the budget of each thread is the cap of its class.
//! The write-set buffer and the audit counters are a zeroed static of the
//! image, which it lends to the composition by `&mut` with the record and
//! the table; one CPU has no reader of the counters.
//!
//! Each transition reads the virtual count once, as `now`, and each call of
//! the composition is one lend of the record. The image waits for the point
//! of a period at which the control thread, once it has run on its budget,
//! leaves the interactive thread running at the end of the period:
//! `CONTROL_CAP` and half of `INTERACTIVE_CAP` and `BACKGROUND_CAP` before
//! that end. There it calls `choose`, sets the virtual timer to the deadline
//! that `choose` gives and enters the thread that it gives. At a timer
//! interrupt from EL0 at or after the deadline of the dispatch it calls
//! `preempt` and then `choose` in the same way; an interrupt before the
//! deadline returns to the current thread. When `choose` gives an idle CPU,
//! the image sets the timer to the wake time, waits for the interrupt with
//! every exception masked and chooses again. While the run lacks the
//! interrupt or the deadline that `preemption` requires, the image waits for
//! that point again, in a later period, before it chooses. At the first
//! transition at which it has them and judged [`PERIODS`] whole periods, or
//! [`LIMIT`] whole periods after the period of the first start, it writes
//! its self-checks and `CASXI_RESUMED`.
//!
//! An interrupt that the host delivers late extends the dispatch that it
//! stops, which the ledger charges in full, so the checks do not rely on
//! when an interrupt comes: a dispatch may end after the end of its period,
//! a thread with debt may have no credit in the next one, and the classes
//! may leave no time to a lower class or to an idle CPU.
//!
//! The image holds a model of the budget records of the three threads from
//! the rules of the budget-ledger contract, with the platform parameters
//! converted to ticks as `Ledger::new` converts them: it charges each
//! dispatch from the time of its `choose` to the time of its `preempt`, as
//! the composition does, a period at a time; the credit of a thread is its
//! budget less what it spent, and each period boundary lowers what it spent
//! by its budget, down to 0. With one thread in each class, the ledger of
//! each class spends as the record of its thread does. The self-checks:
//!
//! - `per-cpu`: the nested `enter_masked` gave none (bit 0), and every
//!   other lend gave the record (bit 1);
//! - `exhausted`: no `choose` took a thread to which the model gave no
//!   credit (bit 0); each idle CPU came while no thread had credit and had
//!   the end of its period as its wake time (bit 1); each entry from EL0
//!   found the value of `TTBR0_EL1` of the thread of the current dispatch
//!   (bit 2); and the control, the interactive and the background thread
//!   each was passed over without credit and chosen again in a later period
//!   (bits 3 to 5);
//! - `preemption`: a timer interrupt from EL0 stopped a dispatch of the
//!   interactive or the background thread in a later period than that of
//!   its start, at which the model gave the control thread no credit, and
//!   each such interrupt after which the model gave it credit was followed
//!   by its `choose` (bit 0); each interrupt was the timer's (bit 1); each
//!   call of `preempt` and `choose` passed (bit 2); and no dispatch had a
//!   deadline later than the end of the period of its start, to which the
//!   image then sets the timer, and one had that end as its deadline
//!   (bit 3);
//! - `control-reserve`: no `choose` took the interactive or the background
//!   thread, or gave an idle CPU, while the model gave the control thread
//!   credit (bit 0); in each judged period, a whole period at whose first
//!   `choose` the model gave each thread credit and in which the CPU was
//!   idle, the control thread was chosen first and ran until the model gave
//!   it no credit, and the interactive and the background thread each ran
//!   after it (bit 1); and the image judged at least [`PERIODS`] periods
//!   (bit 2);
//! - `stack-depth`: the boot stack reached at most 48 KiB, as the module
//!   `stack` measures it.
//!
//! The program makes no call. A self-check of the harness would be written
//! as its record, which fails the case, and every other entry from EL0 is
//! reported as an exception record from the saved context, with
//! `CASXI_HALTED`. On the host the image is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod el0;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod memory;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
#[path = "common/stack.rs"]
mod stack;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::arch::{asm, global_asm};
    use core::mem::{MaybeUninit, size_of};
    use core::{ptr, slice};

    use crate::common;
    use crate::el0::{self, Aligned, Boot, Call, EMPTY, Lower};
    use crate::stack::stack_depth;
    use krepi_arch::exception::Frame;
    use krepi_arch::{cpu, percpu, timer};
    use krepi_kernel::address_space::{Exception, classify};
    use krepi_kernel::context::Context;
    use krepi_kernel::ledger::Ledger;
    use krepi_kernel::objects::{ObjectSlot, ObjectTable, ProcessSlot, Storage};
    use krepi_kernel::page_tables::{PhysRange, direct_address};
    use krepi_kernel::scheduler::RunQueues;
    use krepi_kernel::scheduling_rig::{self, Buffers, Choice, Holdings, Priority, Thread};
    use krepi_qemu_virt::irq::{self, Interrupt};
    use krepi_qemu_virt::object_table::{self, DEFAULT_CAPACITIES, FIRST_POOL};
    use krepi_qemu_virt::{
        BACKGROUND_CAP, BUDGETS, CONTROL_CAP, INTERACTIVE_CAP, REPLENISH_PERIOD, SCHEDULING, root,
        stop_install, uart,
    };

    /// The threads, one of each class, by their index from the highest
    /// class.
    const THREADS: usize = 3;
    const CONTROL: usize = 0;
    const INTERACTIVE: usize = 1;
    const BACKGROUND: usize = 2;
    /// The whole periods that the image judges, at the least.
    const PERIODS: u64 = 4;
    /// The whole periods after that of the first start in which it judges
    /// them: 10 s, within the window of 20 s of a run of the suite.
    const LIMIT: u64 = 100;
    /// The number of the thread pool, after that of the process pool.
    const THREAD_POOL: u64 = FIRST_POOL + 1;
    /// The deepest use of the stack that the self-check admits: 48 KiB of
    /// its 64 KiB.
    const STACK_LIMIT: u64 = 48 * 1024;
    /// The checks of the image before `stack-depth`, in the order of their
    /// records.
    const CHECKS: [&str; 4] = ["per-cpu", "exhausted", "preemption", "control-reserve"];
    const PER_CPU: usize = 0;
    const EXHAUSTED: usize = 1;
    const PREEMPTION: usize = 2;
    const RESERVE: usize = 3;

    /// The boot bundle that the build gives the image, that of the program
    /// `budget-schedule` of the harness.
    const BUNDLE_BYTES: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/budget-schedule.bundle"));

    /// The boot bundle, in the section `.boot_bundle`, which the link script
    /// puts after the end of the image.
    #[unsafe(link_section = ".boot_bundle")]
    #[used]
    static BUNDLE: Aligned<[u8; BUNDLE_BYTES.len()]> = Aligned(*include_bytes!(concat!(
        env!("OUT_DIR"),
        "/budget-schedule.bundle"
    )));

    /// The lower tables of the three processes.
    static mut TABLES: [Lower; THREADS] = [const { el0::lower() }; THREADS];

    /// The saved contexts of the three threads.
    static mut CONTEXTS: [Context; THREADS] = [EMPTY; THREADS];

    /// The write-set buffer and the audit counters of the CPU, zeroed: an
    /// empty buffer and counters of 0, as the module `scheduling_rig` states.
    static mut BUFFERS: MaybeUninit<Buffers> = MaybeUninit::zeroed();

    /// The state of the image after its boot.
    static mut WORLD: Option<World> = None;

    /// The state of the image.
    fn state() -> *mut Option<World> {
        &raw mut WORLD
    }

    /// The lower tables of the process of thread `thread`.
    fn tables(thread: usize) -> *mut Lower {
        (&raw mut TABLES).cast::<Lower>().wrapping_add(thread)
    }

    /// The saved context of thread `thread`.
    fn context(thread: usize) -> *mut Context {
        (&raw mut CONTEXTS).cast::<Context>().wrapping_add(thread)
    }

    /// The value of `TTBR0_EL1`.
    fn ttbr0_el1() -> u64 {
        let value: u64;
        // SAFETY: EL1 reads `TTBR0_EL1`; the read touches no memory, the
        // stack or the flags.
        unsafe {
            asm!("mrs {}, ttbr0_el1", out(reg) value, options(nomem, nostack, preserves_flags))
        };
        value
    }

    /// The model of the budget records of the threads, as the module states.
    struct Model {
        /// The epoch of the ledger, in the virtual count.
        epoch: u64,
        /// The period, in ticks.
        period: u64,
        /// The budget of each thread, in ticks.
        budgets: [u64; THREADS],
        /// What each thread spent.
        spent: [u64; THREADS],
        /// The number of the period to which each record is up to date.
        stamps: [u64; THREADS],
    }

    impl Model {
        /// The number of the period of `time` since the epoch.
        fn number(&self, time: u64) -> u64 {
            (time - self.epoch) / self.period
        }

        /// The end of the period of `time`.
        fn period_end(&self, time: u64) -> u64 {
            self.epoch + (self.number(time) + 1) * self.period
        }

        /// Brings the record of `thread` up to date at `time`, which is not
        /// earlier than any time that it was brought to before.
        fn update(&mut self, thread: usize, time: u64) {
            let boundaries = self.number(time) - self.stamps[thread];
            let repaid = boundaries.saturating_mul(self.budgets[thread]);
            self.spent[thread] = self.spent[thread].saturating_sub(repaid);
            self.stamps[thread] = self.number(time);
        }

        /// The credit of `thread` at `time`.
        fn credit(&mut self, thread: usize, time: u64) -> u64 {
            self.update(thread, time);
            self.budgets[thread].saturating_sub(self.spent[thread])
        }

        /// Charges `thread` the interval from `since` to `now`, the part in
        /// each period before its boundary.
        fn charge(&mut self, thread: usize, since: u64, now: u64) {
            let mut from = since;
            self.update(thread, from);
            while self.number(from) < self.number(now) {
                let end = self.period_end(from);
                self.spent[thread] += end - from;
                self.update(thread, end);
                from = end;
            }
            self.spent[thread] += now - from;
        }
    }

    /// What the image saw in the period of its last `choose`.
    struct Period {
        /// The number of the period.
        number: u64,
        /// Whether an idle CPU makes it a judged period: it is whole, each
        /// thread had credit at its first `choose`, and it is not judged.
        open: bool,
        /// The thread that its first `choose` gave.
        first: Option<usize>,
        /// Whether a `choose` found the control thread without credit after
        /// it ran.
        spent: bool,
        /// Whether each thread was chosen in it.
        ran: [bool; THREADS],
    }

    /// What the image holds between its entries from EL0.
    struct World {
        table: ObjectTable<'static>,
        model: Model,
        threads: [Thread; THREADS],
        ttbr0: [u64; THREADS],
        /// The thread of the current dispatch, its start, its deadline and
        /// the credit of the control thread at its start.
        current: usize,
        since: u64,
        deadline: u64,
        control_credit: u64,
        /// The number of the period of the last start, and the end of the
        /// last period that the image observes.
        first: u64,
        end: u64,
        /// The number of the period in which a `choose` passed over each
        /// thread without credit, until the thread is chosen again.
        throttled: [Option<u64>; THREADS],
        /// The times that each thread was chosen in a later period than that.
        resumed: [u64; THREADS],
        /// The interrupts after the end of a period to which `preemption`
        /// holds the `choose` of the control thread.
        boundaries: u64,
        /// Whether the deadline of a dispatch was the end of its period.
        bounded: bool,
        period: Period,
        /// The judged periods.
        judged: u64,
        /// The mask of the failed checks of each of [`CHECKS`].
        failures: [u64; 4],
    }

    // The entry of the image, the cold entry.
    global_asm!(
        r#"
        .section .text.krepi_test, "ax"
        .global krepi_test_entry
        .type krepi_test_entry, %function
    krepi_test_entry:
        b _start
        .size krepi_test_entry, . - krepi_test_entry
        "#
    );

    /// The slice of `count` items of `T` at the start of the zeroed pages
    /// `range`, formed through the direct map, as the default image forms
    /// the pools of the table.
    ///
    /// # Panics
    ///
    /// Panics with `object storage rejected` when the items do not fit the
    /// range or the range has no address in the direct map.
    fn slots<T>(range: PhysRange, count: u32) -> &'static mut [T] {
        let count = count as usize;
        let fits = (count * size_of::<T>()) as u64 <= range.size();
        let Some(address) = direct_address(range).filter(|_| fits) else {
            panic!("object storage rejected")
        };
        // SAFETY: the pages of `range` are those of one allocation that the
        // boot wiring carved, held by the page ownership table, zeroed and
        // mapped `ReadWrite` by the direct map at `address`, which is aligned
        // to 4 KiB; the items fit them, nothing else references them and the
        // image forms this slice once. Zero bytes are a valid slot, free at
        // generation 0, of the C layout. The pages belong to no allocation of
        // the Rust program, so the pointer needs the provenance of none.
        unsafe {
            slice::from_raw_parts_mut(ptr::with_exposed_provenance_mut(address as usize), count)
        }
    }

    /// The object table on the storage that the boot of `boot` carved for
    /// the default capacity record.
    ///
    /// # Panics
    ///
    /// Panics as [`slots`] and `object_table::stop` do.
    fn object_table(boot: &Boot<THREADS>) -> ObjectTable<'static> {
        let record = DEFAULT_CAPACITIES;
        let [processes, threads, endpoints, notifications, grants, ..] = boot.carved.ranges;
        let storage = Storage {
            processes: slots::<ProcessSlot>(processes, record.processes),
            threads: slots::<ObjectSlot>(threads, record.threads),
            endpoints: slots::<ObjectSlot>(endpoints, record.endpoints),
            notifications: slots::<ObjectSlot>(notifications, record.notifications),
            device_grants: slots::<ObjectSlot>(grants, record.device_grants),
            // The image holds no capability, so it passes no entries.
            capability_tables: &mut [],
        };
        ObjectTable::new(boot.carved.capacities, FIRST_POOL, storage)
            .unwrap_or_else(|error| object_table::stop(error))
    }

    /// The Rust entry of the image, which `_start` calls once on CPU 0.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main() -> ! {
        let mut boot = el0::boot::<THREADS>("budget-schedule", &BUNDLE.0);
        let ttbr0 = core::array::from_fn(|thread| {
            el0::create(&mut boot, tables(thread), thread, context(thread), 0).1
        });
        root::publish_code(&boot.plan, boot.wired.bundle.start, |_, _| {});
        irq::init();
        timer::stop_virtual();
        let table = object_table(&boot);
        let frequency = cpu::counter_frequency();
        let epoch = cpu::virtual_counter();
        // SAFETY: the image calls it once, on CPU 0, the only CPU that runs,
        // before any call of `enter_masked` and with every exception masked;
        // nothing else uses the statics of the record or its init stack.
        if let Err(error) = unsafe { percpu::install(BUDGETS, frequency, epoch, SCHEDULING) } {
            stop_install(error)
        }
        let ticks = |micros: u64| micros * frequency / 1_000_000;
        let model = Model {
            epoch,
            period: ticks(REPLENISH_PERIOD),
            budgets: [CONTROL_CAP, INTERACTIVE_CAP, BACKGROUND_CAP].map(ticks),
            spent: [0; THREADS],
            stamps: [0; THREADS],
        };
        let unset = Thread {
            pool: 0,
            slot: 0,
            generation: 0,
        };
        let world = World {
            table,
            model,
            threads: [unset; THREADS],
            ttbr0,
            current: CONTROL,
            since: 0,
            deadline: 0,
            control_credit: 0,
            first: 0,
            end: 0,
            throttled: [None; THREADS],
            resumed: [0; THREADS],
            boundaries: 0,
            bounded: false,
            period: Period {
                number: 0,
                open: false,
                first: None,
                spent: false,
                ran: [false; THREADS],
            },
            judged: 0,
            failures: [0; 4],
        };
        // SAFETY: only the boot CPU runs, and no reference to the static
        // exists before the first entry from EL0.
        unsafe { *state() = Some(world) };
        // SAFETY: as above.
        let Some(world) = (unsafe { (*state()).as_mut() }) else {
            panic!("no world")
        };
        world.start()
    }

    /// The Rust entry of an exception from EL0, which `__el0_entry` calls
    /// after it saved the registers of the current thread into its context.
    #[unsafe(no_mangle)]
    extern "C" fn el0_dispatch(vector: u64, esr: u64, far: u64) -> ! {
        // SAFETY: the boot set the world before its first return to EL0, and
        // only this entry, with every exception masked, uses it; the
        // reference is not used after the entry returns to EL0.
        let Some(world) = (unsafe { (*state()).as_mut() }) else {
            panic!("no world")
        };
        world.entry(vector, esr, far)
    }

    impl World {
        /// Records a failure of bit `bit` of check `check` unless `held`.
        fn hold(&mut self, check: usize, bit: u64, held: bool) {
            if !held {
                self.failures[check] |= 1 << bit;
            }
        }

        /// One call of the composition: lends the record of the CPU, the
        /// table and the buffers to `compose`. When the record is not lent,
        /// bit 1 of `per-cpu` fails and the case ends.
        fn lend<R>(
            &mut self,
            compose: impl FnOnce(
                &mut RunQueues,
                &mut Ledger,
                &mut ObjectTable<'static>,
                &mut Buffers,
            ) -> R,
        ) -> R {
            let table = &mut self.table;
            // SAFETY: the zeroed static is an empty buffer and audit counters
            // of 0, as the module `scheduling_rig` states for the layout of
            // `Buffers`; only the transition that runs, with every exception
            // masked, forms this reference, which ends with the lend.
            let buffers = unsafe { &mut *(&raw mut BUFFERS).cast::<Buffers>() };
            let lent = percpu::enter_masked(|cpu| {
                let (ledger, queues) = cpu.parts_mut();
                compose(queues, ledger, table, buffers)
            });
            match lent {
                Some(result) => result,
                None => {
                    self.hold(PER_CPU, 1, false);
                    self.end()
                }
            }
        }

        /// Spawns the threads in the first lend, with the nested call of
        /// `enter_masked`, waits for the point of the start and schedules
        /// them, as the module states.
        fn start(&mut self) -> ! {
            let now = cpu::virtual_counter();
            let budgets = self.model.budgets;
            let (nested, threads) = self.lend(|queues, ledger, table, buffers| {
                let nested = percpu::enter_masked(|_| ()).is_none();
                let mut spawn = |creator, class, holdings| {
                    let spawned = scheduling_rig::spawn(
                        queues,
                        ledger,
                        table,
                        buffers,
                        THREAD_POOL,
                        creator,
                        class,
                        holdings,
                        class,
                        now,
                    );
                    spawned.unwrap_or_else(|_| panic!("spawn refused"))
                };
                let none = Holdings {
                    control: 0,
                    interactive: 0,
                    background: 0,
                };
                let control = spawn(None, Priority::Control, none);
                let interactive = Holdings {
                    interactive: budgets[INTERACTIVE],
                    ..none
                };
                let background = Holdings {
                    background: budgets[BACKGROUND],
                    ..none
                };
                let threads = [
                    control,
                    spawn(Some(control), Priority::Interactive, interactive),
                    spawn(Some(control), Priority::Background, background),
                ];
                (nested, threads)
            });
            self.hold(PER_CPU, 0, nested);
            self.threads = threads;
            let now = self.wait_for_start(now);
            self.end = self.model.epoch + (self.first + 1 + LIMIT) * self.model.period;
            self.schedule(now, false)
        }

        /// Waits for the first point of a start from `now`, as the module states,
        /// in a period that is then not judged; the time of the transition.
        fn wait_for_start(&mut self, now: u64) -> u64 {
            let model = &self.model;
            let [control, interactive, background] = model.budgets;
            let offset = model.period - control - (interactive + background) / 2;
            let mut start = model.epoch + model.number(now) * model.period + offset;
            if start < now {
                start += model.period;
            }
            self.first = model.number(start);
            self.period.open = false;
            self.wait(start)
        }

        /// Serves an entry from EL0 of the current thread: a timer interrupt
        /// as the module states, a self-check of the harness, which the
        /// program does not make, by its record, which fails the case, and
        /// any other entry as fatal.
        fn entry(&mut self, vector: u64, esr: u64, far: u64) -> ! {
            let now = cpu::virtual_counter();
            let Some((Exception::Irq, None)) = classify(vector, esr) else {
                // SAFETY: the entry wrote the context, and no reference to it
                // exists while the CPU runs at EL1.
                let x = unsafe { (*context(self.current)).x };
                let mut bytes = [0; 16];
                if let Some(Call::Check(name, mask)) = el0::call(vector, esr, &x, &mut bytes) {
                    el0::report(name, mask);
                    self.resume(self.current)
                }
                self.fatal(vector, esr, far)
            };
            let taken = irq::handle();
            self.hold(PREEMPTION, 1, taken == Interrupt::Timer);
            self.hold(EXHAUSTED, 2, ttbr0_el1() == self.ttbr0[self.current]);
            if now < self.deadline {
                timer::set_virtual_deadline(Some(self.deadline));
                self.resume(self.current)
            }
            let preempted = self.lend(|queues, ledger, table, buffers| {
                scheduling_rig::preempt(queues, ledger, table, buffers, now)
            });
            self.hold(PREEMPTION, 2, preempted.is_ok());
            let (thread, since) = (self.current, self.since);
            self.model.charge(thread, since, now);
            let crossed = self.model.number(since) < self.model.number(now);
            let boundary = thread != CONTROL
                && crossed
                && self.control_credit == 0
                && self.model.credit(CONTROL, now) > 0;
            self.schedule(now, boundary)
        }

        /// Chooses at `now` and enters the thread chosen, or waits while the
        /// CPU is idle and chooses again; `boundary` tells that the
        /// transition is a timer interrupt of `preemption`.
        fn schedule(&mut self, mut now: u64, mut boundary: bool) -> ! {
            loop {
                let met = self.boundaries > 0 && self.bounded;
                if (met && self.judged >= PERIODS) || now >= self.end {
                    self.end()
                }
                if !met && !boundary && self.model.number(now) > self.first {
                    now = self.wait_for_start(now);
                    continue;
                }
                let chosen = self.lend(|queues, ledger, table, buffers| {
                    scheduling_rig::choose(queues, ledger, table, buffers, now, None)
                });
                let Ok(choice) = chosen else {
                    self.hold(PREEMPTION, 2, false);
                    self.end()
                };
                let period_end = self.model.period_end(now);
                match choice {
                    Choice::Thread(thread, deadline) => {
                        let known = self.threads.iter().position(|known| *known == thread);
                        let Some(thread) = known else {
                            panic!("unknown thread")
                        };
                        self.observe(now, Some(thread), boundary);
                        self.current = thread;
                        self.since = now;
                        self.hold(PREEMPTION, 3, deadline <= period_end);
                        self.bounded |= deadline == period_end;
                        self.deadline = deadline.min(period_end);
                        self.control_credit = self.model.credit(CONTROL, now);
                        timer::set_virtual_deadline(Some(self.deadline));
                        self.resume(thread)
                    }
                    Choice::Idle(wake) => {
                        self.observe(now, None, boundary);
                        self.hold(EXHAUSTED, 1, wake == Some(period_end));
                        now = self.wait(wake.unwrap_or(period_end));
                        boundary = false;
                    }
                }
            }
        }

        /// Holds the `choose` at `now` of `chosen`, a thread or an idle CPU,
        /// against the model, as the self-checks state.
        fn observe(&mut self, now: u64, chosen: Option<usize>, boundary: bool) {
            let credits: [u64; THREADS] =
                core::array::from_fn(|thread| self.model.credit(thread, now));
            let period = self.model.number(now);
            self.hold(
                EXHAUSTED,
                0,
                chosen.is_none_or(|thread| credits[thread] > 0),
            );
            if chosen.is_none() {
                self.hold(EXHAUSTED, 1, credits == [0; THREADS]);
            }
            self.hold(RESERVE, 0, credits[CONTROL] == 0 || chosen == Some(CONTROL));
            for (thread, credit) in credits.into_iter().enumerate() {
                if chosen == Some(thread) {
                    if self.throttled[thread].is_some_and(|seen| seen < period) {
                        self.resumed[thread] += 1;
                    }
                    self.throttled[thread] = None;
                } else if credit == 0 && self.throttled[thread].is_none() {
                    self.throttled[thread] = Some(period);
                }
            }
            if boundary {
                self.hold(PREEMPTION, 0, chosen == Some(CONTROL));
                self.boundaries += 1;
            }
            if period > self.period.number {
                self.period = Period {
                    number: period,
                    open: period > self.first && credits.iter().all(|credit| *credit > 0),
                    first: chosen,
                    spent: false,
                    ran: [false; THREADS],
                };
            }
            let seen = &mut self.period;
            if let Some(thread) = chosen {
                seen.ran[thread] = true;
            }
            if seen.ran[CONTROL] && credits[CONTROL] == 0 {
                seen.spent = true;
            }
            if chosen.is_none() && seen.open {
                seen.open = false;
                let [_, interactive, background] = seen.ran;
                let held = seen.first == Some(CONTROL) && seen.spent && interactive && background;
                self.hold(RESERVE, 1, held);
                self.judged += 1;
            }
        }

        /// Sets the timer to `wake` and waits for its interrupt with every
        /// exception masked; the time of the transition.
        fn wait(&mut self, wake: u64) -> u64 {
            loop {
                timer::set_virtual_deadline(Some(wake));
                // SAFETY: `WFI` waits for an interrupt, which wakes it also
                // while the CPU masks it, or another event; it touches no
                // memory, the stack or the flags.
                unsafe { asm!("wfi", options(nostack, preserves_flags)) };
                let taken = irq::handle();
                let now = cpu::virtual_counter();
                match taken {
                    Interrupt::Timer if now >= wake => return now,
                    Interrupt::Timer | Interrupt::Spurious => {}
                    Interrupt::Unexpected(_) => self.hold(PREEMPTION, 1, false),
                }
            }
        }

        /// Returns to thread `thread`, as the module `el0` composes a
        /// return.
        fn resume(&mut self, thread: usize) -> ! {
            // SAFETY: every exception is masked; the context of `thread` is a
            // static of the image, aligned to 16 bytes, which the lower kernel
            // set and so the tables of each process map for reads and writes
            // at EL1, and no reference to it is used after the call; `ttbr0`
            // is the value of the address space of its process, whose tables
            // copy the lower kernel set and which the boot CPU joined.
            el0::refused(unsafe { el0::enter(context(thread), self.ttbr0[thread]) })
        }

        /// Writes the self-checks and ends the case.
        fn end(&mut self) -> ! {
            for (thread, resumed) in self.resumed.into_iter().enumerate() {
                self.hold(EXHAUSTED, 3 + thread as u64, resumed > 0);
            }
            self.hold(PREEMPTION, 0, self.boundaries > 0);
            self.hold(PREEMPTION, 3, self.bounded);
            self.hold(RESERVE, 2, self.judged >= PERIODS);
            for (check, name) in CHECKS.iter().enumerate() {
                el0::report(name, self.failures[check]);
            }
            let depth = stack_depth();
            common::check("stack-depth", &[depth != 0, depth <= STACK_LIMIT]);
            common::finish()
        }

        /// Reports an entry that the image does not serve and halts.
        fn fatal(&mut self, vector: u64, esr: u64, far: u64) -> ! {
            // SAFETY: the entry wrote the context, and no other reference to
            // it exists.
            unsafe { el0::fatal(context(self.current), vector, esr, far) }
        }
    }

    /// The exception dispatch of the image: every exception at EL1 is
    /// reported and halts, as in the default image.
    #[unsafe(no_mangle)]
    extern "C" fn exception_dispatch(frame: &mut Frame) {
        uart::report_fatal(frame)
    }
}

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
