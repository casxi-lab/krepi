//! The check of the time slice among the platform parameters.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The time slice and the period are converted by the rule of `Ledger::new`,
//! $\lfloor u f / 10^6 \rfloor$ ticks for $u$ microseconds at the frequency
//! $f$, exact in `u128`, where the product of two 64-bit values fits. A
//! slice of fewer ticks than a period that fits 64 bits fits 64 bits as
//! well; a slice that does not, which only a period that `Ledger::new`
//! refuses allows, is refused too.

use super::{Parameters, SchedulerError};

/// The microseconds of a second.
const MICROS: u128 = 1_000_000;

/// The largest value of 64 bits, as a `u128`.
const WORD: u128 = u64::MAX as u128;

/// The body of `validate_parameters`: the two conversions and the checks.
pub(super) fn validate(parameters: Parameters, frequency: u64) -> Result<u64, SchedulerError> {
    let slice = ticks(parameters.time_slice, frequency);
    let period = ticks(parameters.replenish_period, frequency);
    if slice == 0 {
        return Err(SchedulerError::InvalidConfiguration);
    }
    if slice >= period {
        return Err(SchedulerError::InvalidConfiguration);
    }
    if slice > WORD {
        return Err(SchedulerError::InvalidConfiguration);
    }
    Ok(slice as u64)
}

/// A parameter $u$ in ticks at the frequency $f$, rounded down:
/// $\lfloor u f / 10^6 \rfloor$, exact in `u128`.
fn ticks(micros: u64, frequency: u64) -> u128 {
    micros as u128 * frequency as u128 / MICROS
}
