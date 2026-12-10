//! Exact integer-halving emission schedule mirroring `lean/monetary-invariants/MonetaryInvariants/EmissionSpec.lean`.

use crate::{Amount, BlockHeight};

/// Bitcoin-style halving interval (210,000 blocks per halving epoch).
pub const HALVING_INTERVAL: u64 = 210_000;

/// Initial block subsidy in atomic base units (50 * 10^8).
pub const INITIAL_SUBSIDY: Amount = 5_000_000_000;

/// Hard monetary supply cap in atomic base units (21,000,000 * 10^8).
pub const MAX_SUPPLY_CAP: Amount = 2_100_000_000_000_000;

/// Halving epoch index after which `epoch_subsidy` is identically zero (`2^33 > INITIAL_SUBSIDY`).
pub const TERMINAL_HALVING_EPOCH: u64 = 33;

/// Deterministic integer-halving subsidy for halving epoch `epoch` (`INITIAL_SUBSIDY >> epoch`).
pub const fn epoch_subsidy(epoch: u64) -> Amount {
    if epoch >= TERMINAL_HALVING_EPOCH {
        0
    } else {
        INITIAL_SUBSIDY >> epoch
    }
}

/// Block subsidy at 0-indexed `height`.
pub const fn block_subsidy(height: BlockHeight) -> Amount {
    epoch_subsidy(height / HALVING_INTERVAL)
}

/// Cumulative supply emitted across the first `epochs` complete halving epochs.
pub fn cumulative_epoch_supply(epochs: u64) -> Amount {
    let capped_epochs = epochs.min(TERMINAL_HALVING_EPOCH);
    let mut total: Amount = 0;
    let mut e = 0;
    while e < capped_epochs {
        total += HALVING_INTERVAL * epoch_subsidy(e);
        e += 1;
    }
    total
}

/// Cumulative supply emitted across the first `height` blocks (heights `0 .. height - 1`).
/// Proven equivalent to iterative summation by `MonetaryInvariants.cumulative_block_supply_eq_partial`.
pub fn cumulative_block_supply(height: BlockHeight) -> Amount {
    let full_epochs = height / HALVING_INTERVAL;
    let rem_blocks = height % HALVING_INTERVAL;
    cumulative_epoch_supply(full_epochs) + rem_blocks * epoch_subsidy(full_epochs)
}
