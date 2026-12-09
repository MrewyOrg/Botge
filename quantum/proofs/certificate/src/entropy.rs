//! Shannon entropy of measured distributions and the collision entropy of the base register.

use crate::{config::Config, interval::Interval};

/// An enclosure of the Shannon entropy `H(p) = -Σ p log₂ p` in bits, with `0 log 0 = 0`.
#[must_use]
pub fn entropy(probabilities: &[Interval]) -> Interval {
  probabilities.iter().map(|p| p.entropy_term()).sum()
}

/// An enclosure of `S₂ = n_min`, the collision entropy of either reduction (`cor:entanglement`).
#[must_use]
pub fn collision_entropy(config: Config) -> Interval {
  Interval::point(f64::from(config.base().min(config.overlay())))
}

#[cfg(test)]
mod tests;
