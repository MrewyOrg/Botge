//! Unit, property, parity-fixture, and Lean conformance tests for `botge-client-core`.
#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::assertions_on_result_states,
  reason = "unit, parity, and conformance tests assert errors and panics directly"
)]

mod conformance;
mod fixtures;
mod unit;
