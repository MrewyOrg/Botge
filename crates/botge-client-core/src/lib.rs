//! Verified pure-Rust client core shared across Botge TUI, WebAssembly, and native clients.

#![forbid(unsafe_code)]

pub mod catalog_sync;
pub mod discovery;
pub mod guess;
pub mod oauth;
pub mod validation;
pub mod wire;

#[cfg(test)]
mod tests;
