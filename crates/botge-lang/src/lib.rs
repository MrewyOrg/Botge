//! Bounded Rust wrapper for the formally verified `botge_lang` Lean 4 compiler binary.
//!
//! Invokes the compiled Lean executable over stdin/stdout JSON with strict source-size,
//! stdout-size, and wall-clock limits and decodes its canonical [`RenderPlan`].

mod compiler;
mod error;
mod plan;

#[cfg(test)]
mod tests;

#[doc(inline)]
pub use compiler::{Compiler, ENV_BOTGE_LANG_BIN, MAX_SOURCE_BYTES, MAX_STDOUT_BYTES};
#[doc(inline)]
pub use error::LangError;
#[doc(inline)]
pub use plan::{
  CanonicalTransform, ColorTransform, CompiledItem, Diagnostic, Dihedral, RenderPlan, Rgb,
  TemporalTransform,
};

// Keep native test allocation behavior aligned with the executable.
#[cfg(all(test, not(miri)))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;
