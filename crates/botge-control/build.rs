//! Declares the `coverage_nightly` cfg used by `cargo-llvm-cov`.

fn main() {
  println!("cargo::rustc-check-cfg=cfg(coverage_nightly)");
}
