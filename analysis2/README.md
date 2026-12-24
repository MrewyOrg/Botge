# Analysis Book Two (`analysis2/`)

A standalone, pure-abstraction, zero-backdoor Lean 4 + Mathlib (`v4.36.0`) formalization of modern
Hodge–Dirac theory, Hilbert complexes, and de Rham cohomology on the `n`-torus `𝕋ⁿ`. There are no
numerical certificates, no Python sidecar, no Rust crate, and no Discord command in this vertical.

## Layout

- `analysis2/docs/botge-analysis2.tex` / `botge-analysis2.pdf`: Mathematical monograph and
  specification (dark-mode default PDF compiled from `docs/latex/botge-spec.sty`).
- `analysis2/docs/botge-analysis2-book.tex` / `botge-analysis2-book.pdf` /
  `botge-analysis2-book-christmas.pdf`: Companion explanatory monograph (hybrid graduate textbook
  and self-contained proof exposition), plus the festive Christmas Edition PDF.
- `analysis2/proofs/lean/` (`BotgeAnalysis2Lean`): Zero-backdoor Lean 4 + Mathlib proofs organized
  across four layers plus the theorem-to-label registry:

- **Part 0 — Core** (Theorems `0.1a`, `0.1b`, `0.2`, `0.3a`, `0.3b`, `0.4`):
  `Core/LinearPMapHelpers`, `HilbertComplex`, `MixedHodge`, `HodgeDirac`, `HodgeDiracSpectral`,
  `FEEC`, `Complexification`. Closed-range Hodge decomposition, compactness/Fredholm/resolvent,
  mixed Hodge well-posedness, self-adjoint Hodge–Dirac, discrete spectral functional calculus and
  quadratic estimate, abstract FEEC convergence, and complexified Hilbert complexes.
- **Part I — Discrete** (Theorems `1.1`, `1.2`, `1.3`): `Discrete/WeightedComplex`,
  `InvarianceEuler`, `DiscreteTorus`. Weighted finite cochain complexes, discrete Hodge–Helmholtz,
  metric invariance and Euler–Poincaré, and discrete `n`-torus exact spectrum.
- **Part II — Flat `𝕋ⁿ`** (Theorems `2.1`, `2.2`, `2.3`, `2.4`): `Flat/ExteriorAlgebra`, `Sobolev`,
  `SobolevAnalysis`, `SobolevMultipliers`, `FlatCalculus`, `FlatDirac`, `FlatHodge`, `TorusBridge`.
  Exterior algebra and Bochner–Weitzenböck, Sobolev embedding/Rellich/multipliers, flat Hodge–Dirac
  and de Rham cohomology, and rescaled DFT discrete-to-continuum bridge.
- **Part III — Curved `𝕋ⁿ`** (Theorems `3.1`, `3.2`, `3.3`, `3.4`): `Curved/MetricAlgebra`,
  `MetricWeight`, `RoughMetric`, `PeriodicBump`, `PeriodicMollifier`, `LipschitzWeights`,
  `LipschitzGarding`, `LipschitzMetric`, `CurvedFEEC`, `SmoothWeights`, `SmoothCommutators`,
  `SmoothBootstrap`, `SmoothLaplacianReg`, `SmoothMetric`. Three-tier regularity ladder: Tier A
  rough `L^∞` metrics (Thm 3.1), Tier B Lipschitz `W^{1,∞}` Gårding/Gaffney/spectrum (Thm 3.2),
  curved Fourier–Galerkin FEEC (Thm 3.3), and Tier C smooth `C^∞` elliptic bootstrap and smooth
  Hodge theorem (Thm 3.4).
- **Part IV — Complex & Kähler `𝕋^{2m}`** (Theorems `4.1`, `4.2`, `4.3`, `4.4`):
  `Kahler/SL2Lefschetz`, `ComplexExterior`, `ComplexHodgeStar`, `PointwiseLefschetz`,
  `KahlerSymbols`, `DolbeaultComplex`, `SmoothComplexForms`, `Dolbeault`, `HermitianMatrix`,
  `HermitianBidegree`, `CurvedKahlerAlgebra`, `CurvedKahlerZeroOrder`, `CurvedSmoothOps`,
  `CurvedSmoothComplex`, `CurvedKahlerTwisted`, `CurvedKahlerIdentities`, `CurvedDolbeaultHodge`,
  `CurvedKahler`. Flat Dolbeault Hodge theory, Hodge symmetry, Serre duality, `𝔰𝔩₂(ℂ)` Hard
  Lefschetz, primitive decomposition, and `∂∂̄`-lemma (Thms 4.1–4.2), plus curved Kähler identities
  and Hodge theory for smooth periodic Hermitian Kähler metrics (Thms 4.3–4.4).
- **Registry** (all 21 `.tex` labels): `Paper.lean` and `AuditAxioms.lean`. Thin theorem aliases and
  `trustLevel := 0` axiom audit.

## Verification

```sh
cd analysis2/proofs/lean
lake build
lake lint
lake build audit_axioms
lake exe audit_axioms
```

For per-module kernel replay:

```sh
cd analysis2/proofs/lean
lake env leanchecker BotgeAnalysis2Lean.Curved.SmoothMetric
```

To compile the LaTeX specification (from repository root):

```sh
TEXINPUTS="$PWD/docs/latex:" latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -outdir=analysis2/docs analysis2/docs/botge-analysis2.tex
```
