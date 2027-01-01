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
  across six layers plus the theorem-to-label registry (75 compiled library submodules, 7,227
  theorems, 1,537 definitions):

- **Part 0 — Core** (Theorems `0.1a`, `0.1b`, `0.2`, `0.3a`, `0.3b`, `0.4`):
  `Core/LinearPMapHelpers`, `HilbertComplex`, `MixedHodge`, `HodgeDirac`, `HodgeDiracSpectral`,
  `HodgeDiracQuadratic`, `FEEC`, `FEECSpectral`, `Complexification`. Closed-range Hodge
  decomposition, compactness/Fredholm/resolvent, mixed Hodge well-posedness, self-adjoint
  Hodge–Dirac, discrete spectral functional calculus, universal quadratic estimate, `ℤ/2`-grading
  supersymmetry, abstract FEEC convergence and spectral approximation, and complexified Hilbert
  complexes.
- **Part I — Discrete** (Theorems `1.1`, `1.2`, `1.3`): `Discrete/WeightedComplex`,
  `InvarianceEuler`, `DiscreteTorus`, `DiscretePoincare`. Weighted finite cochain complexes,
  discrete Hodge–Helmholtz, metric invariance and Euler–Poincaré, discrete `n`-torus exact spectrum,
  and discrete Poincaré inequality.
- **Part II — Flat `𝕋ⁿ`** (Theorems `2.1`, `2.2`, `2.3`, `2.4`): `Flat/ExteriorAlgebra`, `Sobolev`,
  `SobolevAnalysis`, `SobolevMultipliers`, `FlatCalculus`, `FlatDirac`, `FlatHodge`, `WedgeProduct`,
  `DeRhamRing`, `TorusBridge`. Exterior algebra and Bochner–Weitzenböck, Sobolev
  embedding/Rellich/multipliers, flat Hodge–Dirac, de Rham cohomology and cup-product ring, and
  rescaled DFT discrete-to-continuum bridge.
- **Part III — Curved `𝕋ⁿ`** (Theorems `3.1`, `3.2`, `3.3`, `3.4`): `Curved/MetricAlgebra`,
  `MetricWeight`, `RoughMetric`, `PeriodicBump`, `PeriodicMollifier`, `LipschitzWeights`,
  `LipschitzGarding`, `LipschitzMetric`, `CurvedFEEC`, `SmoothWeights`, `SmoothCommutators`,
  `SmoothBootstrap`, `SmoothLaplacianReg`, `SmoothMetric`. Three-tier regularity ladder: Tier A
  rough `L^∞` metrics (Thm 3.1), Tier B Lipschitz `W^{1,∞}` Gårding/Gaffney/spectrum (Thm 3.2),
  curved Fourier–Galerkin FEEC (Thm 3.3), and Tier C smooth `C^∞` elliptic bootstrap and smooth
  Hodge theorem (Thm 3.4).
- **Part IV — Complex & Kähler `𝕋^{2m}`** (Theorems `4.1`, `4.2`, `4.3`, `4.4`, `4.5`):
  `Kahler/SL2Lefschetz`, `ComplexExterior`, `ComplexHodgeStar`, `PointwiseLefschetz`,
  `KahlerSymbols`, `DolbeaultComplex`, `SmoothComplexForms`, `Dolbeault`, `HermitianMatrix`,
  `HermitianBidegree`, `CurvedKahlerAlgebra`, `CurvedKahlerZeroOrder`, `CurvedSmoothOps`,
  `CurvedSmoothComplex`, `CurvedKahlerTwisted`, `CurvedKahlerIdentities`, `CurvedDolbeaultHodge`,
  `CurvedKahler`, `HodgeRiemannPointwise`, `HodgeRiemannSmooth`, `HodgeRiemann`. Flat Dolbeault
  Hodge theory, Hodge symmetry, Serre duality, `𝔰𝔩₂(ℂ)` Hard Lefschetz, primitive decomposition,
  `∂∂̄`-lemma (Thms 4.1–4.2), curved Kähler identities and Hodge theory (Thms 4.3–4.4), and curved
  Hodge–Riemann bilinear relations with the Hodge Index Theorem (Thm 4.5).
- **Part V — Geometric, Spectral & Non-Self-Adjoint Frontiers** (Theorems `5.1`–`5.4`):
  `Frontiers/LeviCivita`, `BochnerWeitzenbock`, `BochnerRigidity`, `HeatSemigroup`, `MinMaxWeyl`,
  `McKeanSinger`, `PeriodicForms`, `WittenDeformation`, `TwistedComplex`, `TwistedHodge`,
  `AKMBisectorial`, `McIntoshIntegrals`, `McIntoshCalculus`, `PeriodicEllipticMatrix`,
  `PeriodicKatoSetup`, `PeriodicKatoSqrt`. Levi-Civita connection, curved Bochner–Weitzenböck and
  flatness rigidity (Thm 5.1); curved Hodge heat semigroup, Weyl bound, McKean–Singer supertrace,
  and flat Jacobi theta / spectral zeta (Thm 5.2); Witten deformation localization, twisted `U(1)`
  holonomy vanishing dichotomy, and Chern curvature `∂∂̄`-exactness (Thm 5.3); and AKM bisectorial
  calculus with the periodic Kato square-root theorem for `W^{1,∞}` elliptic matrices (Thm 5.4).
- **Registry** (all 26 `.tex` labels / 29 audited declarations): `Paper.lean` and
  `AuditAxioms.lean`. Thin theorem aliases and `trustLevel := 0` axiom audit.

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
