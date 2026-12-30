---
title: 'Quantum Book Two: Spectral, Phase-Space & Semiclassical Analysis'
description:
  Pure-abstraction Lean 4 + Mathlib formalization of unbounded self-adjoint operators, Stone's
  theorem, phase-space transforms, dispersive/hydrogen dynamics, Weyl-Moyal calculus, trace ideals,
  Egorov's theorem, and Weyl's law on complex Hilbert space and R^n.
sidebar:
  order: 10
---

The `quantum2/` vertical is a standalone, pure-abstraction Lean 4 + Mathlib (`v4.36.0`)
formalization of **Spectral, Phase-Space, and Semiclassical Quantum Analysis** on abstract complex
Hilbert space `ℋ` and Euclidean continuum `ℝⁿ`. Unlike the five science emote verticals and `pqc/`,
**`quantum2/` adds no Discord slash command, no Python sidecar, no Rust crate, and no numerical
certificates**.

## Proof architecture

```mermaid
flowchart LR
  lean["BotgeQuantum2Lean (Parts 0–IV, 35 modules, 20 labels)"]
  lean --> audit["audit_axioms --write-owned (trustLevel = 0)"]
  audit --> spec["ExportSpec -> quantum2/proofs/spec.json"]
  audit --> paranoid["--paranoid (leanexport -> 5 Lean v4.36.0 kernels)"]
```

## Formalized parts & roadmap

- **Part 0 — Unbounded Operators, Stone's Theorem & Spectral Integrals (Active — 4 labels, 7
  modules)**: Wintner–Wielandt no-go theorem, von Neumann self-adjointness criterion, bounded
  resolvent algebra, and unitary Cayley transform (`thm:q2-selfadjoint-resolvent`); Stone's
  bijection via Bochner Laplace integrals and Yosida approximants, energy conservation, and
  Ehrenfest's identity (`thm:q2-stone-unitary-group`); continuous functional calculus on `C₀(ℝ, ℂ)`,
  finite Riesz–Markov–Kakutani spectral measures, Fourier–Stieltjes time evolution, Stone's interval
  formula, and eigenvalue atoms (`thm:q2-spectral-stone-formula`); and atomless continuous spectral
  subspaces, Wiener's Cesàro decay, Hilbert-space finite-rank approximation, and the RAGE theorem
  (`thm:q2-rage-theorem`).
- **Part I — Continuous Phase Space & Metaplectic Symmetry (Active — 4 labels, 7 modules)**:
  Continuous Weyl–Heisenberg operators, Gaussian vacuum projection, irreducibility, Schur's lemma,
  multiplicity decomposition, and Stone–von Neumann uniqueness (`thm:q2-stone-von-neumann`);
  cross-Wigner transform, uncertainty bound, translation/Fourier covariance, and Moyal orthogonality
  (`thm:q2-wigner-moyal`); Bargmann–Fock holomorphic isometry, reproducing kernel, growth bound, and
  Husimi Gaussian smoothing (`thm:q2-bargmann-husimi`); and extended metaplectic exact sequence
  `1 → 𝕋 → Mpᶜ(2n) → Sp(2n, ℝ) → 1`, global Wigner covariance, Mehler group, Maslov sign `(-1)ⁿ`,
  and harmonic oscillator generator (`thm:q2-metaplectic-mehler`).
- **Part II — Free Schrödinger Dispersion, Perturbations & Heat Integrals (Active — 4 labels, 7
  modules)**: unitary free Schrödinger group, Fresnel kernel, `L¹ → L^∞` and Riesz–Thorin
  `L^{r'} → L^r` decay, dyadic 1D Hardy–Littlewood–Sobolev, and non-endpoint Strichartz estimates
  (`thm:q2-free-schrodinger-strichartz`); abstract Kato–Rellich theorem, sharp Hardy inequality on
  `ℝⁿ` (`n ≥ 3`), infinitesimal Coulomb bound, hydrogen self-adjointness, stability floor `-Z²`, and
  negative-energy witness (`thm:q2-kato-rellich-hydrogen`); Chernoff's `√k` lemma, unbounded
  Trotter–Kato for 3D hydrogen, Gaussian heat semigroup, and ultracontractivity
  (`thm:q2-trotter-heat-kernel`); and Araki–Lieb–Thirring, compound matrices, Weyl log-majorization,
  and the Golden–Thompson trace inequality (`thm:q2-golden-thompson`).
- **Part III — Semiclassical Weyl Quantization & Moyal Calculus (Active — 4 labels, 7 modules)**:
  Wigner pairing, adjoint symmetry, `L¹` and Hilbert–Schmidt `L²` bounds, symplectic Fourier
  representation, and exact metaplectic covariance (`thm:q2-weyl-quantization`); Cotlar–Stein
  almost-orthogonality, phase-space partitions of unity, non-stationary phase kernel decay, and
  `ℏ`-uniform Calderón–Vaillancourt `L²` boundedness (`thm:q2-calderon-vaillancourt`); exact Moyal
  twisted convolution composition, quantitative all-order stationary phase remainders, and sharp
  `O(ℏ)`/`O(ℏ²)`/`O(ℏ³)` correspondence bounds (`thm:q2-moyal-stationary-phase`); and anti-Wick
  positivity, Gaussian symbol smoothing, and the semiclassical sharp Gårding inequality
  (`thm:q2-sharp-garding`).
- **Part IV — Trace-Class Integrals & Spectral Asymptotics (Active — 4 labels, 7 modules)**:
  Hilbert–Schmidt and trace-class ideals, exact integral-operator HS isometry, anti-Wick trace
  formula, and Weyl HS formula (`thm:q2-schatten-integral`); abstract and 1D/3D Birman–Schwinger
  bound-state bounds and Lieb–Thirring eigenvalue-moment inequalities with threshold splitting
  (`thm:q2-birman-schwinger-lieb-thirring`); Hamiltonian flows, Poisson–Moyal bridge, exact
  harmonic-oscillator Egorov propagation, and general `O(ℏ²)` semiclassical Egorov theorem
  (`thm:q2-egorov-theorem`); and `n`-torus Hermite–Bargmann eigenbasis with counting, thermal Gibbs,
  and anti-Wick semiclassical Weyl laws (`thm:q2-semiclassical-weyl-law`).

## Formal specification, lectures & checks

The specification ([Dark PDF](/Botge/papers/botge-quantum2.pdf) ·
[Light PDF](/Botge/papers/botge-quantum2-light.pdf) ·
[botge-quantum2.tex](https://github.com/MrewyOrg/Botge/blob/main/quantum2/docs/botge-quantum2.tex))
maps every `.tex` label 1-to-1 to `BotgeQuantum2Lean.AuditAxioms.texLabels` and
`quantum2/proofs/spec.json`, cross-checked by `scripts/botge_dev/proofs/quantum2_tex.py`.

Companion 16:9 Botge Prism Beamer decks packaged as `.pptx` with native speaker notes live under
`quantum2/lectures/` (all 14 lectures, `lecture-01` through `lecture-14-lookout`, complete across
Parts 0–IV and the closing Lookout synthesis).

```sh
uv sync --locked --group dev --group proofs
.venv/bin/botge-dev proofs quantum2
.venv/bin/botge-dev quality latex --only quantum2 --check-fresh
.venv/bin/botge-dev quality lectures --only quantum2 --audit
```
