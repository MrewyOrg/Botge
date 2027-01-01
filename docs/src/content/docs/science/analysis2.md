---
title: 'Analysis Book Two: Hodge–Dirac & de Rham'
description:
  Pure-abstraction Lean 4 + Mathlib formalization of modern Hodge–Dirac theory, Hilbert complexes,
  and de Rham cohomology on the n-torus.
sidebar:
  order: 8
---

The `analysis2/` vertical is a standalone, pure-abstraction Lean 4 + Mathlib (`v4.36.0`)
formalization of modern Hodge–Dirac theory, Hilbert complexes, and de Rham cohomology on the
`n`-torus `𝕋ⁿ`. Unlike the five science emote verticals and `pqc/`, **`analysis2/` adds no Discord
slash command, no Python sidecar, no Rust crate, and no numerical certificates**.

## Proof architecture

```mermaid
flowchart LR
  tex["analysis2/docs/botge-analysis2.tex"] --> lean["BotgeAnalysis2Lean (7,227 thm, 1,537 def)"]
  lean --> audit["audit_axioms --write-owned (trustLevel = 0)"]
  audit --> spec["ExportSpec -> analysis2/proofs/spec.json"]
  audit --> paranoid["--paranoid (leanexport -> 5 Lean v4.36.0 kernels)"]
```

## Formalized parts & regularity ladder

- **Part 0 — Abstract Core (Theorems 0.1a–0.4)**: Closed-range Hodge decomposition, compactness,
  Fredholmness, and compact resolvent; Brezzi mixed Hodge–Laplace well-posedness; universal
  self-adjointness and discrete spectral functional calculus with quadratic estimates for the
  Hodge–Dirac operator `D = T + T*`; and abstract finite element exterior calculus (FEEC)
  convergence with spurious-free spectral approximation.
- **Part I — Discrete Weighted Complexes (Theorems 1.1–1.3)**: Weighted finite-dimensional cochain
  complexes, discrete Hodge–Helmholtz decomposition, metric-weight invariance, Euler–Poincaré
  invariance, and the exact discrete `n`-torus spectrum.
- **Part II — Flat `𝕋ⁿ` & DFT Bridge (Theorems 2.1–2.4)**: Exterior algebra and Bochner–Weitzenböck
  identity, periodic Sobolev spaces `H^s(𝕋ⁿ; Λ^k)` with embedding, Rellich–Kondrachov compactness,
  and multipliers, flat Hodge–Dirac spectral calculus and de Rham cohomology, and an exact `O(N⁻²)`
  rescaled discrete-to-continuum DFT bridge.
- **Part III — Curved `𝕋ⁿ` Regularity Ladder (Theorems 3.1–3.4)**:
  - **Tier A (Theorem 3.1)**: Arbitrary measurable `L^∞` metrics with zero derivatives.
  - **Tier B (Theorem 3.2)**: Lipschitz `W^{1,∞}` metrics via mollified Gårding and Gaffney
    inequalities, yielding compact resolvent and discrete Hodge–Dirac spectra.
  - **Curved FEEC (Theorem 3.3)**: Uniformly `L²_g`-bounded Fourier–Galerkin subcomplexes with
    quasi-optimal mixed convergence and spurious-free eigenvalues.
  - **Tier C (Theorem 3.4)**: Smooth `C^∞` metrics with all-order Nirenberg elliptic bootstrap,
    `C^∞` regularity of weak harmonic forms, smooth Green's operator, unique `L²_g`-orthogonal
    smooth curved Hodge decomposition, canonical de Rham isomorphism, Betti numbers `n.choose k`,
    vanishing Euler characteristic (`n ≥ 1`), and smooth curved Poincaré duality.
- **Part IV — Complex & Kähler Hodge Theory on `(𝕋^{2m}, J₀, g)` (Theorems 4.1–4.5)**:
  - **Flat Kähler (Theorems 4.1–4.2)**: Dolbeault Hodge decomposition, Hodge symmetry, Serre
    duality, Hodge decomposition of complexified de Rham cohomology, `𝔰𝔩₂(ℂ)` Hard Lefschetz,
    primitive decomposition, and the flat `∂∂̄`-lemma.
  - **Curved Kähler (Theorems 4.3–4.4)**: Pointwise Hermitian diagonalization and curved Kähler
    identities (`[Λ_g, d^c] = d*_g`, `[Λ_g, ∂̄] = -i ∂*_g`, `[Λ_g, ∂] = i ∂̄*_g`,
    `Δ_g = 2 Δ_{∂,g} = 2 Δ_{∂̄,g}`, `[Δ_g, L_g] = [Δ_g, Λ_g] = 0`), curved Dolbeault Hodge
    decomposition, metric-independent Hodge numbers `h^{p,q}_g = m.choose p * m.choose q`, Hodge
    symmetry, metric-independent wedge Serre duality, curved Hard Lefschetz and primitive
    decomposition, and the explicit curved `∂∂̄`-lemma (`β = 4 ∂̄*_g ∂*_g G_g² α`).
  - **Curved Hodge–Riemann & Index (Theorem 4.5)**: Pointwise Weil identity, curved Hodge–Riemann
    bilinear positivity on primitive harmonic `(p,q)`-spaces, orthogonality across distinct
    Lefschetz components, and the Hodge Index signature formula.
- **Part V — Geometric, Spectral & Non-Self-Adjoint Frontiers (Theorems 5.1–5.4)**:
  - **Curved Bochner Rigidity (Theorem 5.1)**: Levi-Civita connection, Riemann and Ricci tensors,
    curved Bochner–Weitzenböck identity on `1`-forms (`+Ric_g`), Bochner flatness rigidity of
    `(𝕋ⁿ, g)`, and the positive-Ricci obstruction corollary.
  - **Heat Semigroup & McKean–Singer (Theorem 5.2)**: Curved Hodge heat semigroup `e^{-t Δ_g}`,
    Gårding–Rayleigh Weyl counting bound, trace-class heat operator, McKean–Singer supertrace
    (`χ(𝕋ⁿ) = 0`), flat Jacobi theta short-time asymptotic, and flat spectral zeta convergence
    (`Re(s) > n/2`).
  - **Witten Deformation & Twisted `U(1)` Hodge (Theorem 5.3)**: Witten Betti invariance, exact flat
    Witten–Bochner identity, `O(s⁻²)` critical-point localization, flat `U(1)` holonomy Bochner
    vanishing dichotomy (`α ∉ (2πℤ)ⁿ ↔ H^k_{d_A} = 0`), and Chern curvature `∂∂̄`-exactness.
  - **AKM Bisectorial & Periodic Kato Square Root (Theorem 5.4)**: Abstract AKM topological Hodge
    splitting, uniform bisectorial resolvent bounds, McIntosh Calderón/`sgn(Π_B)` calculus, abstract
    Kato square root, and the periodic Kato square-root theorem `dom(√(-div(A∇))) = H¹(𝕋ⁿ; ℂ)` for
    real non-symmetric `A ∈ W^{1,∞}(𝕋ⁿ; M_n(ℝ))`.

## Formal specification & checks

The specification ([Dark PDF](/Botge/papers/botge-analysis2.pdf) ·
[Light PDF](/Botge/papers/botge-analysis2-light.pdf) ·
[botge-analysis2.tex](https://github.com/MrewyOrg/Botge/blob/main/analysis2/docs/botge-analysis2.tex))
maps all 26 `.tex` theorem labels to 29 audited Lean theorem declarations in
`BotgeAnalysis2Lean.AuditAxioms.texLabels` and `analysis2/proofs/spec.json`, cross-checked by
`scripts/botge_dev/proofs/analysis2_tex.py`.

The companion explanatory monograph ([Dark PDF](/Botge/papers/botge-analysis2-book.pdf) ·
[Light PDF](/Botge/papers/botge-analysis2-book-light.pdf) ·
[botge-analysis2-book.tex](https://github.com/MrewyOrg/Botge/blob/main/analysis2/docs/botge-analysis2-book.tex))
provides geometric intuition, worked low-dimensional examples, failure modes, and self-contained
proofs faithful to `BotgeAnalysis2Lean`.

```sh
uv sync --locked --group dev --group proofs
(cd analysis2/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs analysis2
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs analysis2 --paranoid
```
