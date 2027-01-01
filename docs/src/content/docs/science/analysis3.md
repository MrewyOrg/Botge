---
title: 'Analysis Book Three: Harmonic Analysis & Paradifferential Calculus'
description:
  Pure-abstraction Lean 4 + Mathlib formalization of Littlewood–Paley theory, Besov and
  Triebel–Lizorkin spaces, and Bony paradifferential calculus on the n-torus.
sidebar:
  order: 9
---

The `analysis3/` vertical is a standalone, pure-abstraction Lean 4 + Mathlib (`v4.36.0`)
formalization of modern harmonic analysis, function spaces, and Bony's paradifferential calculus on
the unit `n`-torus `𝕋ⁿ`. Unlike the five science emote verticals and `pqc/`, **`analysis3/` adds no
Discord slash command, no Python sidecar, no Rust crate, and no numerical certificates**.

## Proof architecture

```mermaid
flowchart LR
  tex["analysis3/docs/botge-analysis3.tex"] --> lean["BotgeAnalysis3Lean (7,007 thm, 1,181 def)"]
  lean --> audit["audit_axioms --write-owned (trustLevel = 0)"]
  audit --> spec["ExportSpec -> analysis3/proofs/spec.json"]
  audit --> paranoid["--paranoid (leanexport -> 5 Lean v4.36.0 kernels)"]
```

## Formalized parts & capstone

- **Part 0 — Real-Variable Core (Theorems 0.1–0.5)**: Layer-cake formula and Marcinkiewicz
  interpolation, σ-finite abelian group Young convolution, Minkowski and Khintchine inequalities,
  periodic Hardy–Littlewood maximal theorem, Hilbert-to-Hilbert (`H₁ → H₂`) Calderón–Zygmund
  decomposition and singular integrals with uniqueness in measure, and Calderón–Mellin unitary-flow
  duality and ergodic pinching.
- **Part I — Periodic Distributions & Littlewood–Paley Theory (Theorems 1.1–1.4 + Cor. 1.3c)**:
  Periodic distributions and multidimensional Poisson summation, smooth dyadic partitions and
  Bernstein inequalities, sharp `⌊n/2⌋ + 1` toroidal Mihlin–Hörmander multipliers with bounded Riesz
  transforms, and the Littlewood–Paley square-function and `H^{k,p} = W^{k,p}` equivalences.
- **Part II — Besov & Hölder–Zygmund Spaces (Theorems 2.1–2.4)**: Completeness, partition
  invariance, order-0 multipliers, and Bessel lifting on `B^s_{p,q}(𝕋ⁿ)`; embeddings and
  compactness; Hölder–Zygmund characterizations `B^s_{∞,∞} = C^{k,α}` and `B^1_{∞,∞} = Λ_*`; and
  duality `(B^s_{p,q})* ≅ B^{-s}_{p',q'}`.
- **Part III — Fefferman–Stein & Triebel–Lizorkin Spaces (Theorems 3.1–3.3)**: Fefferman–Stein
  vector-valued and Peetre maximal inequalities, completeness, invariance, and lifting on
  `F^s_{p,q}(𝕋ⁿ)`, classical identifications (`F^0_{p,2} = L^p`, `F^s_{p,2} = H^{s,p}`,
  `F^k_{p,2} = W^{k,p}`), Minkowski comparisons, and Jawerth–Franke embeddings.
- **Part IV — Paradifferential Calculus & Elliptic Regularity (Theorems 4.1–4.5)**: Bony
  decomposition, paraproduct, remainder, and algebra laws; paralinearization and Moser composition;
  physical-frequency (`2π k`) `Γ^m_r(𝕋ⁿ)` symbolic calculus over Métivier spaces (`W^{k,∞}` at
  `r = k ∈ ℕ`, `C_*^r` for `r ∉ ℕ`); two-sided finite Neumann-series elliptic parametrix; Bony's
  low-regularity nonlinear elliptic bootstrap (`u ∈ B^{min(t+2, s+r)}_{p,q}` → `B^{t+2}_{p,q}` →
  `C^∞`), including the critical threshold `s > 2 + n/p`; and Triebel–Lizorkin paradifferential
  calculus on `F^s_{p,q}(𝕋ⁿ)`.
- **Part V — Paradifferential Frontiers (Theorems 5.1–5.4)**: Noncommutative matrix paradifferential
  systems, parametrices, and elliptic bootstrap; sharp Gårding coercivity via a Dunford–Riesz
  Hermitian square root, zero-loss skew-Hermitian energy bounds, and Lax–Milgram Sobolev lifting;
  the Gubinelli–Imkeller–Perkowski paracontrolled commutator and rough periodic Anderson model; and
  heat-semigroup smoothing, semilinear parabolic `C^∞` bootstrap with `L^∞` continuation, and
  zero-loss rough-velocity transport uniqueness.

## Formal specification & checks

The specification ([Dark PDF](/Botge/papers/botge-analysis3.pdf) ·
[Light PDF](/Botge/papers/botge-analysis3-light.pdf) ·
[botge-analysis3.tex](https://github.com/MrewyOrg/Botge/blob/main/analysis3/docs/botge-analysis3.tex))
maps all 26 `.tex` labels (25 theorems plus `cor:riesz-transforms`) to 26 audited Lean theorem
declarations in `BotgeAnalysis3Lean.AuditAxioms.texLabels` and `analysis3/proofs/spec.json`,
cross-checked by `scripts/botge_dev/proofs/analysis3_tex.py`.

The companion explanatory monograph ([Dark PDF](/Botge/papers/botge-analysis3-book.pdf) ·
[Light PDF](/Botge/papers/botge-analysis3-book-light.pdf) ·
[botge-analysis3-book.tex](https://github.com/MrewyOrg/Botge/blob/main/analysis3/docs/botge-analysis3-book.tex))
provides geometric intuition, worked low-dimensional examples, failure modes, and self-contained
proofs faithful to `BotgeAnalysis3Lean`, paired with an 18-lecture graduate Beamer/PPTX course in
`analysis3/lectures/`.

```sh
uv sync --locked --group dev --group proofs
(cd analysis3/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs analysis3
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs analysis3 --paranoid
```
