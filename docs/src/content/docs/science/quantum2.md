---
title: 'Quantum Book Two: Spectral, Phase-Space & Semiclassical Analysis'
description:
  Pure-abstraction Lean 4 + Mathlib formalization of unbounded self-adjoint operators, Stone's
  theorem, spectral measures, and the RAGE theorem on complex Hilbert space and R^n.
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
  tex["quantum2/docs/botge-quantum2.tex"] --> lean["BotgeQuantum2Lean (Part 0 active)"]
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
- **Part I — Continuous Phase Space & Metaplectic Symmetry (Planned)**: Stone–von Neumann
  uniqueness, Wigner/Husimi/Bargmann–Fock integral transforms, continuous `Mp(2n)`, and Mehler
  propagator.
- **Part II — Free Schrödinger Dispersion, Perturbations & Heat Integrals (Planned)**: Fresnel
  kernel, Strichartz estimates, Hardy–Kato–Rellich, Coulomb hydrogen stability, Trotter–Kato, and
  Golden–Thompson.
- **Part III — Semiclassical Weyl Quantization & Moyal Calculus (Planned)**: Calderón–Vaillancourt,
  stationary phase, Moyal star product, and sharp Gårding inequality via anti-Wick quantization.
- **Part IV — Trace-Class Integrals & Spectral Asymptotics (Planned)**: Schatten ideals,
  Birman–Schwinger, Lieb–Thirring, Egorov's theorem, and semiclassical Weyl's law.

## Formal specification, lectures & checks

The specification ([Dark PDF](/Botge/papers/botge-quantum2.pdf) ·
[Light PDF](/Botge/papers/botge-quantum2-light.pdf) ·
[botge-quantum2.tex](https://github.com/MrewyOrg/Botge/blob/main/quantum2/docs/botge-quantum2.tex))
maps every `.tex` label 1-to-1 to `BotgeQuantum2Lean.AuditAxioms.texLabels` and
`quantum2/proofs/spec.json`, cross-checked by `scripts/botge_dev/proofs/quantum2_tex.py`.

Companion 16:9 Botge Prism Beamer decks packaged as `.pptx` with native speaker notes live under
`quantum2/lectures/` (Lectures 1–3 active in Milestone 1).

```sh
uv sync --locked --group dev --group proofs
.venv/bin/botge-dev proofs quantum2
.venv/bin/botge-dev quality latex --only quantum2 --check-fresh
.venv/bin/botge-dev quality lectures --only quantum2 --audit
```
