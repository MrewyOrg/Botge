---
title: 'Quantum Book Three: Scattering, Many-Body, Magnetic & Nonlinear'
description:
  Pure-abstraction Lean 4 + Mathlib formalization of scattering theory, many-body stability of
  matter, magnetic Schrödinger operators, defect measures, NLS, Hartree, and quantum ergodicity
  built atop Quantum Book Two.
sidebar:
  order: 11
---

The `quantum3/` vertical is a standalone, pure-abstraction Lean 4 + Mathlib (`v4.36.0`)
formalization of **Scattering, Many-Body Stability, Magnetic Fields, and Nonlinear Quantum
Dynamics**, importing `BotgeQuantum2Lean` via a Lake local path dependency. Unlike the five science
emote verticals and `pqc/`, **`quantum3/` adds no Discord slash command, no Python sidecar, no Rust
crate, and no numerical certificates**.

## Proof architecture

```mermaid
flowchart LR
  q2["BotgeQuantum2Lean (quantum2/)"] --> lean["BotgeQuantum3Lean (Parts I–II active)"]
  lean --> audit["audit_axioms --write-owned (trustLevel = 0)"]
  audit --> spec["ExportSpec -> quantum3/proofs/spec.json"]
  audit --> paranoid["--paranoid (leanexport -> 5 Lean v4.36.0 kernels)"]
```

## Formalized parts & roadmap

- **Part I — Quantum Scattering Theory, Wave Operators & Mourre Theory (Active — 4 labels, 6
  modules)**: Møller wave operators, intertwining, chain rule, orthogonality to bound states, and
  short-range Cook's method on `ℝⁿ` (`thm:q3-wave-operators-cook`); Kato smoothness, trace-class
  resolvent/perturbation completeness, Pearson convergence, and 1D barrier unitarity
  (`thm:q3-kato-rosenblum-pearson`); quantum virial theorem, dilation group, Mourre
  finite-multiplicity, and limiting absorption principle (`thm:q3-mourre-virial-lap`); and free
  escape plus Enss phase-space asymptotic completeness (`thm:q3-enss-phase-space`).
- **Part II — Many-Body Quantum Mechanics & Stability of Matter (Active — 4 labels, 6 modules)**:
  finite-mode fermionic Fock space with Jordan–Wigner CAR algebra, Pauli density-matrix bounds,
  Slater determinants, and the unconditional 3D kinetic Lieb–Thirring inequality
  (`thm:q3-fermionic-fock-lt`); pointwise/integrated IMS localization formula, `R⁻²` error scaling,
  and HVZ threshold bounds (`thm:q3-ims-hvz`); Laplace–Gaussian Coulomb positivity, strict convexity
  and uniqueness of the Thomas–Fermi functional, atomic `Z^{7/3}` scaling, and Legendre lower bounds
  (`thm:q3-thomas-fermi`); and Gaussian–Onsager Coulomb splitting, variational Teller no-binding,
  first-kind atomic stability, extensive linear-in-`(N + K)` stability of matter, and a
  negative-energy witness contrasting bosonic collapse (`thm:q3-stability-of-matter`).
- **Part III — Magnetic Schrödinger Operators & Semiclassical Measures (Planned — 4 labels, 6
  modules)**: magnetic Laplacians and gauge covariance, diamagnetic inequality, Landau levels, and
  invariant semiclassical defect measures.
- **Part IV — Nonlinear Schrödinger, Hartree & Quantum Ergodicity (Planned — 4 labels, 6 modules)**:
  Strichartz NLS well-posedness, conservation and Glassey virial blow-up, Hartree mean-field limit,
  and Shnirelman–Zelditch quantum ergodicity.

## Formal specification, lectures & checks

The specification ([Dark PDF](/Botge/papers/botge-quantum3.pdf) ·
[Light PDF](/Botge/papers/botge-quantum3-light.pdf) ·
[botge-quantum3.tex](https://github.com/MrewyOrg/Botge/blob/main/quantum3/docs/botge-quantum3.tex))
maps every `.tex` label 1-to-1 to `BotgeQuantum3Lean.AuditAxioms.texLabels` and
`quantum3/proofs/spec.json`, cross-checked by `scripts/botge_dev/proofs/quantum3_tex.py`.

Companion 16:9 Botge Prism Beamer decks packaged as `.pptx` with native speaker notes live under
`quantum3/lectures/` (Lectures 1–6 active in Milestones 1–2).

```sh
uv sync --locked --group dev --group proofs
.venv/bin/botge-dev proofs quantum3
.venv/bin/botge-dev quality latex --only quantum3 --check-fresh
.venv/bin/botge-dev quality lectures --only quantum3 --audit
```
