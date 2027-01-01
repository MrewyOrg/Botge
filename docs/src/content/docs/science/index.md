---
title: Science
description:
  Formally verified Quantum, Chemistry, Analysis, Robotics, and Orbital sidecars for Botge.
sidebar:
  order: 1
---

Botge includes five optional, CPU-only scientific sidecars backed by formal Lean 4, SymPy/Z3, and
interval/exhaustive certificate proofs:

- **[Quantum Emotes](/Botge/science/quantum/)**: Samples a spectral Bell Q# circuit
  (`EntangleStack`, 16-qubit ceiling) for `/quantum-emote pair`, and propagates an emote on an
  8-qubit discrete `16×16` Talbot torus (`SampleTalbot2D`) for `/quantum-emote talbot`.
- **[Quantum Book Two: Spectral, Phase-Space & Semiclassical Analysis](/Botge/science/quantum2/)**:
  Pure-abstraction Lean 4 + Mathlib formalization of unbounded self-adjoint operators, Stone's
  theorem, continuous phase-space transforms, dispersive and hydrogen dynamics, Weyl–Moyal calculus,
  trace ideals, Egorov's theorem, and Weyl's law on complex Hilbert space and `ℝⁿ`, with **no slash
  command, no Python sidecar, no Rust crate, and no numerical certificates**.
- **[Quantum Book Three: Scattering, Many-Body, Magnetic & Nonlinear](/Botge/science/quantum3/)**:
  Pure-abstraction Lean 4 + Mathlib formalization of scattering theory, many-body stability of
  matter, magnetic Schrödinger operators, defect measures, NLS, Hartree, and quantum ergodicity
  built atop `quantum2`, with **no slash command, no Python sidecar, no Rust crate, and no numerical
  certificates**.
- **[Organic Chemistry Emotes](/Botge/science/chemistry/)**: Evaluates eight heavy-atom-balanced
  SMARTS reaction templates across a 32-substrate organic atlas in RDKit for `/react-emote`.
- **[Analysis & Path Integrals](/Botge/science/analysis/)**: Samples an exact Cholesky Gaussian
  bridge over a 1D Euclidean harmonic lattice with Mehler continuum convergence metrics for
  `/path-emote`, and pictures the SU(3) gauge tiers with `/gauge-emote`.
- **[Robotics Compose Arm](/Botge/science/robotics/)**: Places one to four catalog emotes with a
  CPU-only MuJoCo arm for `/robot-emote`, then checks layout, reach, and pitch stability.
- **[Orbital Three-Body Dynamics](/Botge/science/orbital/)**: Evolves three catalog emotes under
  unsoftened Newtonian gravity via Mikkola-Tanikawa `LogH` Yoshida-4 integration for `/orbit-emote`.
- **[Post-Quantum Control-Plane Cryptography](/Botge/science/pqc/)**: Backs `botge-control` with
  hybrid `X25519` + `ML-KEM-768` and `Ed25519` + `ML-DSA-65` Rust cryptography (`crates/botge-pqc`),
  with **no slash command and no Python sidecar**.
- **[Analysis Book Two: Hodge–Dirac & de Rham](/Botge/science/analysis2/)**: Pure-abstraction Lean
  4 + Mathlib formalization of modern Hodge–Dirac theory, Hilbert complexes, de Rham and curved
  Kähler Hodge theory (with Hodge–Riemann relations), and Part V frontiers (Bochner rigidity, heat
  semigroups/McKean–Singer, Witten deformation/twisted `U(1)` Hodge, and AKM bisectorial/periodic
  Kato square root) on `𝕋ⁿ`, with **no slash command, no Python sidecar, no Rust crate, and no
  numerical certificates**.
- **[Analysis Book Three: Harmonic Analysis & Paradifferential](/Botge/science/analysis3/)**:
  Pure-abstraction Lean 4 + Mathlib formalization of Littlewood–Paley theory, Besov and
  Triebel–Lizorkin spaces, Bony paradifferential calculus, and Part V frontiers (matrix elliptic
  systems, sharp Gårding, paracontrolled Anderson, and parabolic/transport PDEs) on `𝕋ⁿ`, with **no
  slash command, no Python sidecar, no Rust crate, and no numerical certificates**.
- **[The Botge Theorem: Multi-Scale Compositing](/Botge/science/theorem/)**: Pure-abstraction Lean 4
  formalization of multi-scale Porter–Duff `(base, overlay)` compositing, single-input normalization
  (wavelet detail boost and perceptual $L^2$ contrast), and Bony paradifferential analysis on `𝕋ⁿ`
  built atop `analysis3`, with **no slash command, no Python sidecar, no Rust crate, and no
  numerical certificates**.

All five sidecars enforce a **zero-classical-fallback** contract: if a sidecar is offline, rejects
an input, or exhausts its budget, Botge reports the failure ephemerally instead of faking an
outcome.

## Vertical comparison

| Vertical  | Command & runtime         | Lean library         | `.tex`     | Checks               |
| --------- | ------------------------- | -------------------- | ---------- | -------------------- |
| Quantum   | `/quantum-emote` Q# 3090  | `BotgeLean`          | 24 (I–III) | SymPy/Z3, QIR, 50d   |
| Quantum2  | None (pure Lean + TeX)    | `BotgeQuantum2Lean`  | 20 (0–IV)  | Lean 4, TeX          |
| Quantum3  | None (pure Lean + TeX)    | `BotgeQuantum3Lean`  | 16 (I–IV)  | Lean 4, TeX          |
| Chemistry | `/react-emote` RDKit 3091 | `BotgeChemLean`      | 23 (I–II)  | SymPy/Z3, 5,120 cert |
| Analysis  | `/path-emote` NumPy 3092  | `BotgeAnalysisLean`  | 35 (I–IV)  | SymPy/Z3, 50d mpmath |
| Analysis2 | None (pure Lean + TeX)    | `BotgeAnalysis2Lean` | 26 (0–V)   | Lean 4, TeX          |
| Analysis3 | None (pure Lean + TeX)    | `BotgeAnalysis3Lean` | 26 (0–V)   | Lean 4, TeX          |
| Theorem   | None (pure Lean + TeX)    | `BotgeTheoremLean`   | 5 (thm)    | Lean 4, TeX          |
| Robotics  | `/robot-emote` MuJoCo     | `BotgeRoboticsLean`  | 14         | SymPy/Z3, mpmath     |
| Orbital   | `/orbit-emote` LogH       | `BotgeOrbitalLean`   | 18         | SymPy/Z3, 50d mpmath |
| PQC       | None (Rust `botge-pqc`)   | `BotgePqcLean`       | 15         | SymPy/Z3, Rust rel   |

## Verification pipeline

```mermaid
flowchart LR
  tex["LaTeX spec (.tex)"] --> lean["Lean 4 + Mathlib (lake build, lint, leanchecker)"]
  lean --> audit["audit_axioms --write-owned (trustLevel = 0)"]
  audit --> spec["ExportSpec -> spec.json"]
  spec --> xcheck["Rust include_str!, Python checks & .tex parity"]
  audit --> paranoid["--paranoid (leanexport -> 5 Lean v4.36.0 kernels)"]
```

Every proof suite disallows `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, and `set_option`. `audit_axioms --write-owned` verifies
that every owned declaration uses only `[propext, Classical.choice, Quot.sound]` and exports all
required specification theorems into `owned.txt`. Pure Python confirms those required theorems
appear in both `owned.txt` and `export.ndjson` before `--paranoid` replays the exported cone across
five independent Lean `v4.36.0` kernels (`leanchecker-paranoid`, `lean4lean`, `con-leche`,
`con-ron`, and `nanoda_bin`).

Core protocol proofs in `proofs/lean/` (`BotgeCoreLean`, 38 milestone theorems covering tickets,
stack controls, catalog restore, and `botge-control`) run `--paranoid` on every CI run; Mathlib
science suites run `--paranoid` on `main` release PRs, weekly Sunday runs, and manual dispatches.
See [Testing & Tooling](/Botge/development/testing-and-tooling/) and
[CI & Releases](/Botge/development/ci-and-releases/).

## Formal LaTeX specifications

Browse all compiled papers on the [PDF index](/Botge/papers/) (dark and light themes):

- **Quantum Emotes**: [Dark PDF](/Botge/papers/botge-quantum.pdf) ·
  [Light PDF](/Botge/papers/botge-quantum-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/quantum/docs/botge-quantum.tex)
- **Quantum Book Two (Spectral, Phase-Space & Semiclassical Analysis)**:
  [Dark PDF](/Botge/papers/botge-quantum2.pdf) · [Light PDF](/Botge/papers/botge-quantum2-light.pdf)
  · [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/quantum2/docs/botge-quantum2.tex)
- **Quantum Book Three (Scattering, Many-Body, Magnetic & Nonlinear)**:
  [Dark PDF](/Botge/papers/botge-quantum3.pdf) · [Light PDF](/Botge/papers/botge-quantum3-light.pdf)
  · [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/quantum3/docs/botge-quantum3.tex)
- **Organic Chemistry Emotes**: [Dark PDF](/Botge/papers/botge-chemistry.pdf) ·
  [Light PDF](/Botge/papers/botge-chemistry-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/chemistry/docs/botge-chemistry.tex)
- **Analysis, Lattice Gauge Theory & 2D Yang–Mills**: [Dark PDF](/Botge/papers/botge-analysis.pdf) ·
  [Light PDF](/Botge/papers/botge-analysis-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/analysis/docs/botge-analysis.tex)
- **Analysis Book One (Explanatory Companion Monograph)**:
  [Dark PDF](/Botge/papers/botge-analysis-book.pdf) ·
  [Light PDF](/Botge/papers/botge-analysis-book-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/analysis/docs/botge-analysis-book.tex)
- **Analysis Book Two (Modern Hodge–Dirac & de Rham)**:
  [Dark PDF](/Botge/papers/botge-analysis2.pdf) ·
  [Light PDF](/Botge/papers/botge-analysis2-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/analysis2/docs/botge-analysis2.tex)
- **Analysis Book Two (Explanatory Companion Monograph)**:
  [Dark PDF](/Botge/papers/botge-analysis2-book.pdf) ·
  [Light PDF](/Botge/papers/botge-analysis2-book-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/analysis2/docs/botge-analysis2-book.tex)
- **Analysis Book Three (Harmonic Analysis & Paradifferential Calculus)**:
  [Dark PDF](/Botge/papers/botge-analysis3.pdf) ·
  [Light PDF](/Botge/papers/botge-analysis3-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/analysis3/docs/botge-analysis3.tex)
- **Analysis Book Three (Explanatory Companion Monograph)**:
  [Dark PDF](/Botge/papers/botge-analysis3-book.pdf) ·
  [Light PDF](/Botge/papers/botge-analysis3-book-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/analysis3/docs/botge-analysis3-book.tex)
- **The Botge Theorem (Multi-Scale Compositing on the n-Torus)**:
  [Dark PDF](/Botge/papers/botge-theorem.pdf) · [Light PDF](/Botge/papers/botge-theorem-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/theorem/docs/botge-theorem.tex)
- **Robotics Compose Arm**: [Dark PDF](/Botge/papers/botge-robotics.pdf) ·
  [Light PDF](/Botge/papers/botge-robotics-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/robotics/docs/botge-robotics.tex)
- **Orbital Three-Body Dynamics**: [Dark PDF](/Botge/papers/botge-orbital.pdf) ·
  [Light PDF](/Botge/papers/botge-orbital-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/orbital/docs/botge-orbital.tex)
- **Post-Quantum Control-Plane Cryptography**: [Dark PDF](/Botge/papers/botge-pqc.pdf) ·
  [Light PDF](/Botge/papers/botge-pqc-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/pqc/docs/botge-pqc.tex)

### Offline bundle (GitHub Packages)

Every release PR that updates LaTeX specifications, styles, or proof `spec.json` files publishes an
attested offline bundle containing all 36 PDFs (dark, light, and Christmas variants), all 9 proof
`spec.json` files, `botge-papers-SHA256SUMS`, and `botge-papers.intoto.jsonl` to
`ghcr.io/mrewyorg/botge-papers` (tagged `sha-<12>`, `X.Y.Z`, and `latest`):

```sh
oras pull ghcr.io/mrewyorg/botge-papers:latest
sha256sum -c botge-papers-SHA256SUMS
gh attestation verify botge-quantum.pdf --repo MrewyOrg/Botge
```

The 18-lecture _Analysis Book Three_ dark `.pptx` deck series (with editable speaker notes,
`botge-lectures-SHA256SUMS`, and `botge-lectures.intoto.jsonl`) is published separately to
`ghcr.io/mrewyorg/botge-lectures` (tagged `sha-<12>`, `X.Y.Z`, and `latest`):

```sh
oras pull ghcr.io/mrewyorg/botge-lectures:latest
sha256sum -c botge-lectures-SHA256SUMS
gh attestation verify analysis3-lecture-01-leaving-l2.pptx --repo MrewyOrg/Botge
```
