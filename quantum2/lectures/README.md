# Quantum Book Two — Graduate Lecture Series

A planned **14-lecture Master's/PhD mathematics course** turning `quantum2/` (`BotgeQuantum2Lean`)
into **Botge Prism Beamer decks** packaged as **16:9 `.pptx` decks with native editable speaker
notes** (dark `.pptx` beside each `.tex`; optional `light` and `christmas` variants supported).

- **Shared theme:** [docs/latex/botge-slides.sty](../../docs/latex/botge-slides.sty)
- **Active in Milestone 1 (Part 0):** Lectures 1–3 (`lecture-01` through `lecture-03`) covering all
  4 registered Part 0 `quantum2/proofs/spec.json` labels.
- **Planned (Milestones 2–6):** Lectures 4–14 covering continuous phase space, Schrödinger
  dispersion and Coulomb stability, Weyl–Moyal semiclassical calculus, spectral asymptotics, and the
  Lookout synthesis.

## Building & Auditing

```sh
# Build and ECMA-376 audit all Quantum Book Two dark decks:
.venv/bin/botge-dev quality lectures --only quantum2 --audit

# Fast single lecture + optional variant (dark, light, christmas, or all):
.venv/bin/botge-dev quality lectures --only quantum2 --lecture 1 --variant dark

# Stage the verified release tar archive locally:
.venv/bin/botge-dev ci stage-lectures --only quantum2 --output /tmp/quantum2-lectures.tar
```

## Syllabus Status

### Part 0 — Unbounded Operators, Stone's Theorem & Spectral Integrals (Active)

1. **[Leaving Bounded Operators: Unbounded Self-Adjointness & Resolvents](lecture-01-unbounded-selfadjoint.tex)**
   — `thm:q2-selfadjoint-resolvent`
2. **[Quantum Time Evolution: Stone's Theorem & Laplace Integrals](lecture-02-stone-unitary-group.tex)**
   — `thm:q2-stone-unitary-group`
3. **[Spectral Integrals, Stone's Formula & the RAGE Theorem](lecture-03-spectral-stone-rage.tex)**
   — `thm:q2-spectral-stone-formula`, `thm:q2-rage-theorem`

### Parts I–IV & Lookout (Planned)

- **Lecture 4:** Continuous Weyl–Heisenberg, CCR & Stone–von Neumann Uniqueness
- **Lecture 5:** Wigner, Husimi & Bargmann–Fock Integral Transforms
- **Lecture 6:** Continuous Metaplectic Group `Mp(2n)` & Quadratic Propagators
- **Lecture 7:** Free Schrödinger Propagator, Oscillatory Integrals & Strichartz Estimates
- **Lecture 8:** Hardy's Inequality, Kato–Rellich & Stability of Hydrogen
- **Lecture 9:** Trotter–Kato Product Formula, Heat Kernels & Golden–Thompson
- **Lecture 10:** Semiclassical Weyl Quantization & Calderón–Vaillancourt
- **Lecture 11:** Stationary Phase, Moyal Star Product & Sharp Gårding Inequality
- **Lecture 12:** Trace-Class Integral Operators, Birman–Schwinger & Lieb–Thirring
- **Lecture 13:** Egorov's Theorem & Semiclassical Weyl's Law
- **Lecture 14:** Lookout: From `ℤ/Nℤ` to `ℝⁿ`, Scattering & Mathematical Physics in Lean 4
