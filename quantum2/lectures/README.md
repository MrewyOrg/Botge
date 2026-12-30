# Quantum Book Two — Graduate Lecture Series

A completed **14-lecture Master's/PhD mathematics course** turning `quantum2/` (`BotgeQuantum2Lean`)
into **Botge Prism Beamer decks** packaged as **16:9 `.pptx` decks with native editable speaker
notes** (dark `.pptx` beside each `.tex`; optional `light` and `christmas` variants supported).

- **Shared theme:** [docs/latex/botge-slides.sty](../../docs/latex/botge-slides.sty)
- **Active in Milestones 1–6 (Parts 0–IV & Lookout):** Lectures 1–14 (`lecture-01` through
  `lecture-14`) covering all 20 registered Part 0–IV `quantum2/proofs/spec.json` labels and the
  closing Lookout synthesis.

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

### Part I — Continuous Phase Space, Integral Transforms & Metaplectic Dynamics (Active)

- **Lecture 4:**
  **[Continuous Weyl–Heisenberg, CCR & Stone–von Neumann Uniqueness](lecture-04-weyl-stone-von-neumann.tex)**
  — `thm:q2-stone-von-neumann`
- **Lecture 5:**
  **[Wigner, Husimi & Bargmann–Fock Integral Transforms](lecture-05-wigner-husimi-bargmann.tex)** —
  `thm:q2-wigner-moyal`, `thm:q2-bargmann-husimi`
- **Lecture 6:**
  **[Continuous Metaplectic Group `Mpᶜ(2n)` & Quadratic Propagators](lecture-06-metaplectic-mehler.tex)**
  — `thm:q2-metaplectic-mehler`

### Part II — Free Schrödinger Dispersion, Hydrogen Stability & Heat Kernels (Active)

- **Lecture 7:**
  **[Free Schrödinger Propagator, Oscillatory Integrals & Strichartz](lecture-07-free-schrodinger-strichartz.tex)**
  — `thm:q2-free-schrodinger-strichartz`
- **Lecture 8:**
  **[Hardy's Inequality, Kato–Rellich & Stability of Hydrogen](lecture-08-hardy-kato-rellich-hydrogen.tex)**
  — `thm:q2-kato-rellich-hydrogen`
- **Lecture 9:**
  **[Trotter–Kato Product Formula, Heat Kernels & Golden–Thompson](lecture-09-trotter-heat-golden-thompson.tex)**
  — `thm:q2-trotter-heat-kernel`, `thm:q2-golden-thompson`

### Part III — Semiclassical Weyl–Moyal Calculus & Sharp Gårding (Active)

- **Lecture 10:**
  **[Semiclassical Weyl Quantization & Calderón–Vaillancourt](lecture-10-weyl-quantization-calderon-vaillancourt.tex)**
  — `thm:q2-weyl-quantization`, `thm:q2-calderon-vaillancourt`
- **Lecture 11:**
  **[Stationary Phase, Moyal Star Product & Sharp Gårding Inequality](lecture-11-moyal-stationary-phase-sharp-garding.tex)**
  — `thm:q2-moyal-stationary-phase`, `thm:q2-sharp-garding`

### Part IV — Trace-Class Integral Operators & Spectral Asymptotics (Active)

- **Lecture 12:**
  **[Trace-Class Integral Operators, Birman–Schwinger & Lieb–Thirring](lecture-12-trace-ideals-birman-schwinger-lieb-thirring.tex)**
  — `thm:q2-schatten-integral`, `thm:q2-birman-schwinger-lieb-thirring`
- **Lecture 13:**
  **[Egorov's Theorem & Semiclassical Weyl's Law](lecture-13-egorov-semiclassical-weyl-law.tex)** —
  `thm:q2-egorov-theorem`, `thm:q2-semiclassical-weyl-law`

### Lookout (Active)

- **Lecture 14:**
  **[Lookout: From `ℤ/Nℤ` to `ℝⁿ`, Scattering & Mathematical Physics in Lean 4](lecture-14-lookout.tex)**
  — Capstone synthesis across Parts 0–IV, research horizons, and Lean 4 lessons
