# Quantum Book Three — Graduate Lecture Series

A planned **14-lecture Master's/PhD mathematics course** turning `quantum3/` (`BotgeQuantum3Lean`)
into **Botge Prism Beamer decks** packaged as **16:9 `.pptx` decks with native editable speaker
notes** (dark `.pptx` beside each `.tex`; optional `light` and `christmas` variants supported).

- **Shared theme:** [docs/latex/botge-slides.sty](../../docs/latex/botge-slides.sty)
- **Active in Milestone 1 (Part I):** Lectures 1–3 (`lecture-01` through `lecture-03`) covering all
  4 registered Part I `quantum3/proofs/spec.json` labels.
- **Planned (Milestones 2–5):** Lectures 4–14 covering Parts II–IV and Lookout.

## Building & Auditing

```sh
# Build and ECMA-376 audit all Quantum Book Three dark decks:
.venv/bin/botge-dev quality lectures --only quantum3 --audit

# Fast single lecture + optional variant (dark, light, christmas, or all):
.venv/bin/botge-dev quality lectures --only quantum3 --lecture 1 --variant dark

# Stage the verified release tar archive locally:
.venv/bin/botge-dev ci stage-lectures --only quantum3 --output /tmp/quantum3-lectures.tar
```

## Syllabus Status

### Part I — Quantum Scattering Theory, Wave Operators & Mourre Theory (Active)

1. **[Møller Wave Operators, Intertwining & Cook's Method](lecture-01-wave-operators-cook-method.tex)**
   — `thm:q3-wave-operators-cook`
2. **[Kato Smoothness, Trace-Class Scattering & Unitarity](lecture-02-kato-smoothness-trace-class-scattering.tex)**
   — `thm:q3-kato-rosenblum-pearson`
3. **[Virial Theorem, Mourre Estimates, LAP & Enss Completeness](lecture-03-virial-mourre-enss-completeness.tex)**
   — `thm:q3-mourre-virial-lap`, `thm:q3-enss-phase-space`

### Part II — Many-Body Quantum Mechanics & Stability of Matter (Planned)

- **Lectures 4–6:** Fermionic Fock Space, Kinetic Lieb–Thirring, Thomas–Fermi & Stability of Matter

### Part III — Magnetic Schrödinger Operators & Semiclassical Measures (Planned)

- **Lectures 7–9:** Magnetic Laplacians, Diamagnetism, Landau Levels & Defect Measures

### Part IV — Nonlinear Schrödinger, Hartree Mean-Field & Quantum Ergodicity (Planned)

- **Lectures 10–13:** NLS Well-Posedness, Conservation/Glassey Blow-Up, Hartree Limit & Quantum
  Ergodicity

### Lookout (Planned)

- **Lecture 14:** Lookout: The Quantum Trilogy, Constructive Horizons & Mechanized Physics
