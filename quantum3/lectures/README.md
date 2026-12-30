# Quantum Book Three — Graduate Lecture Series

A planned **14-lecture Master's/PhD mathematics course** turning `quantum3/` (`BotgeQuantum3Lean`)
into **Botge Prism Beamer decks** packaged as **16:9 `.pptx` decks with native editable speaker
notes** (dark `.pptx` beside each `.tex`; optional `light` and `christmas` variants supported).

- **Shared theme:** [docs/latex/botge-slides.sty](../../docs/latex/botge-slides.sty)
- **Active in Milestones 1–3 (Parts I–III):** Lectures 1–9 (`lecture-01` through `lecture-09`)
  covering all 12 registered Parts I–III `quantum3/proofs/spec.json` labels.
- **Planned (Milestones 4–5):** Lectures 10–14 covering Part IV and Lookout.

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

### Part II — Many-Body Quantum Mechanics & Stability of Matter (Active)

- **Lecture 4 —
  [Fermionic Fock Space, CAR Algebra & Kinetic Lieb–Thirring](lecture-04-fermionic-fock-kinetic-lieb-thirring.tex)**
  — `thm:q3-fermionic-fock-lt`
- **Lecture 5 —
  [IMS Localization, HVZ Thresholds & Thomas–Fermi Theory](lecture-05-ims-hvz-thomas-fermi.tex)** —
  `thm:q3-ims-hvz`, `thm:q3-thomas-fermi`
- **Lecture 6 —
  [Onsager Splitting, Teller No-Binding & Stability of Matter](lecture-06-teller-no-binding-stability-of-matter.tex)**
  — `thm:q3-stability-of-matter`

### Part III — Magnetic Schrödinger Operators & Semiclassical Measures (Active)

- **Lecture 7 —
  [Magnetic Laplacians, Aharonov–Bohm Flux & Diamagnetism](lecture-07-magnetic-laplacian-diamagnetic.tex)**
  — `thm:q3-magnetic-diamagnetic`
- **Lecture 8 —
  [Landau Levels, LLL Degeneracy & Magnetic Translations](lecture-08-landau-levels-magnetic-translations.tex)**
  — `thm:q3-landau-magnetic-translations`
- **Lecture 9 —
  [Semiclassical Defect Measures & Flow Invariance](lecture-09-semiclassical-defect-measures-invariance.tex)**
  — `thm:q3-semiclassical-measures`, `thm:q3-defect-measure-invariance`

### Part IV — Nonlinear Schrödinger, Hartree Mean-Field & Quantum Ergodicity (Planned)

- **Lectures 10–13:** NLS Well-Posedness, Conservation/Glassey Blow-Up, Hartree Limit & Quantum
  Ergodicity

### Lookout (Planned)

- **Lecture 14:** Lookout: The Quantum Trilogy, Constructive Horizons & Mechanized Physics
