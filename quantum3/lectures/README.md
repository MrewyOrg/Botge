# Quantum Book Three — Graduate Lecture Series

A planned **14-lecture Master's/PhD mathematics course** turning `quantum3/` (`BotgeQuantum3Lean`)
into **Botge Prism Beamer decks** packaged as **16:9 `.pptx` decks with native editable speaker
notes** (dark `.pptx` beside each `.tex`; optional `light` and `christmas` variants supported).

- **Shared theme:** [docs/latex/botge-slides.sty](../../docs/latex/botge-slides.sty)
- **Active in Milestones 1–4 (Parts I–IV):** Lectures 1–13 (`lecture-01` through `lecture-13`)
  covering all 16 registered Parts I–IV `quantum3/proofs/spec.json` labels.
- **Planned (Milestone 5):** Lecture 14 Lookout.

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

### Part IV — Nonlinear Schrödinger, Hartree Mean-Field & Quantum Ergodicity (Active)

- **Lecture 10 —
  [NLS Well-Posedness & Strichartz Admissibility](lecture-10-nls-strichartz-well-posedness.tex)** —
  `thm:q3-nls-wellposedness`
- **Lecture 11 —
  [NLS Conservation Laws, Glassey Virial Blow-Up & Solitons](lecture-11-nls-conservation-virial-blowup.tex)**
  — `thm:q3-nls-conservation-virial`
- **Lecture 12 —
  [BBGKY Hierarchy, Pickl's Method & Hartree Mean-Field Limit](lecture-12-bbgky-hartree-mean-field-limit.tex)**
  — `thm:q3-hartree-mean-field`
- **Lecture 13 —
  [Classical Ergodicity, Shnirelman's Theorem & QUE](lecture-13-classical-quantum-ergodicity-shnirelman.tex)**
  — `thm:q3-quantum-ergodicity`

### Lookout (Planned)

- **Lecture 14:** Lookout: The Quantum Trilogy, Constructive Horizons & Mechanized Physics
