# Analysis Book Three — Graduate Lecture Series

A **18-lecture Master's/PhD mathematics course** (230 slides, 18 dark `.pptx` decks by default;
optional `light` and `christmas` variants supported) turning `analysis3/` (`BotgeAnalysis3Lean`) and
its `theorem/` capstone into **Botge Prism Beamer decks** packaged as **16:9 `.pptx` decks with
native editable speaker notes**.

- **Audience & approach:** A graduate mathematics course (open to mathematically prepared CS
  students). **Lean 4** is integrated naturally throughout as standard mathematical software that
  every working mathematician should be comfortable reading and using.
- **Style:** Unhurried lecture prose explaining motivation, geometry, proof strategy, and
  formalization choices — rather than bare formula dumps.
- **Shared theme:** [docs/latex/botge-slides.sty](../../docs/latex/botge-slides.sty) (pure-TikZ
  Botge Prism & Christmas motifs, zero `geometry`/`fancyhdr`/`darkmode` conflicts).
- **Why this lives outside `analysis3/docs/`:** `scripts/botge_dev/quality/latex.py` enforces an
  exact filename allowlist inside `analysis3/docs/`.

## Layout

Compiled dark `.pptx` decks sit directly beside their `.tex` sources (matching `<vertical>/docs/`
PDFs). Incremental build caches (`.build-cache/`), optional non-default variants (`*-light.pptx`,
`*-christmas.pptx`), intermediate PDFs (`*.pdf`), and PowerPoint lock files (`~$*.pptx`) are
gitignored at the repository root via `*/lectures/` patterns.

- `lecture-01-*.tex` / `lecture-01-*.pptx` through `lecture-18-*.tex` / `lecture-18-*.pptx`: All 18
  lecture Beamer sources and dark decks covering all 26 registered `analysis3/proofs/spec.json`
  labels (Parts 0–V) plus the Lecture 18 Lookout (`theorem/` and research frontiers).
- Builder & packager (modular across verticals via `botge-dev`):
  - `scripts/botge_dev/quality/pptx_ooxml.py`: Deterministic ECMA-376 OOXML packager
    (`package_pptx`, distinct `theme1.xml` / `theme2.xml`, populated `txStyles` and `notesMaster`)
    and strict structural auditor (`audit_pptx`).
  - `scripts/botge_dev/quality/lectures.py`: Multi-vertical, parallel, SHA-256-cached builder
    discovering `<vertical>/lectures/lecture-*.tex` across known verticals (`analysis2`,
    `analysis3`, `quantum`, etc.) and emitting `.pptx` beside each `.tex` (or into `--out-dir`).
  - `scripts/botge_dev/ci/stage_lectures.py`: Deterministic USTAR release packager
    (`botge-lectures.tar` with flat `<vertical>-<stem>.pptx` entries + `botge-lectures-SHA256SUMS`)
    backing `ghcr.io/mrewyorg/botge-lectures`.
  - `tests/python/test_lectures.py` & `tests/python/test_stage_lectures.py`: Offline unit tests
    enforced under the 90% per-file line and branch coverage gate.

## Building & Auditing

```sh
# All active lecture verticals, dark variant (default; writes beside each .tex):
.venv/bin/botge-dev quality lectures

# Target a single vertical (ready for analysis2, quantum, etc. as decks are added):
.venv/bin/botge-dev quality lectures --only analysis3

# Fast single lecture + optional variant (dark, light, christmas, or all):
.venv/bin/botge-dev quality lectures --only analysis3 --lecture 1 --variant dark
.venv/bin/botge-dev quality lectures --lecture analysis3/18 --variant christmas

# Force rebuild ignoring cache, and optionally keep PDFs:
.venv/bin/botge-dev quality lectures --only analysis3 -l 1 --force --keep-pdf

# Run the strict ECMA-376 OOXML audit on existing .pptx files:
.venv/bin/botge-dev quality lectures --only analysis3 --audit

# Stage the verified release tar archive locally:
.venv/bin/botge-dev ci stage-lectures --output /tmp/botge-lectures.tar

# Run Python lint, type, test, and coverage checks:
.venv/bin/botge-dev quality python --only tooling
```

## Prebuilt Bundle (GitHub Packages)

Every release PR that touches `*/lectures/**`, `docs/latex/botge-slides.sty`, or the lecture builder
publishes an attested OCI bundle containing all dark `.pptx` decks (named `<vertical>-<stem>.pptx`),
`botge-lectures-SHA256SUMS`, and `botge-lectures.intoto.jsonl` to `ghcr.io/mrewyorg/botge-lectures`
(tagged `sha-<12>`, `X.Y.Z`, and `latest`):

```sh
oras pull ghcr.io/mrewyorg/botge-lectures:latest
sha256sum -c botge-lectures-SHA256SUMS
gh attestation verify analysis3-lecture-01-leaving-l2.pptx --repo MrewyOrg/Botge
```

## Full 18-Lecture Syllabus

1. **[Leaving $L^2$: Layer Cake, Marcinkiewicz & Khintchine](lecture-01-leaving-l2.tex)** (15
   slides) — `thm:book-marcinkiewicz`, `thm:book-young-minkowski-khintchine`
2. **[Geometry of $\mathbb{T}^n$, Vitali & Maximal Functions](lecture-02-hardy-littlewood.tex)** (14
   slides) — `thm:book-hardy-littlewood`
3. **[Calderón–Zygmund & Hilbert-Valued Singular Integrals](lecture-03-calderon-zygmund.tex)** (14
   slides) — `thm:book-calderon-zygmund`
4. **[Calderón–Mellin Unitary Flows & Ergodic Pinching](lecture-04-calderon-mellin.tex)** (14
   slides) — `thm:book-calderon-mellin`
5. **[Distributions, Poisson Summation & Dyadic Shells](lecture-05-distributions-bernstein.tex)**
   (14 slides) — `thm:book-distributions-poisson`, `thm:book-dyadic-bernstein`
6. **[Sharp Mihlin–Hörmander Multipliers & Square Functions](lecture-06-mihlin-hormander.tex)** (13
   slides) — `thm:book-mihlin-hormander`, `cor:riesz-transforms`, `thm:book-square-function`
7. **[Periodic Besov Spaces $B^s\_{p,q}$: Lifting & Embeddings](lecture-07-besov-spaces.tex)** (14
   slides) — `thm:book-besov-core`, `thm:book-besov-embeddings`
8. **[Hölder–Zygmund $C\_*^s$ & Besov Duality](lecture-08-holder-zygmund-duality.tex)** (13 slides)
   — `thm:book-holder-zygmund`, `thm:book-besov-duality`
9. **[Fefferman–Stein Vector Maximal & Peetre](lecture-09-fefferman-stein-peetre.tex)** (12 slides)
   — `thm:book-fefferman-stein`
10. **[Triebel–Lizorkin $F^s\_{p,q}$ & Identifications](lecture-10-triebel-lizorkin.tex)** (13
    slides) — `thm:book-triebel-lizorkin-core`, `thm:book-scale-identifications`
11. **[Bony's Paraproduct & Paralinearization](lecture-11-bony-paraproduct.tex)** (14 slides) —
    `thm:book-bony-paraproduct`, `thm:book-paralinearization`
12. **[Symbols $\Gamma^m_r(\mathbb{T}^n)$ & Calculus](lecture-12-paradifferential-symbols.tex)** (11
    slides) — `thm:book-paradifferential-calculus`
13. **[Elliptic Parametrices, Nonlinear Regularity & $F^s\_{p,q}$ Calculus](lecture-13-elliptic-regularity.tex)**
    (13 slides) — `thm:book-elliptic-regularity`, `thm:book-tl-paradifferential`
14. **[Matrix-Valued Paradifferential Calculus & Elliptic Systems](lecture-14-matrix-systems.tex)**
    (11 slides) — `thm:book-matrix-systems`
15. **[Sharp Gårding Inequality, Skew-Hermitian Energy & Coercivity](lecture-15-garding-coercivity.tex)**
    (11 slides) — `thm:book-garding-coercivity`
16. **[Paracontrolled Distributions & Rough Periodic Anderson Model](lecture-16-paracontrolled-anderson.tex)**
    (11 slides) — `thm:book-paracontrolled-anderson`
17. **[Heat Semigroup, Semilinear Parabolic & Rough-Velocity Transport](lecture-17-parabolic-transport.tex)**
    (11 slides) — `thm:book-parabolic-transport`
18. **[Lookout: Botge Theorem, PDEs & Lean](lecture-18-lookout.tex)** (12 slides) — `theorem/` and
    frontiers
