# Botge analysis sidecar

CPU-only harmonic Euclidean path integral engine (`measure.py`, `operators.py`, `path_integral.py`,
`depict.py`), exact 2D $\mathrm{SU}(3)$ plaquette sampler (`gauge.py`), FastAPI sidecar
(`server.py`, executing Part I and the Part II mosaic), and formal proofs (`proofs/`) covering Part
I (1D harmonic path integral with OS reflection positivity and Hermite spectrum), Part II (2D
$\mathrm{SU}(3)$ Wilson lattice gauge theory; sampled by `/gauge-emote mosaic`), Part III
($D$-dimensional $\mathrm{SU}(3)$ strong-coupling area law, correlator clustering, and weak-coupling
bridges, formalizing classical Osterwalder–Seiler lattice results; drawn from its certificates by
`/gauge-emote confine`), and Part IV (2D continuum $\mathrm{SU}(3)$ Yang–Mills integral geometry,
heat kernel, Witten moduli volumes, Weingarten and Makeenko–Migdal loop equations, algebraic HCIZ,
$A_2$ Poisson instanton duality, and nine signed $2^{-80}$ certificates; formal specification only)
on shared `Embedding.lean`, `TransferOperator.lean`, and `FixedInterval.lean` foundations.

## Quick commands

From the repository root:

```sh
uv sync --locked --group dev --group proofs --extra analysis
(cd analysis/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs analysis
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs analysis --paranoid
```

## Documentation

- [Science Emotes User Guide](https://mrewyorg.github.io/Botge/user-guide/science-emotes/)
- [Analysis Science & Proofs](https://mrewyorg.github.io/Botge/science/analysis/)
- [Formal Specification (LaTeX)](docs/botge-analysis.tex) · [Compiled PDF](docs/botge-analysis.pdf)
- [Explanatory Companion Monograph (LaTeX)](docs/botge-analysis-book.tex) ·
  [Compiled PDF](docs/botge-analysis-book.pdf) ·
  [Christmas Edition PDF](docs/botge-analysis-book-christmas.pdf)
