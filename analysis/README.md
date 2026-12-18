# Botge analysis sidecar

CPU-only harmonic Euclidean path integral engine (`measure.py`, `operators.py`, `path_integral.py`,
`depict.py`), exact 2D $\mathrm{SU}(3)$ plaquette sampler (`gauge.py`), FastAPI sidecar
(`server.py`, executing Part I and the Part II mosaic), and formal proofs (`proofs/`) covering Part
I (1D harmonic path integral with OS reflection positivity and Hermite spectrum), Part II (2D
$\mathrm{SU}(3)$ Wilson lattice gauge theory; sampled by `/gauge-emote mosaic`), and Part III
($D$-dimensional $\mathrm{SU}(3)$ strong-coupling area law, correlator clustering, and weak-coupling
bridges, formalizing classical Osterwalder–Seiler lattice results; drawn from its certificates by
`/gauge-emote confine`) on shared `Embedding.lean`, `TransferOperator.lean`, and
`FixedInterval.lean` foundations.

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
- [Formal Specification (LaTeX)](docs/botge-analysis.tex)
