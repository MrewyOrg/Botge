# Botge analysis sidecar

CPU-only harmonic Euclidean path integral engine (`measure.py`, `operators.py`, `path_integral.py`,
`depict.py`), FastAPI sidecar (`server.py`), and formal proofs (`proofs/`) covering Part I (1D
harmonic path integral) and Part II (2D $\mathrm{SU}(3)$ Wilson lattice gauge theory).

## Quick commands

From the repository root:

```sh
uv sync --locked --extra analysis
(cd analysis/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs analysis
```

## Documentation

- [Science Emotes User Guide](https://mrewyorg.github.io/Botge/user-guide/science-emotes/)
- [Analysis Science & Proofs](https://mrewyorg.github.io/Botge/science/analysis/)
- [Formal Specification (LaTeX)](docs/botge-analysis.tex)
