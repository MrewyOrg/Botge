# Botge analysis sidecar

CPU-only harmonic Euclidean path integral engine (`measure.py`, `operators.py`, `path_integral.py`,
`depict.py`), FastAPI sidecar (`server.py`), and formal proofs (`proofs/`).

## Quick commands

From the repository root:

```sh
uv sync --locked --extra analysis
(cd analysis/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs analysis
```

## Documentation

- [Quantum, Chemistry & Analysis Emotes User Guide](https://mrewyorg.github.io/Botge/user-guide/quantum-and-chemistry/)
- [Analysis Science & Proofs](https://mrewyorg.github.io/Botge/science/analysis/)
- [Formal Specification (LaTeX)](docs/botge-analysis.tex)
