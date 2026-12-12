# Botge quantum sidecar

CPU-only Q# spectral Bell circuit (`src/`), FastAPI sidecar (`server.py`), and formal proofs
(`proofs/`).

## Quick commands

From the repository root:

```sh
uv sync --locked --extra quantum
.venv/bin/botge-dev quantum qsharp
.venv/bin/botge-dev proofs quantum
```

## Documentation

- [Quantum Emotes User Guide](https://mrewyorg.github.io/Botge/user-guide/quantum-and-chemistry/)
- [Quantum Science & Proofs](https://mrewyorg.github.io/Botge/science/quantum/)
- [Formal Specification (LaTeX)](docs/botge-quantum.tex)
