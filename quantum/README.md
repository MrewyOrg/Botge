# Botge quantum sidecar

CPU-only Q# spectral Bell circuit (`src/`), FastAPI sidecar (`server.py`), and formal proofs
(`proofs/`, exporting `proofs/spec.json` with precomputed enclosures in `BotgeLean/CertData.lean`).

## Quick commands

From the repository root:

```sh
uv sync --locked --group dev --group proofs --extra quantum
(cd quantum/proofs/lean && lake exe cache get)
.venv/bin/botge-dev quantum qsharp
.venv/bin/botge-dev proofs quantum
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs quantum --paranoid
```

## Documentation

- [Science Emotes User Guide](https://mrewyorg.github.io/Botge/user-guide/science-emotes/)
- [Quantum Science & Proofs](https://mrewyorg.github.io/Botge/science/quantum/)
- [Formal Specification (LaTeX)](docs/botge-quantum.tex)
