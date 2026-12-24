# Botge quantum sidecar

CPU-only Q# spectral Bell, discrete 2D Talbot, 4-party Spectral GHZ, depth-1 GM-QAOA-1, 5-qubit
Grover compatibility-mask, and 4-site Trotterized Hückel circuits (`src/`), isolated Pillow/NumPy
renderer (`depict.py`), pure-Python FastAPI sidecar (`server.py`), and formal proofs (`proofs/`,
exporting `proofs/spec.json` with precomputed enclosures in `BotgeLean/CertData.lean` and
`BotgeLean/CertTalbot.lean`).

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
