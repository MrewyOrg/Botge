# Botge orbital sidecar

CPU-only chaotic planar three-body LogH sidecar (`scenarios.py`, `integrator.py`, `depict.py`,
`server.py`) and formal proofs (`proofs/`) for the `/orbit-emote` Discord slash command.

## Quick commands

From the repository root:

```sh
uv sync --locked --group dev --group proofs --extra orbital
(cd orbital/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs orbital
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs orbital --paranoid
```

## Documentation

- [Science Emotes User Guide](https://mrewyorg.github.io/Botge/user-guide/science-emotes/)
- [Orbital Science & Proofs](https://mrewyorg.github.io/Botge/science/orbital/)
- [Formal Specification (LaTeX)](docs/botge-orbital.tex)
