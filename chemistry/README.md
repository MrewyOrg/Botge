# Botge organic chemistry sidecar

CPU-only RDKit bimolecular reaction engine, FastAPI sidecar, and formal proofs (`proofs/`).

## Quick commands

From the repository root:

```sh
uv sync --locked --group dev --group proofs --extra chemistry
(cd chemistry/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs chemistry
```

## Documentation

- [Science Emotes User Guide](https://mrewyorg.github.io/Botge/user-guide/science-emotes/)
- [Organic Chemistry Science & Proofs](https://mrewyorg.github.io/Botge/science/chemistry/)
- [Formal Specification (LaTeX)](docs/botge-chemistry.tex)
