# Botge organic chemistry sidecar

CPU-only RDKit bimolecular reaction engine over a 32-substrate organic atlas and eight
heavy-atom-balanced SMARTS templates, pure RDKit Cairo reaction + Hückel-4 π-density renderer
(`depict.py`), FastAPI sidecar (`server.py`), and formal proofs (`proofs/`, exporting
`proofs/spec.json` and checking all 5,120 triples plus 32-substrate Grover-5 coverage).

## Quick commands

From the repository root:

```sh
uv sync --locked --group dev --group proofs --extra chemistry
(cd chemistry/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs chemistry
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs chemistry --paranoid
```

## Documentation

- [Science Emotes User Guide](https://mrewyorg.github.io/Botge/user-guide/science-emotes/)
- [Organic Chemistry Science & Proofs](https://mrewyorg.github.io/Botge/science/chemistry/)
- [Formal Specification (LaTeX)](docs/botge-chemistry.tex)
