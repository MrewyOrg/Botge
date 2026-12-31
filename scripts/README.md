# Botge scripts

Repository tooling, CI gates, and developer checks live in `scripts/botge_dev/` (`botge-dev` CLI).

## Quick commands

From the repository root:

```sh
uv sync --locked --group dev --group proofs
.venv/bin/botge-dev doctor
.venv/bin/botge-dev client build-wasm
.venv/bin/botge-dev client build-uniffi --target host
.venv/bin/botge-dev client parity
.venv/bin/botge-dev quality python
```

## Documentation

- [Testing & Tooling Guide](https://mrewyorg.github.io/Botge/development/testing-and-tooling/)
