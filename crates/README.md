# Botge Rust workspace

Private Rust crates for the Botge bot (`botge`), adapters (`botge-discord`, `botge-commands`,
`botge-activity`, `botge-voice`), core logic (`botge-app`, `botge-domain`, `botge-storage`,
`botge-emotes`), science clients (`botge-quantum`, `botge-chemistry`, `botge-analysis`), and host
control plane (`botge-control`).

## Quick commands

From the repository root:

```sh
cargo check --workspace
.venv/bin/botge-dev rust static
.venv/bin/botge-dev rust coverage
```

## Documentation

- [Rust Workspace Guide](https://mrewyorg.github.io/Botge/development/rust-workspace/)
- [Rust API Reference](https://mrewyorg.github.io/Botge/api/rust/)
- [Testing & Tooling](https://mrewyorg.github.io/Botge/development/testing-and-tooling/)
