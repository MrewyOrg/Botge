# BotgeLang (Phase 1)

Formally verified per-emote algebraic composition language and CompCert-style native Lean 4 compiler
binary (`botge_lang`), wrapped in Rust (`crates/botge-lang`).

## Quick commands

From the repository root:

```sh
.venv/bin/botge-dev proofs lang
```

Or run the Lean project directly:

```sh
(cd lang/proofs/lean && lake build && lake exe audit_axioms && lake exe botge_lang --self-test)
```

## Documentation

- [Formal Specification (LaTeX)](docs/botge-lang.tex)
- [Architecture & Guidance](AGENTS.md)
