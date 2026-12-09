---
title: Science
description: Formally verified Quantum and Organic Chemistry sidecars for Botge.
sidebar:
  order: 1
---

Botge includes two optional, CPU-only scientific sidecars backed by formal Lean 4, SymPy/Z3, and
interval/exhaustive certificate proofs:

- **[Quantum Emotes](/Botge/science/quantum/)**: Samples a spectral Bell Q# circuit
  (`EntangleStack`, 16-qubit ceiling) to draw correlated `(base, overlay)` pairs for
  `/quantum-emote`.
- **[Organic Chemistry Emotes](/Botge/science/chemistry/)**: Evaluates eight heavy-atom-balanced
  SMARTS reaction templates across a 32-substrate organic atlas in RDKit for `/react-emote`.

Both sidecars enforce a **zero-classical-fallback** contract: if a sidecar is offline, rejects a
pair, or exhausts its sampling budget, Botge reports the failure ephemerally instead of faking an
outcome.

## Formal LaTeX specifications

- [botge-quantum.tex](https://github.com/MrewyOrg/Botge/blob/main/quantum/docs/botge-quantum.tex)
- [botge-chemistry.tex](https://github.com/MrewyOrg/Botge/blob/main/chemistry/docs/botge-chemistry.tex)
