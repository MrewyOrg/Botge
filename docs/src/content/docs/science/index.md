---
title: Science
description: Formally verified Quantum, Organic Chemistry, and Analysis sidecars for Botge.
sidebar:
  order: 1
---

Botge includes three optional, CPU-only scientific sidecars backed by formal Lean 4, SymPy/Z3, and
interval/exhaustive certificate proofs:

- **[Quantum Emotes](/Botge/science/quantum/)**: Samples a spectral Bell Q# circuit
  (`EntangleStack`, 16-qubit ceiling) to draw correlated `(base, overlay)` pairs for
  `/quantum-emote`.
- **[Organic Chemistry Emotes](/Botge/science/chemistry/)**: Evaluates eight heavy-atom-balanced
  SMARTS reaction templates across a 32-substrate organic atlas in RDKit for `/react-emote`.
- **[Analysis & Path Integrals](/Botge/science/analysis/)**: Samples an exact Cholesky Gaussian
  bridge over a 1D Euclidean harmonic lattice with Mehler continuum convergence metrics for
  `/path-emote`.

All three sidecars enforce a **zero-classical-fallback** contract: if a sidecar is offline, rejects
an input, or exhausts its budget, Botge reports the failure ephemerally instead of faking an
outcome.

## Formal LaTeX specifications

- [botge-quantum.tex](https://github.com/MrewyOrg/Botge/blob/main/quantum/docs/botge-quantum.tex)
- [botge-chemistry.tex](https://github.com/MrewyOrg/Botge/blob/main/chemistry/docs/botge-chemistry.tex)
- [botge-analysis.tex](https://github.com/MrewyOrg/Botge/blob/main/analysis/docs/botge-analysis.tex)
