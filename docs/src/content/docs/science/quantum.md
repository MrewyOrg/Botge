---
title: Quantum Emotes
description: Spectral Bell Q# circuit, register budget, rejection sampling, and formal proofs.
sidebar:
  order: 2
---

The quantum sidecar (`quantum/`, `compose.quantum.yaml`) powers `/quantum-emote` with a pure Q#
spectral Bell circuit under `TargetProfile.Base` and a 16-qubit ceiling, with no classical
randomness or mid-circuit branching.

## Mathematical specification

For $L \in \{1, \dots, 6\}$, `PrepareSpectralBell` prepares the fractional translation $U_{s_L} =
Q^\dagger D_{s_L} Q$ of a Bell state on the high part of the wider register and the narrower
register. The schedule and the library Fourier transform (no closing SWAPs) are

$$
s_L = \frac{L + 9}{40}, \qquad Q = BF
$$

where $B$ reverses output wires and $F$ is the discrete Fourier transform. `EntangleStack` measures
`(Result[], Result[])` in little-endian order. The logical gate count is at most 79 and the logical
depth is $4n_{\min}+1 \le 29$. Rejection to the retained rectangle stays in `server.py`.

### Register budget (Proposition 4.1)

`crates/botge-quantum` deduplicates the guild catalog and orders each pool by a 64-bit hash of its
identifiers ($M_b \in [2, 1024]$, $M_o = \min(C_o, 2^{\min(7, 16 - n_b)}) \in [2, 128]$) and
enforces:

$$
n_b = \lceil \log_2 M_b \rceil \le 10, \quad
n_o = \lceil \log_2 M_o \rceil \le \min\bigl(7, 16 - n_b\bigr)
$$

so $n_b + n_o \le 16$ across all 414 admissible configurations.

### Rejection sampling (Theorem 4.2)

`EntangleStack` runs single shots (`BATCH_SHOTS = 1`) until the measured
`(base_index, overlay_index)` lands inside $(0 \dots M_b - 1) \times (0 \dots M_o - 1)$.
Power-of-two pools accept on the first shot. For every admissible triple,

$$
p_A > \tfrac12 \operatorname{sinc}^2(3\pi/8) > 0.307495.
$$

The minimum acceptance on the domain is about $0.469031$ at $(n_b, n_o, L) = (10, 2, 6)$. After 256
rejected shots the sidecar returns HTTP `503`. Pools are ordered by a fixed 64-bit hash of
identifiers before that truncation.

## HTTP contract & bot integration

- `GET /healthz`: unauthenticated `{"status": "ok", "backend": "cpu"}`.
- Every other route requires a constant-time `Authorization: Bearer <BOTGE_QUANTUM_SECRET>`, checked
  before the body is read, and the sidecar refuses to start without the secret.
  `BOTGE_SIDECAR_DOCS=1` (or `true`/`yes`) serves `/docs`, `/docs/oauth2-redirect`, and
  `/openapi.json` unauthenticated; they are off by default.
- `POST /v1/entangle`: accepts `base_pool_size`, `overlay_pool_size`, and `steps`. Pools exceeding
  16 qubits return HTTP `422`.
- A request waits at most 10 s for the sampling lock, then gets HTTP `503` (`sidecar busy`) without
  sampling; sampling itself stops after 15 s.
- `crates/botge-quantum` enforces a 30-second deadline, which covers that wait and the sampling, and
  at most 4 in-flight requests, with no retries and no classical fallback.

## Formal proofs & checks

- **Lean 4 + Mathlib (`quantum/proofs/lean/`)**: zero-backdoor proofs of all 11 specification labels
  exported in `BotgeLean.Paper`, native `2⁻⁸⁰` fixed-point reflection certificates across all 42
  kernels, all 414 triples, and every `tab:evaluated` row (`Cert*`), rechecked per module by
  `leanchecker` and audited by `audit_axioms` (`[propext, Classical.choice, Quot.sound]`), with
  constants exported to `quantum/proofs/spec.json`.
- **SymPy & Z3 (`quantum/proofs/symbolic/`)**: section-by-section symbolic checks and counterexample
  tests.
- **Full spec**:
  [botge-quantum.tex](https://github.com/MrewyOrg/Botge/blob/main/quantum/docs/botge-quantum.tex).

```sh
uv sync --locked --group dev --group proofs --extra quantum
.venv/bin/botge-dev quantum qsharp
(cd quantum/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs quantum
```
