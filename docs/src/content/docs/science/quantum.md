---
title: Quantum Emotes
description: Ising-Rx Q# circuit, register budget, rejection sampling, and formal proofs.
sidebar:
  order: 2
---

The quantum sidecar (`quantum/`, `compose.quantum.yaml`) powers `/quantum-emote` with a pure Q#
Ising-$R_x$ circuit under `TargetProfile.Base` and a 16-qubit ceiling, with no classical randomness
or mid-circuit branching.

## Mathematical specification

For $L \in \{1, \dots, 6\}$ coupling steps, `ApplyIsingRxCircuit` prepares Hadamard superpositions
on a base register ($n_b$ qubits, $N_b = 2^{n_b}$) and an overlay register ($n_o$ qubits, $N_o =
2^{n_o}$), applies $n_b n_o$ commuting $R_{zz}(\theta_{j\ell})$ interactions with coupling strength

$$
u_L = \frac{(L + 3)\pi}{19}, \qquad \theta_{j\ell} = -\frac{u_L}{N_{\max}}\,2^{j+\ell}
$$

(where $N_{\max} = \max(N_b, N_o)$), and applies fixed $R_x(-\pi / 4)$ readout rotations before
measuring `(Result[], Result[])` in little-endian order (at most 95 gates).

### Register budget (Proposition 4.1)

`crates/botge-quantum` deduplicates and sorts the guild catalog into base and overlay pools ($M_b
\in [2, 1024]$, $M_o = \min(C_o, 2^{\min(7, 16 - n_b)}) \in [2, 128]$) and enforces:

$$
n_b = \lceil \log_2 M_b \rceil \le 10, \quad
n_o = \lceil \log_2 M_o \rceil \le \min\bigl(7, 16 - n_b\bigr)
$$

so $n_b + n_o \le 16$ across all 414 admissible configurations.

### Rejection sampling (Theorem 4.2)

`EntangleStack` runs single shots (`BATCH_SHOTS = 1`) until the measured
`(base_index, overlay_index)` lands inside $(0 \dots M_b - 1) \times (0 \dots M_o - 1)$.
Power-of-two pools accept on the first shot. For all valid pools, per-shot acceptance satisfies:

$$
p_{\text{acc}} \ge \frac{1}{4} + \frac{\sin^2(\pi / 19)}{u_L N_{\min}}
$$

where $N_{\min} = \min(N_b, N_o) = \min(2^{n_b}, 2^{n_o})$. After 256 rejected shots (failure
probability $< (3/4)^{256} \approx 1.037 \times 10^{-32}$), the sidecar returns HTTP `503`.

## HTTP contract & bot integration

- `GET /healthz`: unauthenticated `{"status": "ok", "backend": "cpu"}`.
- `POST /v1/entangle`: optional constant-time `Authorization: Bearer <BOTGE_QUANTUM_SECRET>`.
  Accepts `base_pool_size`, `overlay_pool_size`, and `steps`. Pools exceeding 16 qubits return HTTP
  `422`.
- `crates/botge-quantum` enforces a 3-second deadline and at most 4 in-flight requests, with no
  retries and no classical fallback.

## Formal proofs & checks

- **Lean 4 + Mathlib (`quantum/proofs/lean/`)**: `BotgeLean` theorems audited by `audit_axioms`
  (only `propext`, `Classical.choice`, `Quot.sound`).
- **SymPy & Z3 (`quantum/proofs/symbolic/`)**: section-by-section symbolic checks and counterexample
  tests.
- **Interval certificate (`botge-quantum-certificate`)**: outward-rounded interval arithmetic
  verifying all 414 admissible configurations against Table 1 and Proposition 4.3.
- **Full spec**:
  [botge-quantum.tex](https://github.com/MrewyOrg/Botge/blob/main/quantum/docs/botge-quantum.tex).

```sh
uv sync --locked --extra quantum
.venv/bin/botge-dev quantum qsharp
(cd quantum/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs quantum
```
