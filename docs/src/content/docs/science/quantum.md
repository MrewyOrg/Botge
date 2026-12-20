---
title: Quantum Emotes
description: Spectral Bell Q# circuit, Bell-CHSH witnesses, Fejér analysis, and formal proofs.
sidebar:
  order: 2
---

The quantum sidecar (`quantum/`, `compose.quantum.yaml`) powers `/quantum-emote` with a pure Q#
spectral Bell circuit under `TargetProfile.Base` and a 16-qubit ceiling, with no classical
randomness, no mid-circuit branching, and no changes to the `(base, overlay)` sampling contract.

## Mathematical specification

For $L \in \{1, \dots, 6\}$, `PrepareSpectralBell` prepares the fractional cyclic translation of a
Bell state on the high bits of the wider register and the narrower register ($N = 2^{n_{\min}}$,
$\Delta = n_{\max} - n_{\min}$):

$$
s_L = \frac{L + 9}{40}, \qquad
Q = BF, \qquad
U_s = Q^\dagger D_s Q, \qquad
\lvert\Psi_s\rangle = N^{-1/2} \sum_{k=0}^{N-1}
  \lvert+\rangle^{\otimes \Delta}\lvert k\rangle \otimes U_s\lvert k\rangle
$$

where $B$ reverses output wires and $F_{mx} = N^{-1/2}\omega_N^{mx}$ is the unitary DFT (no closing
SWAPs). `EntangleStack` measures `(Result[], Result[])` in little-endian order with at most 79
logical gates and exact depth $4n_{\min} + 1 \le 29$. Rejection to the retained rectangle stays in
`server.py`.

### Structural theorems (`thm:weyl-heisenberg`, `thm:bell-tsirelson`, `thm:fejer-analysis`)

- **Weyl–Heisenberg algebra & state fidelity:** Clock $Z = \operatorname{diag}(\omega_N^m)$ and
  shift $X = U_1$ satisfy $XZ = \omega_N^{-1}ZX$, $FXF^\dagger = Z$, and $FZF^\dagger = X^\dagger$.
  The operators $W_{a,b} = X^a Z^b$ generate an orthonormal generalized Bell basis
  $\{\lvert\Phi_{a,b}\rangle\}$. The shift group satisfies $U_{s+t} = U_s U_t$ and $\frac{d}{ds}U_s
  = i H_{\mathrm{shift}} U_s$, giving exact inter-level fidelity:

$$
\lvert\langle\Psi_s\vert\Psi_t\rangle\rvert^2 = \begin{cases}
  q_{t-s}(0) & t - s \notin \mathbb{Z}, \\
  \delta_{(t-s)\bmod N,\,0} & t - s \in \mathbb{Z},
\end{cases}
\qquad
D_{\mathrm{tr}}\bigl(\lvert\Psi_s\rangle, \lvert\Psi_t\rangle\bigr) =
  \sqrt{1 - \lvert\langle\Psi_s\vert\Psi_t\rangle\rvert^2}.
$$

- **Bell–CHSH nonlocality & Tsirelson bound:** Over finite-dimensional Hermitian involutions,
  classical LHV models obey $\lvert\langle\mathcal{B}\rangle\rvert \le 2$, while denominator-free
  2-term SOS and Landau identities prove Tsirelson's bound:

$$
8I \mp 2\sqrt{2}\,\mathcal{B} = (Q_0^\mp)^\dagger Q_0^\mp + (Q_1^\mp)^\dagger Q_1^\mp \succeq 0,
\qquad
\mathcal{B}^2 = 4I - [A_0, A_1][B_0, B_1].
$$

With explicit $U_s$-conjugated local observables,
$\langle\Psi_s\rvert\mathcal{B}(s)\lvert\Psi_s\rangle = 2\sqrt{2}$ with exact zero local marginals
(no-signaling), whereas the $Z$-dephased separable twin $\rho_{\mathrm{diag}}$ matching all
computational-basis counts obeys $\lvert\operatorname{Tr}(\rho_{\mathrm{diag}}\mathcal{B})\rvert \le
2$.

- **Fejér harmonic analysis & continuum limits:** The discrete characteristic function is the
  wrapped triangle $\widehat{q_s}(k) = \frac{N-k}{N}\omega_N^{sk} + \frac{k}{N}\omega_N^{s(k-N)}$
  with $\lvert\widehat{q_s}(k)\rvert^2 = 1 - \frac{4k(N-k)}{N^2}\sin^2(\pi s) < 1$ ($k > 0$), giving
  closed-form conditional Rényi-2 entropy and uniform $\mathcal{O}(N^{-2})$ convergence on $\lvert
  d - s\rvert \le N/2$:

$$
H_2(O \mid B) = (n_o - n_{\min}) -
  \log_2\!\left(1 - \frac{2(N_{\min}^2 - 1)}{3N_{\min}^2}\sin^2(\pi s)\right),
\qquad
0 < q_s^{(N)}(d) - \operatorname{sinc}^2\bigl(\pi(d-s)\bigr) \le
  \frac{\pi^2}{12}\frac{\sin^2(\pi s)}{N^2}.
$$

The narrow reduced state has complete Rényi-$\alpha$ spectrum $S_\alpha(\rho_{\mathrm{narrow}}) =
n_{\min}$ for all $\alpha \in [0, \infty]$, and $I(B;O) < n_{\min}$ for every $0 < s < 1$.

### Register budget (`prop:budget`) & rejection moments (`thm:rejection`, `thm:rejection-moments`)

`crates/botge-quantum` orders each pool by a 64-bit hash of its identifiers ($M_b \in [2, 1024]$,
$M_o = \min(C_o, 2^{\min(7, 16 - n_b)}) \in [2, 128]$) across all 414 admissible triples ($n_b \le
10$, $n_o \le 7$, $n_b + n_o \le 16$):

$$
p_A \ge P(Q) \ge \tfrac12 q_s(0) +
  \bigl(\tfrac12 - N^{-1}\bigr)\bigl(q_s(1) + q_s(-1)\bigr) > 0.374 \quad (N \ge 4),
\qquad
\operatorname{Var}(\tau) = \frac{1 - p_A}{p_A^2}.
$$

The universal closed-form floor remains $p_A > \tfrac12\operatorname{sinc}^2(3\pi/8) > 0.307495$
($\mathbb{E}[\tau] < 3.2521$), with minimum domain acceptance about $0.469031$ at $(n_b, n_o, L) =
(10, 2, 6)$ and exponential tail $(1 - p_A)^K \le e^{-p_A K}$. After 256 rejected shots the sidecar
returns HTTP `503`.

## Q# witness circuits & Base QIR validation

Alongside the unchanged production sampler (`EntangleStack`, `PrepareSpectralBell`,
`ApplyFractionalShift`), `quantum/src/BotgeQuantum.qs` provides `TargetProfile.Base` primitives and
witnesses: `ApplyClock`, `ApplyShift`, `PrepareGeneralizedBell`, `MeasureLevelOverlap` (Loschmidt
echo), and `SampleSpectralBellCHSH` (rotated local bases, zero post-selection).
`scripts/botge_dev/quantum/qsharp_runner.py` checks Base QIR gate tallies and
`quantum/tests/test_circuit.py` runs an independent pure-NumPy Base QIR unitary replay agreeing to
$10^{-12}$ with Lean's closed forms and the QDK simulator, plus finite-shot Hoeffding
$S_{\mathrm{LCL}} > 2$. `BotgeQuantum.qs` maintains 100% statement and branch coverage.

## Explicit non-claims

- **Finite-dimensional Tsirelson only:** Proved over `Matrix n n ℂ`, not infinite-dimensional
  $C^*$-algebras.
- **Mathematical state certification, not physical Bell experiments:** A local CPU simulation is not
  a loophole-free physical Bell test.
- **No formal Q# compiler/simulator soundness claim:** Compiled Base QIR gate tallies and
  independent QIR-to-NumPy replay provide empirical translation validation on our circuits.
- **Computational-basis `/quantum-emote` samples alone do not certify entanglement or nonlocality:**
  Standard $Z$-basis counts are indistinguishable from the separable twin $\rho_{\mathrm{diag}}$
  ($\lvert\operatorname{Tr}(\rho_{\mathrm{diag}}\mathcal{B})\rvert \le 2$); certifying $2\sqrt{2}$
  requires the rotated bases of `SampleSpectralBellCHSH`.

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

- **Lean 4 + Mathlib (`quantum/proofs/lean/`)**: zero-backdoor proofs of all 15 specification labels
  exported in `BotgeLean.Paper` (including `WeylHeisenberg.lean`, `BellTsirelson.lean`,
  `FejerAnalysis.lean`, and `RejectionMoments.lean`), plus $2^{-80}$ fixed-point witness enclosures
  in `CertData.lean` (`certIv`) certifying all 42 kernels, 414 triples, and 7 `tab:evaluated` rows.
- **Specification export (`quantum/proofs/spec.json`)**: generated by `BotgeLean/ExportSpec.lean`
  via `Lean.Data.Json`, embedded in `crates/botge-quantum` via `include_str!` for Miri parity, and
  cross-checked against LaTeX by `quantum_tex.py`.
- **Single-pass audit & 5-kernel `--paranoid` replay**: per-module `leanchecker`, single-pass
  `audit_axioms --write-owned` (`[propext, Classical.choice, Quot.sound]`), pure-Python completeness
  checks across `owned.txt` and `export.ndjson` for all 15 labels, and `--paranoid` replay across
  `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, and `nanoda_bin`.
- **SymPy, Z3 & 50-digit checks (`quantum/proofs/symbolic/`)**: covers Weyl–Heisenberg algebra and
  fidelity, non-commutative Tsirelson SOS/Landau/saturation, wrapped-triangle DFT/Parseval,
  $O(N^{-2})$ rates, and rejection moments/three-lobe floor.
- **Full spec**: [Dark PDF](/Botge/papers/botge-quantum.pdf) ·
  [Light PDF](/Botge/papers/botge-quantum-light.pdf) ·
  [botge-quantum.tex](https://github.com/MrewyOrg/Botge/blob/main/quantum/docs/botge-quantum.tex).

```sh
uv sync --locked --group dev --group proofs --extra quantum
.venv/bin/botge-dev quantum qsharp
(cd quantum/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs quantum
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs quantum --paranoid
```
