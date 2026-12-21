---
title: Quantum Emotes
description: Spectral Bell Q# circuit, Bell-CHSH witnesses, Fejér analysis, and formal proofs.
sidebar:
  order: 2
---

The quantum sidecar (`quantum/`, `compose.quantum.yaml`) powers `/quantum-emote pair`,
`/quantum-emote talbot`, `/robot-emote quantum`, and `/react-emote quantum` with pure Q# circuits
under `TargetProfile.Base` and a 16-qubit ceiling, with zero classical randomness or FFT fallback
and no changes to the Part I `(base, overlay)` sampling contract.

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

## Part II: Quadratic Gauss Sums, Talbot Revivals & Metaplectic $\mathrm{SL}_2$

The `talbot` subcommand evolves a localized state on the discrete $N \times N$ torus ($N = 2^n$,
default $n = 4$ on 8 qubits) under the separable quadratic propagator $U_{\mathrm{quad}}(\tau) =
F^\dagger \operatorname{diag}(e^{-2\pi i \tau m^2}) F$:

$$
P_1(\tau; y) = \frac{1}{N^2}\left\lvert\sum_{m=0}^{N-1} e^{2\pi i(my/N - \tau m^2)}\right\rvert^2,
\qquad
P_2(\tau; x, y) = P_1(\tau; x) P_1(\tau; y).
$$

- **Metaplectic Clifford algebra (`thm:metaplectic`):** With shear gate $S =
  \operatorname{diag}(\omega_{2N}^{m^2})$, $S Z S^\dagger = Z$, $S X S^\dagger = \omega_{2N} X Z$,
  $(FS)^3 = e^{i\pi/4} I_N$, and every word in $\langle F, S \rangle$ induces projective
  $\mathrm{SL}_2(\mathbb{Z}/N\mathbb{Z})$ Weyl–Heisenberg covariance.
- **Gauss-sum decimation & reciprocity (`thm:talbot-gauss`):** $U_{\mathrm{quad}}(1/2) = X^{N/2}$,
  $G(p, 2^{r+2}) = 2 G(p, 2^r)$ for odd $p$ and $r \ge 2$, $\lvert G(p, 2^r)\rvert^2 = 2 \cdot 2^r$,
  and power-of-two Landsberg–Schaar reciprocity.
- **Dyadic revivals & quantum speed limit (`thm:talbot-revival`):** At $\tau = p / 2^{r+1}$ ($1 \le
  r \le n$), $P_2$ concentrates uniformly on a $2^r \times 2^r$ sub-lattice with zero leakage
  ($\mathrm{PR}_2 = 4^r$, $H_2 = 2r$, flat Rényi-$\alpha$ entropy $2r$), and the Talbot–Bell state
  has $I(B; O) = n - r$ (vanishing at the MUB chirp $\tau = 1/(2N)$). Universal time-reversal
  reflection $P_1(1 - \tau; -y \bmod N) = P_1(\tau; y)$ and the Faulhaber variance bound $1 -
  P_1(\tau; 0) \le (2\pi\tau)^2 \operatorname{Var}(m^2)$ hold for all real $\tau$.
- **Optimal compilation & Hoeffding bound (`thm:talbot-circuit`):** Zero-ancilla bit-reversed
  compilation lowers `SampleTalbot2D` at $n = 4$ (8 qubits) to `16 H, 8 R_1, 24 CR_1` logical gates
  (`16 H, 48 CX, 80 R_Z, 8 M` in Base QIR). $K_n$ round-robin edge coloring achieves exact optimal
  parallel depth $n - 1$ for even $n$ ($3$ layers at $n = 4$) and $n$ for odd $n$.
- **Non-dyadic certificates (`prop:talbot-certificate`):** Kernel-checked $2^{-80}$ enclosures in
  `CertTalbot.lean` certify $\mathrm{PR}_2$ and $H_2$ at $\tau \in \{1/3, 1/5, 1/7, 1/10\}$ for $N =
  16$, with exact antipodal-cancellation zeros at $y = 8$ (`1/3`, `1/5`) and $y = 0$ (`1/10`),
  exported to `spec.json` and tabulated in `tab:talbot-evaluated`.

## Part III: Four-Party Spectral GHZ & Depth-1 Grover-Mixer QAOA

To couple quantum sampling into `/robot-emote quantum` without altering Part I `(base, overlay)`
sampling, `BotgeQuantum.qs` adds two zero-ancilla `TargetProfile.Base` circuits:

- **Four-party Spectral GHZ (`EntangleQuad`, `thm:quad-ghz`):** Prepares $H^{\otimes n_{\max}}$ on
  the first wide register, copies via CNOT onto the paired wide and narrow registers, and applies
  $U_s$ to the first narrow register and $U_{1+s}$ to both second registers. The squared modulus
  factorizes into three Fejér kernels with uniform $2^{-n_{\max}}$ marginal on $w_1$, and stays
  within $2(n_b + n_o) \le 16$ qubits for $1 \le n_b \le 5$, $1 \le n_o \le \min(7, 8 - n_b)$.
- **Depth-1 Grover-mixer QAOA (`SampleQaoaSchedule`, `thm:qaoa-schedule`):** For any $N \ge 1$ and
  normalized costs $c : \{0, \dots, N-1\} \to [0, 1]$, the depth-1 probabilities $P(x) =
  N^{-1}\lvert e^{-i\gamma c_x} + (e^{-i\beta} - 1)\mu\rvert^2$ sum to $1$ and satisfy the universal
  variance-improvement bound at $\gamma = 3/4$, $\beta = -\pi/2$:

$$
\sum_{x=0}^{N-1} c_x P(x) \le \bar{c} - \frac{15}{64}\operatorname{Var}(c).
$$

Zero-ancilla Gray-code Walsh–Hadamard synthesis on $n$ qubits (`1`–`5`, supporting `2`–`24` legal
pick permutations) uses $3n$ Hadamards, $2(2^n - 1)$ $R_Z$ gates, $2(2^n - 2)$ CNOT gates, and $n$
measurements.

- **Five-qubit Grover mask search (`SampleGroverMask5`, `thm:grover-mask`):** Searches any non-empty
  32-bit compatibility bitmask using zero-ancilla Walsh–Hadamard diagonal phase oracles (`5+10k` H,
  `62k` $R_Z$, `60k` CX, `5` M). Exact Chebyshev polynomials give $P_1(8/32) = 1$, partner-search
  floor $\ge 63/100$ for $1 \le M \le 12$, and universal floor $\ge 7/16$ for $1 \le M \le 32$.
- **Four-site Trotterized Hückel circuit (`SampleHuckel4`, `thm:huckel-trotter`):** Evolves a
  half-filled two-electron state on four qubits (`C(4,2) = 6` subspace) with exact particle-number
  conservation under nearest-neighbor XY hopping (`2` X, `22s` $R_Z$, `24s` H, `12s` CX, `4` M).
  Canonical 1,3-butadiene gives $\lambda^4 - 3\lambda^2 + 1 = (\lambda^2 - \lambda - 1)(\lambda^2 +
  \lambda - 1)$ with delocalization energy $2\sqrt{5} - 4 > 0$.

## Q# witness circuits & Base QIR validation

Alongside the Part I production sampler (`EntangleStack`, `PrepareSpectralBell`,
`ApplyFractionalShift`) and witness circuits (`ApplyClock`, `ApplyShift`, `PrepareGeneralizedBell`,
`MeasureLevelOverlap`, `SampleSpectralBellCHSH`), `quantum/src/BotgeQuantum.qs` provides the
branchless Part II Talbot primitives (`ApplyQuadraticPhase`, `ApplyTalbotPropagator`, and
`SampleTalbot2D`) and Part III circuits (`PrepareSpectralGHZ4`, `EntangleQuad`,
`ApplyDiagonalPhases`, `ApplyGroverMixer`, and `SampleQaoaSchedule`).
`scripts/botge_dev/quantum/qsharp_runner.py` checks exact Base QIR gate tallies (`SampleTalbot2D` at
$n = 4$: `{'h': 16, 'cx': 48, 'rz': 80, 'm': 8}`), and `quantum/tests/test_circuit.py` runs an
independent pure-NumPy Base QIR unitary replay agreeing to $10^{-12}$ with Lean's closed forms and
the QDK simulator, plus finite-shot Hoeffding $S_{\mathrm{LCL}} > 2$. `BotgeQuantum.qs` maintains
100% statement and branch coverage.

## Explicit non-claims

- **Finite-dimensional Tsirelson only:** Proved over `Matrix n n ℂ`, not infinite-dimensional
  $C^*$-algebras.
- **Mathematical state certification, not physical Bell experiments:** A local CPU simulation is not
  a loophole-free physical Bell test.
- **No formal Q# compiler/simulator soundness claim:** Compiled Base QIR gate tallies and
  independent QIR-to-NumPy replay provide empirical translation validation on our circuits.
- **Computational-basis `/quantum-emote pair` samples alone do not certify entanglement or
  nonlocality:** Standard $Z$-basis counts are indistinguishable from the separable twin
  $\rho_{\mathrm{diag}}$ ($\lvert\operatorname{Tr}(\rho_{\mathrm{diag}}\mathcal{B})\rvert \le 2$);
  certifying $2\sqrt{2}$ requires the rotated bases of `SampleSpectralBellCHSH`.
- **Discrete finite-torus Talbot evolution only:** Part II proves results on
  $\mathbb{Z}/2^n\mathbb{Z}$ for power-of-two dimensions, not continuum $L^2(\mathbb{R})$
  Schrödinger PDEs or Hausdorff fractal dimension proofs. `prop:talbot-certificate` certifies four
  distinct points $\tau \in \{1/3, 1/5, 1/7, 1/10\}$ at $N = 16$, not arbitrary irrational $\tau$.
- **Zero-classical-fallback runtime boundary:** `pillow` and `numpy` live exclusively in
  `quantum/depict.py` and render only Q#-measured counts passed from `server.py`; if Q# fails or
  exceeds the 15 s sampling budget, `/v1/talbot` fails closed with HTTP `503`.

## HTTP contract & bot integration

- `GET /healthz`: unauthenticated `{"status": "ok", "backend": "cpu"}`.
- Every other route requires a constant-time `Authorization: Bearer <BOTGE_QUANTUM_SECRET>`, checked
  before the body is read, and the sidecar refuses to start without the secret.
  `BOTGE_SIDECAR_DOCS=1` (or `true`/`yes`) serves `/docs`, `/docs/oauth2-redirect`, and
  `/openapi.json` unauthenticated; they are off by default.
- `POST /v1/entangle`: accepts `base_pool_size`, `overlay_pool_size`, and `steps`. Pools exceeding
  16 qubits return HTTP `422`.
- `POST /v1/entangle-quad`: accepts `base_pool_size`, `overlay_pool_size`, and `steps` (`1`–`6`),
  samples `EntangleQuad` on at most 16 qubits ($2(n_b + n_o) \le 16$), and returns two paired
  `(base_index, overlay_index)` draws.
- `POST /v1/qaoa-schedule`: accepts normalized `costs` (`2`–`24` entries), runs pure-Python FWHT
  Walsh–Hadamard decomposition, samples `SampleQaoaSchedule` on 1–5 qubits at $\gamma = 3/4$, $\beta
  = -\pi/2$, and returns the selected legal schedule index.
- `POST /v1/grover-mask`: accepts a non-zero 32-bit `mask`, runs pure-Python Walsh–Hadamard phase
  decomposition, samples `SampleGroverMask5` with optimal iteration count $k(M)$, and returns the
  measured marked substrate index.
- `POST /v1/huckel4`: accepts `alphas` (4 values in `[-4, 4]`), `betas` (3 values in `[-4, 4]`),
  `dt` in `(0, 1]`, `trotter_steps` in `1..=4`, and `shots` in `16..=512`, runs `SampleHuckel4`,
  verifies Hamming weight 2 on every shot, and returns measured `site_densities`.
- `POST /v1/talbot`: accepts `mode` (`"frame"` or `"sweep"`), optional finite `tau` in `[0, 1]`
  (required for `"frame"`, omitted for `"sweep"`), `bits` (default `4`, 8-qubit `16×16` grid),
  `emote_name`, optional validated base64 PNG/WebP `sprite_b64`, `diagram` (default `false`), and
  `size` (`1`–`4`, default `2`). Option B sampling runs `1,024` shots in `"frame"` mode (PNG output
  `≤ 1 MiB`) and `16 × 256 = 4,096` shots across curated `tau` points in `"sweep"` mode (animated
  WebP `≤ 2 MiB`). Setting `diagram: true` attaches a Q#-measured 1D marginal carpet PNG
  (`≤ 128 KiB`).
- A request waits at most 10 s for the sampling lock, then gets HTTP `503` (`sidecar busy`) without
  sampling; sampling itself stops after 15 s (HTTP `503`).
- `crates/botge-quantum` stays image-dependency-free, enforces a 30-second deadline (covering wait
  and sampling), at most 4 in-flight requests, strict response/metric verification, zero retries,
  and no classical fallback.

## Formal proofs & checks

- **Lean 4 + Mathlib (`quantum/proofs/lean/`)**: zero-backdoor proofs of all 24 specification labels
  exported in `BotgeLean.Paper` (Part I: `WeylHeisenberg.lean`, `BellTsirelson.lean`,
  `FejerAnalysis.lean`, `RejectionMoments.lean`; Part II: `MetaplecticClifford.lean`,
  `QuadraticGauss.lean`, `TalbotRevival.lean`, `TalbotCircuit.lean`, `CertTalbot.lean`; Part III:
  `QuadGHZ.lean`, `QaoaSchedule.lean`; Grover/Hückel: `GroverMask.lean`, `HuckelTrotter.lean`), plus
  $2^{-80}$ fixed-point witness enclosures in `CertData.lean` (`certIv`) and `CertTalbot.lean`
  certifying all 42 Fejér kernels, 414 triples, 7 `tab:evaluated` rows, and 4 `tab:talbot-evaluated`
  non-dyadic Talbot points.
- **Specification export (`quantum/proofs/spec.json`)**: generated by `BotgeLean/ExportSpec.lean`
  via `Lean.Data.Json`, embedded in `crates/botge-quantum` via `include_str!` for Miri parity, and
  cross-checked against LaTeX by `quantum_tex.py`.
- **Single-pass audit & 5-kernel `--paranoid` replay**: per-module `leanchecker`, single-pass
  `audit_axioms --write-owned` (`[propext, Classical.choice, Quot.sound]`), pure-Python completeness
  checks across `owned.txt` and `export.ndjson` for all 24 labels, and `--paranoid` replay across
  `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, and `nanoda_bin`.
- **SymPy, Z3 & 50-digit checks (`quantum/proofs/symbolic/`)**: covers Part I Weyl–Heisenberg
  algebra, Tsirelson SOS/Landau/saturation, Fejér DFT/Parseval, $O(N^{-2})$ rates, and rejection
  moments; Part II metaplectic covariance, Gauss-sum decimation/reciprocity, dyadic revivals,
  optimal $K_n$ depth, and 50-digit cross-checks of all four `CertTalbot.lean` enclosures; and Part
  III 3-Fejér GHZ-4 factorization/budget plus GM-QAOA-1 normalization, variance bound, and Z3 Taylor
  checks.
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
