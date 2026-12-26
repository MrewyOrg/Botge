---
title: 'The Botge Theorem: Multi-Scale Compositing'
description:
  Pure-abstraction Lean 4 formalization of multi-scale Porter–Duff (base, overlay) compositing and
  single-input normalization on the n-torus, built atop Analysis Book Three.
sidebar:
  order: 10
---

The `theorem/` vertical formalizes the **Botge Theorem** — a multi-scale master integral identity
for Botge's core `(base, overlay)` emote-compositing operation — together with the two single-input
normalization theorems (weighted multi-scale wavelet detail boost and shadow-safe perceptual $L^2$
contrast normalization). Unlike the five science emote sidecars, **`theorem/` adds no Discord slash
command, no Python sidecar, no Rust crate, and no numerical certificates**.

## The equation

Given a base image $b$, an overlay image $o$, the overlay's alpha channel $\alpha_o : \mathbb{T}^n
\to [0, 1]$, and a unit-energy admissible wavelet $\psi$ ($\int_0^\infty |\psi(t)|^2\,\frac{dt}{t} =
1$), lift Porter–Duff alpha compositing $b \oplus_{\alpha_o} o := (1 - \alpha_o) b + \alpha_o o$
across every continuous scale $t \in (0, \infty)$ with $L = \sqrt{-\Delta}/(2\pi)$:

$$
\mathcal{B}_\psi^{\alpha_o}(b, o)
= \int_0^\infty \psi_t^* * \bigl(\psi_t * b \oplus_{\alpha_o} \psi_t * o\bigr)\,\frac{dt}{t}
= \frac{1}{2\pi}\int_{-\infty}^{\infty} \bigl|\mathcal{M}\psi(i\omega)\bigr|^2 \,
  L^{i\omega}\!\bigl(L^{-i\omega} b \oplus_{\alpha_o} L^{-i\omega} o\bigr)\,d\omega
$$

## What the theorem proves

1. **Mellin–unitary-flow duality & strong convergence:** The scale-compositing integral equals a
   Mellin-weighted average of unitary phase flows, holding weakly and as the strong $L^2$-limit of
   truncated Bochner integrals over $[(N+1)^{-1}, N+1]$.
2. **Endpoint & swap symmetries:** A transparent overlay ($\alpha_o \equiv 0$) recovers $P_0^\perp
   b$, an opaque overlay ($\alpha_o \equiv 1$) recovers $P_0^\perp o$, self-overlay ($o = b$)
   returns $P_0^\perp b$ for every mask, and swapping `(b, o)` corresponds to inverting $\alpha_o
   \mapsto 1 - \alpha_o$.
3. **Sharp $\sqrt{2}$ energy stability:** For any a.e. bounds $1 - \alpha_o \le c_0$ and $\alpha_o
   \le c_1$, $\|\mathcal{B}_\psi^{\alpha_o}(b, o)\|_{L^2}^2 \le c_0 \|b\|_{L^2}^2 + c_1
   \|o\|_{L^2}^2 \le \|b\|_{L^2}^2 + \|o\|_{L^2}^2$.
4. **Exact flat-vs-multi-scale dichotomy:** Multi-scale compositing agrees with flat pixel
   compositing on mean-zero signals for all $(b, o)$ **if and only if** $\alpha_o$ is constant a.e.
   on $\mathbb{T}^n$.
5. **Iterated ergodic pinching:** Repeated application of the Calderón–Mellin channel to
   $M_{\alpha_o}$ converges strongly to equal-frequency spectral pinching
   $\mathcal{P}_L(M_{\alpha_o})$.
6. **Unit-energy witness:** $\psi_0(t) = 2 t e^{-t} \mathbf{1}_{(0,\infty)}(t)$ satisfies
   $C_{\psi_0} = 1$.

## Single-input normalization theorems

### Weighted multi-scale wavelet detail boost (`thm_botge_wavelet_boost`)

For a bounded nonnegative scale weight $w : (0, \infty) \to [0, W]$ and unit-energy wavelet $\psi$,
define $\mathcal{W}_{\psi,w} = P_0^\perp + \mathcal{D}_{\psi,w}$ with spectral multiplier
$m_{\psi,w}(r) = \int_0^\infty w(t)\,|\psi(tr)|^2\,\frac{dt}{t}$ ($r > 0$), and boosted composite
$\mathcal{B}_{\psi,w}^{\alpha_o}(b, o) = \mathcal{W}_{\psi,w}(\mathcal{B}_\psi^{\alpha_o}(b, o))$:

1. **Self-adjointness & zero-weight recovery:** $\mathcal{W}_{\psi,w}^\* = \mathcal{W}_{\psi,w}$,
   $\mathcal{W}_{\psi,0} = P_0^\perp$, and $\mathcal{B}_{\psi,0}^{\alpha_o} =
   \mathcal{B}_\psi^{\alpha_o}$.
2. **Sharp Hilbert-space norm bounds:** $\|P_0^\perp x\|_{L^2} \le \|\mathcal{W}_{\psi,w} x\|_{L^2}
   \le (1 + W)\|x\|_{L^2}$.
3. **Weak scale-integral representation:** $\int_0^\infty (1 + w(t))\,\langle \psi(tL)u, \psi(tL)v
   \rangle\,\frac{dt}{t} = \langle u, \mathcal{W}_{\psi,w} v \rangle$.
4. **Boosted energy stability:** $\|\mathcal{B}_{\psi,w}^{\alpha_o}(b, o)\|_{L^2}^2 \le (1 + W)^2
   (c_0 \|b\|_{L^2}^2 + c_1 \|o\|_{L^2}^2) \le (1 + W)^2 (\|b\|_{L^2}^2 + \|o\|_{L^2}^2)$.
5. **Two-band witness:** $w(t) = \varepsilon_1 \mathbf{1}_{[a_1,b_1]}(t) + \varepsilon_2
   \mathbf{1}_{[a_2,b_2]}(t)$ has uniform bound $W = \varepsilon_1 + \varepsilon_2$.

### Shadow-safe perceptual $L^2$ contrast normalization (`thm_botge_contrast_norm`)

Combine concave shadow lifting $\Gamma_\gamma(y) = y^\gamma$ ($0 < \gamma \le 1$) with an
endpoint-anchored contrast curve $C_{\omega,g,\mu}(y) = y + (g - 1)(y - \mu)\omega(y)$ ($g \ge 1$)
for a continuous taper window $\omega : [0, 1] \to [0, 1]$ satisfying $\omega(0) = \omega(1) = 0$
(including both $\sqrt{\sin(\pi y)}$ and $\sin(\pi y)$):

1. **Endpoint preservation:** $T_{\omega,\gamma,g,\mu}(0) = 0$ and $T_{\omega,\gamma,g,\mu}(1) = 1$.
2. **Monotone shadow lift:** $\Gamma_\gamma$ is strictly increasing on $[0, 1]$, and $L \le
   \Gamma_\gamma \circ L \le 1$ with $\Gamma_\gamma \circ L \ge 0$ a.e.
3. **Alpha-weighted $L^2$ variance expansion:** The alpha-weighted variance $V_2$ around $\mu$
   satisfies $V_1 \le V_2 \le g^2 V_1$.
4. **Order & range preservation for $\sin(\pi y)$:** Whenever $(g - 1)\pi < 1$ ($g < 1 + 1/\pi
   \approx 1.318$) and $\mu \in [0, 1]$, $T_{\omega_{\sin},\gamma,g,\mu}$ is strictly increasing on
   $[0, 1]$ and maps $[0, 1]$ into $[0, 1]$.

## Relationship to runtime rendering

At runtime, Botge's emote renderer applies discrete finite-grid versions of the two single-input
normalization theorems (a 2-band Difference-of-Gaussians detail boost and alpha-weighted shadow-safe
$L^2$ contrast normalization with gain capped at `1.31`) to each input emote. Multi-emote stacking
uses flat pixel-space Porter–Duff compositing to keep cutout edges sharp; Theorem 1.1 formalizes the
continuous multi-scale lift and characterizes exactly when the two agree.

## Architecture

```mermaid
flowchart LR
  a3["BotgeAnalysis3Lean.Core.CalderonMellin"] --> core["OverlayCore.lean"]
  core --> thm["BotgeTheorem.lean (thm_botge_theorem)"]
  thm --> norm["Normalization.lean (wavelet boost & contrast norm)"]
  norm --> audit["audit_axioms --write-owned (trustLevel = 0)"]
  audit --> spec["ExportSpec -> theorem/proofs/spec.json"]
```

`theorem/proofs/lean/` imports `botge_analysis3_lean` via a Lake local path dependency
(`../../../analysis3/proofs/lean`), so future extensions can also pull directly from `analysis3`,
`analysis2`, or `analysis` on the shared `v4.36.0` toolchain.

## Formal specification & checks

- [Dark PDF](/Botge/papers/botge-theorem.pdf) · [Light PDF](/Botge/papers/botge-theorem-light.pdf) ·
  [Christmas Edition PDF](https://github.com/MrewyOrg/Botge/blob/main/theorem/docs/botge-theorem-christmas.pdf)
  · [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/theorem/docs/botge-theorem.tex)

```sh
uv sync --locked --group dev --group proofs
(cd theorem/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs theorem
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs theorem --paranoid
```
