---
title: 'The Botge Theorem: Multi-Scale Compositing'
description:
  Pure-abstraction Lean 4 formalization of multi-scale Porter–Duff (base, overlay) compositing on
  the n-torus, built atop Analysis Book Three.
sidebar:
  order: 10
---

The `theorem/` vertical formalizes the **Botge Theorem** — a multi-scale master integral identity
for Botge's core `(base, overlay)` emote-compositing operation. Unlike the five science emote
sidecars, **`theorem/` adds no Discord slash command, no Python sidecar, no Rust crate, and no
numerical certificates**.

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

## Architecture

```mermaid
flowchart LR
  a3["BotgeAnalysis3Lean.Core.CalderonMellin"] --> core["OverlayCore.lean"]
  core --> thm["BotgeTheorem.lean (thm_botge_theorem)"]
  thm --> audit["audit_axioms --write-owned (trustLevel = 0)"]
  audit --> spec["ExportSpec -> theorem/proofs/spec.json"]
```

`theorem/proofs/lean/` imports `botge_analysis3_lean` via a Lake local path dependency
(`../../../analysis3/proofs/lean`), so future extensions can also pull directly from `analysis3`,
`analysis2`, or `analysis` on the shared `v4.36.0` toolchain.

## Formal specification & checks

- [Dark PDF](/Botge/papers/botge-theorem.pdf) · [Light PDF](/Botge/papers/botge-theorem-light.pdf) ·
  [LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/theorem/docs/botge-theorem.tex)

```sh
uv sync --locked --group dev --group proofs
(cd theorem/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs theorem
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs theorem --paranoid
```
