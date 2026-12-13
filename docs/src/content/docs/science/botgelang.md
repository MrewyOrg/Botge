---
title: BotgeLang
description: Formally verified algebraic emote composition language in pure Lean 4.
sidebar:
  order: 5
---

BotgeLang is a per-emote algebraic composition language compiled by a standalone, CompCert-style
Lean 4 binary (`botge_lang`, `lang/proofs/lean/`), invoked over bounded stdin/stdout JSON by
`crates/botge-lang` and lowered to alpha-preserving `FFmpeg` filtergraphs in `crates/botge-emotes`.

## Algebraic structure: $D_4 \times \mathcal{T} \times \mathcal{C}$

Every `+emote` expression normalizes nested operators into a bounded list ($1 \le n \le 32$) of
emote tokens paired with orthogonal canonical transforms:

1. **Spatial symmetry ($D_4$)**: `rotate(e, 90|180|270)`, `flipH(e)`, and `flipV(e)` fuse into one
   of eight elements $(\mathrm{rot} \in \mathrm{Fin}\;4,\;\mathrm{flip} \in \mathrm{Bool})$,
   swapping width and height before aspect-ratio fitting on quarter turns.
2. **Temporal monoid ($\mathcal{T}$)**: `speed(e, k)` ($k \in [\tfrac{1}{4}, 8]$, bounded
   denominators $\le 10000$), `reverse(e)`, `freeze(e, t)` ($t \in [0, 1]$), and `loop(e, n)` ($n
   \in \{1..8\}$) normalize to either `Frozen(num, den)` (absorbing, collapsing reversed frame
   positions to $(d - n)/d$) or `Playing(speed_num, speed_den, reversed, loops)`.
3. **Color & alpha monoid ($\mathcal{C}$)**: `hue(e, deg)`, `grayscale(e)`, `tint(e, #rrggbb)`,
   `invert(e)`, and `opacity(e, p)` normalize in fixed stage order
   (`hue -> grayscale -> tint -> invert -> opacity`) and lower strictly via RGBA `colorchannelmixer`
   matrices and `negate=negate_alpha=0` so transparent regions stay clean.
4. **Column grouping & looping**: Catalog overlay flags automatically group layers into columns,
   multi-input durations use post-transform `effectiveDurationMs`, and shorter animations extend
   across the longest column via explicit filtergraph `loop` before `setpts`.

## Formal proofs & verification

The Lean 4 formalization (`leanprover/lean4:v4.36.0`, zero Mathlib) enforces `warningAsError = true`
with zero `sorry`, `axiom`, `opaque`, `native_decide`, or `@[implemented_by]` backdoors:

- **307 theorems and 474 definitions** audited at `trustLevel = 0` against only `propext`,
  `Classical.choice`, and `Quot.sound` and rechecked per module by `leanchecker`.
- **End-to-end soundness**: `compileRequest_budget_sound` proves that every accepted JSON compile
  request emits a canonical `RenderPlan` satisfying input count, speed, loop, opacity, and
  denominator bounds.
- **LaTeX traceability**:
  [botge-lang.tex](https://github.com/MrewyOrg/Botge/blob/main/lang/docs/botge-lang.tex) maps nine
  milestone theorems 1-to-1 to `BotgeLangLean.Paper`.

```sh
.venv/bin/botge-dev proofs lang
```
