---
title: Orbital Three-Body Dynamics
description: Chaotic planar three-body LogH integrator, invariants, and zero-backdoor proofs.
sidebar:
  order: 6
---

The orbital sidecar (`orbital/`, `compose.orbital.yaml`) powers `/orbit-emote`. Three catalog emotes
(plus optional trailing overlays, up to six tokens total) evolve under unsoftened planar Newtonian
gravity (`G = 1`) via Mikkola-Tanikawa Logarithmic Hamiltonian (`LogH`) Yoshida-4 integration.

## Fixed certified scenarios

| Scenario            | Masses  | Angular momentum `L0` | Notes                                  |
| ------------------- | ------- | --------------------- | -------------------------------------- |
| `classic` (default) | `1:1:1` | `-21/100`             | Asymmetric chaotic interplay, `H0 < 0` |
| `pythagorean`       | `3:4:5` | `0`                   | Burrau right triangle, `H0 = -769/60`  |
| `unstable-lagrange` | `1:1:1` | `357523/156800`       | Gascheau-Routh unstable (`1/3 > 1/27`) |

## What the command checks

1. **Token grouping**: exactly three base bodies, optional overlays stacked on the preceding body,
   and no more than six tokens total.
2. **Closed-form invariants**: embedded `orbital/proofs/spec.json` (`include_str!` for Miri parity)
   binds initial masses, positions, momenta, `L0`, `T0`, `I0`, `I'(0)`, Sundman inequality, and
   exact Pythagorean energy `H0 = -769/60`.
3. **Runtime diagnostics**: Rust accepts a rollout only when `max |dH| <= 1e-3`, `max |dL| <= 1e-9`,
   `min I(t) >= sundman_floor`, `min r_ij(t) > 0`, `FTLE` is finite, step count is positive, and
   decoded media bytes match the declared WebP or PNG signature and size limits.
4. **Telemetry diagram**: when `diagram` is `true`, the sidecar attaches a 3-panel dark-mode PNG
   (`<= 128 KiB`) showing the Montgomery shape sphere `S^2`, LogH drift and inertia `I(t)`, and
   close-encounter distance `min r_ij(t)` alongside the running FTLE.

Sidecar failures, a busy renderer, or a failed check become an ephemeral error. Botge never
fabricates a trajectory.

## Run the proofs

```sh
uv sync --locked --group dev --group proofs --extra orbital
(cd orbital/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs orbital
```

`--paranoid` replays the exported proofs on five Lean kernels. Browse the specification:
[Dark PDF](/Botge/papers/botge-orbital.pdf) · [Light PDF](/Botge/papers/botge-orbital-light.pdf) ·
[LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/orbital/docs/botge-orbital.tex).
