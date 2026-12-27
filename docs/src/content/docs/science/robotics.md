---
title: Robotics Compose Arm
description: 5-DOF MuJoCo emote-compose arm, closed-form checks, and zero-backdoor proofs.
sidebar:
  order: 5
---

The robotics sidecar (`robotics/`, `compose.robotics.yaml`) powers `/robot-emote classical` and
`/robot-emote quantum`. One to four catalog emotes are placed with the same column and overlay rules
as `/emote-compose`, then a CPU-only MuJoCo arm picks them from a bag and sets them on a stage rail.

## What the command checks

1. **Layout**: column pitch `13/100` m and overlay step `11/500` m keep tiles from overlapping.
2. **Reach**: every bag and stage point stays in the annulus `ρ ∈ [1/5, 4/5]` m with horizontal
   radius `r ≥ 9/50` m. Inverse kinematics is the elbow-up branch, with `q1 + q2 + q3 = 0` and
   `q0 + q4 = 0`.
3. **Pitch dynamics**: the inertia determinant is at least `27/10000`, the Coriolis matrix is
   passive, and the PD-plus-gravity law has a nonincreasing Lyapunov function.
4. **Clearance**: the quintic transit stays above the bag rim. The sidecar reports rim clearance,
   the smallest Jacobian determinant, and the Lyapunov drop. Rust accepts the reply only when those
   values and the slot coordinates match the closed forms, and the media is a WebP or PNG.

## Quantum integration (`/robot-emote quantum`)

When both the robotics and quantum sidecars are configured, Botge registers `/robot-emote quantum`
and orchestrates the two independent sidecars in Rust (no sidecar-to-sidecar HTTP calls, and zero
classical RNG fallback on quantum errors):

- **Bounded Fejér nudges & park recovery (`thm:nudged-envelope`)**: signed circular Fejér
  displacements mapped to `[-1, 1]` drive horizontal column nudges (`|dx| ≤ 1/100` m) and pitch
  velocity impulses at `park_regulate` entry (`|dq1|, |dq2| ≤ 1/2` rad/s). MuJoCo physically
  recovers while staying inside the certified reach, clearance, and Lyapunov bounds.
- **Legal pick-order selection (`thm:legal-pick-orders`)**: depth-1 Grover-mixer QAOA
  (`/v1/qaoa-schedule`) chooses among legal base-before-overlay pick permutations scored by exact L2
  joint-space travel cost from `ik_tcp`.

Sidecar failures, a busy renderer, or a failed check become an ephemeral error. Botge does not
invent a composition.

## Run the proofs

```sh
uv sync --locked --group dev --group proofs --extra robotics
(cd robotics/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs robotics
```

`BotgeRoboticsLean.Paper` exports 14 audited `.tex` labels (including `QuantumEnvelope.lean` for
`thm:nudged-envelope` and `thm:legal-pick-orders`). `--paranoid` replays the exported proofs on five
Lean kernels. Browse the specification: [Dark PDF](/Botge/papers/botge-robotics.pdf) ·
[Light PDF](/Botge/papers/botge-robotics-light.pdf) ·
[LaTeX source](https://github.com/MrewyOrg/Botge/blob/main/robotics/docs/botge-robotics.tex).
