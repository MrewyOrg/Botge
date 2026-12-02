---
title: Quantum & Chemistry Emotes
description: Draw entangled emote pairs and react emotes with Botge's verified science sidecars.
sidebar:
  order: 5
---

When the host enables the optional science sidecars, Botge registers two additional slash commands.

## `/quantum-emote`

Draws a base emote and an overlay emote from a single shot of a simulated Q# quantum circuit.

| Option  | Type    | Default | Description                             |
| ------- | ------- | ------- | --------------------------------------- |
| `steps` | Integer | `3`     | Coupling steps of the circuit (`1`–`6`) |
| `size`  | Integer | `2`     | Provider image scale (`1`–`4`)          |

## `/react-emote`

Reacts two catalog emotes under organic chemistry rules using the CPU-only RDKit sidecar.

| Option       | Type    | Default | Description                                     |
| ------------ | ------- | ------- | ----------------------------------------------- |
| `reactant_a` | String  | —       | First emote reactant (required, autocomplete)   |
| `reactant_b` | String  | —       | Second emote reactant (required, autocomplete)  |
| `condition`  | String  | `auto`  | Reaction condition (autocomplete)               |
| `size`       | Integer | `2`     | Provider image scale (`1`–`4`)                  |
| `diagram`    | Boolean | `true`  | Attach a dark-mode 2D skeletal reaction diagram |

For the underlying circuit equations, register budgets, 32-substrate atlas, and Lean 4 / SymPy
formal proofs, see the [Science](/Botge/science/) section.
