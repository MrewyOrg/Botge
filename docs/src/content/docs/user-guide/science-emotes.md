---
title: Science Emotes
description: Sample quantum circuits, react organic emotes, and evaluate harmonic path integrals.
sidebar:
  order: 7
---

When the host enables the optional science sidecars, Botge registers up to three additional slash
commands independently based on which sidecars are configured.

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

## `/path-emote`

Samples a harmonic Euclidean path-integral worldline between two non-overlay catalog emotes using
the CPU-only analysis sidecar. Emotes sit on the field in alphabetical order, so the reply walks
through the alphabet from `start` to `end`; any enabled non-overlay emote works as an endpoint, even
in catalogs above 1024 emotes.

| Option    | Type    | Default | Description                                                      |
| --------- | ------- | ------- | ---------------------------------------------------------------- |
| `start`   | String  | —       | Starting boundary emote (required, autocomplete)                 |
| `end`     | String  | —       | Ending boundary emote (required, autocomplete)                   |
| `slices`  | Integer | `7`     | Interior Euclidean time slices (`2`–`14`)                        |
| `horizon` | Integer | `2`     | Euclidean time horizon `T` (`1`–`4`)                             |
| `omega`   | String  | `1`     | Harmonic oscillator frequency (`0.5`, `1`, `2`, autocomplete)    |
| `animate` | Boolean | `true`  | Looping WebP sequence with progress bar (`false` for strip)      |
| `diagram` | Boolean | `false` | Attach a dark-mode worldline & continuum convergence PNG diagram |
| `size`    | Integer | `2`     | Provider image scale (`1`–`4`)                                   |

For the underlying circuit equations, register budgets, 32-substrate atlas, harmonic path integral
derivation, and Lean 4 / SymPy formal proofs, see the [Science](/Botge/science/) section.
