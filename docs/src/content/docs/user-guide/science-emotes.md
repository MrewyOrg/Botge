---
title: Science Emotes
description:
  Sample quantum circuits, react organic emotes, evaluate harmonic path integrals, picture SU(3)
  gauge theory, compose emotes with a MuJoCo arm, and simulate chaotic three-body orbits.
sidebar:
  order: 7
---

When the host enables the optional science sidecars, Botge registers up to six additional slash
commands independently based on which sidecars are configured. The analysis sidecar enables both
`/path-emote` and `/gauge-emote`. The robotics sidecar enables `/robot-emote`, and the orbital
sidecar enables `/orbit-emote`.

## `/quantum-emote`

Samples pure `TargetProfile.Base` Q# circuits on the CPU-only quantum sidecar.

### `pair`

Draws a base emote and an overlay emote from a single shot of a simulated spectral Bell circuit.

| Option  | Type    | Default | Description                             |
| ------- | ------- | ------- | --------------------------------------- |
| `steps` | Integer | `3`     | Coupling steps of the circuit (`1`–`6`) |
| `size`  | Integer | `2`     | Provider image scale (`1`–`4`)          |

### `talbot`

Propagates one catalog emote on an 8-qubit discrete `16×16` quantum Talbot torus (`SampleTalbot2D`).
Omitting `tau` renders a 16-frame animated WebP sweep (`256` shots/frame, `4,096` shots total);
providing `tau` renders a single-frame PNG (`1,024` shots).

| Option    | Type    | Default | Description                                                      |
| --------- | ------- | ------- | ---------------------------------------------------------------- |
| `emote`   | String  | —       | Catalog emote name to propagate (required, autocomplete)         |
| `tau`     | String  | sweep   | Time in `[0, 1]` (fraction autocomplete or decimal; omit: sweep) |
| `diagram` | Boolean | `false` | Attach the Q#-measured 1D marginal carpet PNG (`<= 128 KiB`)     |
| `size`    | Integer | `2`     | Output canvas scale (`1`–`4`)                                    |

## `/react-emote`

Reacts two catalog emotes under organic chemistry rules using the CPU-only RDKit sidecar.
`/react-emote` has two subcommands: `classical` (registered whenever the chemistry sidecar is
configured) and `quantum` (registered only when both the chemistry and quantum sidecars are
configured). Reaction captions report the product formula, molecular weight, exact index of hydrogen
deficiency (`IHD`), and any non-zero ring or π-bond delta (`ΔR`, `Δπ`).

### `/react-emote classical`

Reacts two specified catalog emotes directly, with mutual partner and condition autocomplete.

| Option       | Type    | Default | Description                                     |
| ------------ | ------- | ------- | ----------------------------------------------- |
| `reactant_a` | String  | —       | First emote reactant (required, autocomplete)   |
| `reactant_b` | String  | —       | Second emote reactant (required, autocomplete)  |
| `condition`  | String  | `auto`  | Reaction condition (autocomplete)               |
| `size`       | Integer | `2`     | Provider image scale (`1`–`4`)                  |
| `diagram`    | Boolean | `true`  | Attach a dark-mode 2D skeletal reaction diagram |

### `/react-emote quantum`

Couples Botge's quantum and chemistry sidecars without sidecar-to-sidecar calls or classical RNG
fallback (any quantum sidecar error fails closed ephemerally). Omitted reactants are selected via
5-qubit Grover search (`SampleGroverMask5`) over the 32-substrate compatibility bitmask
(guaranteeing at least `27/32` worst-case and `4010665/4194304` ≈ `95.6%` mean first-shot hit
probability across the 32-substrate atlas, and exact `1.0` at `8` partners). Every reaction also
runs a 4-qubit half-filled Trotterized Hückel circuit (`SampleHuckel4`) using symmetric Streitwieser
heteroatom parameters, computes the exact 4-site frontier HOMO–LUMO gap (`Δε`), and overlays both
the gap and the measured π-electron site densities directly onto a `320×160` RDKit Cairo PNG strip.

| Option          | Type    | Default | Description                                                |
| --------------- | ------- | ------- | ---------------------------------------------------------- |
| `reactant_a`    | String  | —       | Optional first reactant; omit to sample with Grover-5      |
| `reactant_b`    | String  | —       | Optional second reactant; omit to search via Grover-5      |
| `condition`     | String  | `auto`  | Reaction condition (autocomplete)                          |
| `trotter_steps` | Integer | `2`     | First-order Trotter steps for Hückel-4 (`1`–`4`)           |
| `size`          | Integer | `2`     | Provider image scale (`1`–`4`)                             |
| `diagram`       | Boolean | `true`  | Attach the `320×160` reaction + Hückel-4 density strip PNG |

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

## `/gauge-emote`

Pictures `SU(3)` lattice gauge theory with catalog emotes. Both subcommands reply with a static PNG
grid and a caption of Lean kernel-checked values.

### `mosaic`

Samples a 2D Wilson lattice exactly: each plaquette (lattice square) is an independent `SU(3)`
matrix, and its normalized trace picks an emote from the whole catalog in alphabetical order. Strong
coupling (`beta = 1/2`) scatters the mosaic across the catalog; weak coupling (`beta = 18`) keeps
plaquettes near the identity, so most tiles are the last emotes alphabetically. The caption compares
the mean plaquette and the Wilson loop of the whole grid with their exact expectations.

| Option   | Type    | Default | Description                                                |
| -------- | ------- | ------- | ---------------------------------------------------------- |
| `width`  | Integer | `4`     | Plaquettes per row (`2`–`6`)                               |
| `height` | Integer | `4`     | Rows of plaquettes (`2`–`6`); at most 30 plaquettes in all |
| `beta`   | String  | `6`     | Coupling (`1/2`, `1`, `2`, `3`, `4`, `6`, `9`, `12`, `18`) |
| `size`   | Integer | `2`     | Provider image scale (`1`–`4`)                             |

### `confine`

Joins two emotes by a confining flux tube. Nothing is sampled: the tube fades the `start` emote by
the area-law factor `e^(−σ d)` on its way to `end`, as an illustration of confinement. The caption
gives the proved bounds: `σ` and the clustering rate `m_G` are certified lower bounds, not the
string tension or a glueball mass. These are classical strong-coupling lattice results, not a
continuum Yang–Mills result.

| Option      | Type    | Default  | Description                                           |
| ----------- | ------- | -------- | ----------------------------------------------------- |
| `start`     | String  | —        | Emote at one end of the tube (required, autocomplete) |
| `end`       | String  | —        | Emote at the other end (required, autocomplete)       |
| `dimension` | Integer | `4`      | Lattice dimension `D` (`3` or `4`)                    |
| `beta`      | String  | `1/1000` | Certified coupling for `D` (autocomplete)             |
| `length`    | Integer | `4`      | Tube length `R` (`1`–`8`)                             |
| `size`      | Integer | `2`      | Provider image scale (`1`–`4`)                        |

The certified couplings are `1/1000`, `1/500`, and `1/250` for `D = 3`, and `1/1000`, `1/500`, and
`1/400` for `D = 4`.

## `/robot-emote`

Places one to four catalog emotes with a CPU-only MuJoCo arm. `/robot-emote` has two subcommands:
`classical` (registered whenever the robotics sidecar is configured) and `quantum` (registered only
when both the robotics and quantum sidecars are configured). The reply is an animated WebP by
default, or a still PNG strip when `animate` is off.

### `/robot-emote classical`

Places the emotes you name directly, using the same space-separated syntax and autocomplete as
`/emote-compose`. Overlays stack on the preceding base.

| Option    | Type    | Default | Description                                   |
| --------- | ------- | ------- | --------------------------------------------- |
| `emotes`  | String  | —       | Space-separated catalog names (required, 1–4) |
| `animate` | Boolean | `true`  | Animated WebP instead of a still PNG strip    |
| `diagram` | Boolean | `false` | Attach the telemetry PNG                      |
| `size`    | Integer | `2`     | Provider image scale (`1`–`4`)                |

### `/robot-emote quantum`

Couples Botge's quantum and robotics sidecars without sidecar-to-sidecar calls or classical RNG
fallback (any quantum sidecar error fails closed ephemerally). Signed circular Fejér displacements
drive bounded horizontal column nudges (`|dx| ≤ 1/100` m) and park-entry pitch velocity impulses
(`|dq1|, |dq2| ≤ 1/2` rad/s) that MuJoCo physically recovers and Rust verifies. Depth-1 Grover-mixer
QAOA (`γ = 3/4`, `β = -π/2`) selects the arm's legal base-before-overlay pick order using exact L2
joint-space travel cost.

- Omit `emotes` to draw `(base, overlay)` pairs from Q#: `pairs = 2` (default) samples a 4-party
  Spectral GHZ circuit (`EntangleQuad`, 2 pairs / 4 emotes); `pairs = 1` samples the Spectral Bell
  circuit (`EntangleStack`, 1 pair / 2 emotes).
- Provide `emotes` (1–4 names, autocomplete) to compose those emotes while sampling a Spectral
  Bell–Fejér draw for the nudge, park kick, and QAOA pick order. Passing both `emotes` and `pairs`
  is rejected.

| Option    | Type    | Default | Description                                                   |
| --------- | ------- | ------- | ------------------------------------------------------------- |
| `emotes`  | String  | —       | Optional space-separated catalog names (1–4, autocomplete)    |
| `pairs`   | Integer | `2`     | Quantum-drawn `(base, overlay)` pairs (`1` Bell or `2` GHZ-4) |
| `steps`   | Integer | `3`     | Coupling steps of the quantum circuit (`1`–`6`)               |
| `animate` | Boolean | `true`  | Animated WebP instead of a still PNG strip                    |
| `diagram` | Boolean | `false` | Attach the telemetry PNG with quantum metadata                |
| `size`    | Integer | `2`     | Provider image scale (`1`–`4`)                                |

## `/orbit-emote`

Simulates three catalog emotes (plus optional trailing overlays, max six tokens total) under
unsoftened planar Newtonian gravity (`G = 1`) via Mikkola-Tanikawa `LogH` Yoshida-4 integration.

| Option     | Type    | Default   | Description                                        |
| ---------- | ------- | --------- | -------------------------------------------------- |
| `emotes`   | String  | —         | 3 base emotes plus optional overlays (3–6 tokens)  |
| `scenario` | Choice  | `classic` | `classic`, `pythagorean`, or `unstable-lagrange`   |
| `animate`  | Boolean | `true`    | Animated WebP instead of a still 5-panel PNG strip |
| `diagram`  | Boolean | `false`   | Attach the 3-panel telemetry PNG (`<= 128 KiB`)    |
| `size`     | Integer | `2`       | Output resolution tier (`1`–`4`)                   |

For the underlying circuit equations, register budgets, 32-substrate atlas, harmonic path integral
derivation, compose-arm certificates, three-body invariants, and Lean 4 / SymPy formal proofs, see
the [Science](/Botge/science/) section.
