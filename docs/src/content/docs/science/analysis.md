---
title: Analysis & Path Integrals
description:
  1D harmonic path-integral sampler, SU(3) lattice gauge theory, 2D continuum Yang–Mills, and
  zero-backdoor proofs.
sidebar:
  order: 4
---

The analysis sidecar (`analysis/`, `compose.analysis.yaml`) powers `/path-emote` using an exact 1D
Euclidean harmonic lattice path integral between two non-overlay catalog endpoints, and
`/gauge-emote` for the `SU(3)` lattice gauge tiers (Parts II and III).

## Mathematical model

1. **Alphabetical embedding**: `crates/botge-analysis` filters deduplicated non-overlay emotes,
   orders them by `(lowercase name, id)`, and maps index $i \in [0, M)$ onto $[-2, 2]$, so grid
   neighbors are alphabetical neighbors. Above `1024` emotes the pool keeps a `1024`-emote slice
   that always holds both endpoints: a window centered on them when they are at most `1024` apart,
   otherwise both endpoints plus evenly strided emotes between them.
2. **Symmetric transfer action**: On $N \in [2, 14]$ interior time slices (default $7$) over horizon
   $T \in \{1, 2, 3, 4\}$ (default $2$) with frequency $\omega \in \{0.5, 1.0, 2.0\}$ (default
   $1.0$) and spacing $a = T/(N + 1)$, the discrete action decomposes cleanly into the classical
   saddle $\phi_{\mathrm{cl}} = A_N^{-1} b_N$ plus centered Gaussian fluctuations with Mehler
   Green's covariance $G_N = A_N^{-1}$.
3. **Cholesky Gaussian bridge**: The sidecar samples $\phi = \phi_{\mathrm{cl}} + L_N^{-\top} z$ ($z
   \sim \mathcal{N}(0, I_N)$), folds each interior coordinate back into $[-2, 2]$ with reflecting
   walls (so overshoots mirror instead of piling onto the edge emote), snaps it to the nearest
   catalog index, and evaluates the canonical observable $F[\phi] = \phi(T/2)^2$ alongside the
   Mehler continuum prefactor ratio $D_N / D_\infty$.
4. **Worldline visualization**: `/path-emote` renders a looping animated WebP with a bottom
   slice-progress bar (`animate = true`, default) or a horizontal strip (`animate = false`),
   optionally attaching a dark-mode worldline & continuum convergence diagram ($640 \times 240$ PNG,
   $\le 128\text{ KiB}$).

## Gauge tiers in Botge

- **`/gauge-emote mosaic` (Part II)**: in planar axial gauge the plaquettes of an $L_r \times L_t$
  lattice ($2 \le L_r, L_t \le 6$, at most 30 plaquettes so one composition holds every tile) are
  independent, each with density $\propto \exp((\beta/3)\,\mathrm{Re}\,\mathrm{Tr}\,U)$ against Haar
  measure. The sidecar draws eigenphases from the Weyl density $|\Delta(\theta)|^2
  \exp((\beta/3)\,\mathrm{Re}\,\mathrm{Tr}\,U)$ by exact rejection against the uniform torus (bound
  $27$), conjugates by a Haar frame, and snaps each normalized trace $w \in [-1/2, 1]$ to the whole
  name-ordered catalog through $\pi^{\mathrm{SU}}_M$. The mean plaquette estimates $u_{1,0}(\beta)$
  and the loop of the whole grid has exact expectation $u_{1,0}(\beta)^{L_r L_t}$, both shown
  against the kernel-checked intervals.
- **`/gauge-emote confine` (Part III)**: a deterministic card from the six strong-coupling rows of
  `tab:su3d-evaluated`. Tube tiles fade by the area factor $e^{-\sigma_{\mathrm{sc}} d}$ alone, as
  an illustration: the proved bound on a $d \times 1$ loop also carries a perimeter factor
  $e^{3D(d+1)}$ that exceeds one for every tile. The clustering bound $e \cdot e^{-m_G d}$ is below
  $0.08$ at $d = 1$ for every row, so it appears only in the caption. $\sigma_{\mathrm{sc}}$ and
  $m_G$ are lower bounds, not the string tension or a glueball mass. Part III certifies only $\beta
  \le 1/400$, where links are almost Haar-random, so the card samples nothing and makes no sidecar
  call.

## HTTP contract & bot integration

- `GET /healthz`: unauthenticated `{"status": "ok", "backend": "numpy-cpu"}`.
- Every other route requires a constant-time `Authorization: Bearer <BOTGE_ANALYSIS_SECRET>`,
  checked before the body is read, and the sidecar refuses to start without the secret.
  `BOTGE_SIDECAR_DOCS=1` (or `true`/`yes`) serves `/docs`, `/docs/oauth2-redirect`, and
  `/openapi.json` unauthenticated (disabled by default).
- `POST /v1/path-integral`: accepts `pool_size` (`2..=1024`), `start_index`, `end_index`, `slices`
  (`2..=14`), `horizon` (`1..=4`), `omega` (`0.5 | 1.0 | 2.0`), optional `seed`, and
  `include_diagram`; returns `trajectory`, coordinates, dispersion $\kappa$, `prefactor_ratio`,
  classical & sample actions, discrete & continuum midpoint observables, and optional
  `diagram_png_b64`.
- `POST /v1/wilson`: accepts `pool_size` (`2..=1024`), `width` and `height` (`2..=6`, product at
  most 30), a certified `beta_num`/`beta_den`, and optional `seed`; returns row-major `tiles`, each
  plaquette's eigenphases, normalized trace, and `SU(3)` matrix, the ordered `loop_trace`, and
  `mean_trace`. `MosaicPlan::resolve` checks every matrix is unitary with unit determinant and
  matches its eigenphases, re-projects every trace bit for bit, and recomputes the loop product and
  mean before rendering.
- `crates/botge-analysis` enforces a 3-second deadline, at most 4 in-flight requests, and a 256 KiB
  response cap, with no retries and **zero classical fallback**: if `BOTGE_ANALYSIS_URL` is offline,
  rejects input, or returns an invalid trajectory, `/path-emote` deletes the placeholder reply and
  explains the failure ephemerally. `Plan::resolve` recomputes every deterministic field (boundary
  coordinates, spacing, dispersion, classical saddle, prefactor ratio, both actions, both
  observables) from its closed form and re-projects each sampled slice before it renders anything.

## Formal proofs & checks

The formal specification ([Dark PDF](/Botge/papers/botge-analysis.pdf) ·
[Light PDF](/Botge/papers/botge-analysis-light.pdf) ·
[botge-analysis.tex](https://github.com/MrewyOrg/Botge/blob/main/analysis/docs/botge-analysis.tex))
unifies four tiers built atop shared Lean foundations (`Embedding.lean` for affine grid projections,
`TransferOperator.lean` for exponential-Gram and `SeparableKernel` reflection positivity, and
`FixedInterval.lean` for $2^{-80}$ `decide +kernel` enclosures): Part I (the 1D harmonic Euclidean
path integral above, extended with folded Gibbs pushforward and 1D Neumann cosine Poisson duality,
exact Gaussian MGF and lattice Schwinger–Dyson IBP identities, global $\mathcal{O}(a^2)$ convergence
rates and directional biases, even-$N$ midpoint mirror symmetry, multi-slice Osterwalder–Schrader
reflection positivity with Feynman–Kac iterated kernels and periodic thermal circle trace,
Cauchy–Schwarz effective-mass monotonicity, $T_{a,\omega}$ lattice Hermite diagonalization, and
multi-step spectral gap invariance), Part II (2D $\mathrm{SU}(3)$ Wilson lattice gauge theory on
$L_r, L_t \in [2, 6]$ with $\mathbb{Z}_3$ center $\zeta^3 = 1$, Steiner deltoid, Weyl integration
and characters, Bars–Creutz series, Migdal torus/sphere expansions, continuum $\mathrm{YM}_2$
Casimir scaling and Cartan-torus Gaussian bridge, and Osterwalder–Schrader reflection positivity),
Part III ($D$-dimensional $\mathrm{SU}(3)$ strong-coupling theory for $D \ge 2$, proving non-Abelian
3-cube Bianchi identities, volume-uniform Elitzur and center vanishing, $D$-dim OS reflection
positivity and spatial transfer trace, abstract Kotecký–Preiss polymer expansion via Penrose trees,
Klarner lattice-animal and girth bounds, Wilson/Polyakov area laws with string-tension lower bound
$\sigma_{\mathrm{sc}}(D, \beta) > 0$, exponential clustering of the inverse-Boltzmann plaquette
correlator at rate at least $m_G(D, \beta) > 0$, weak-coupling $D=2$/Abelian/Cartan bridges, and six
$D \in \{3, 4\}$ strong-coupling certificates), and Part IV (2D continuum $\mathrm{SU}(3)$ integral
geometry linked to Part II by the $t = 6\tau$ torus bridge: strict heat-kernel positivity and
semigroup flow, $\mathbb{Z}_3$-graded pair-of-pants sewing and handle gluing, triple-Bernoulli
Witten moduli volumes and parabolic Jeffrey–Kirwan wall crossing, exact $\mathrm{SU}(3)$ Weingarten
calculus and Makeenko–Migdal loop equations including the negative interior-lobe Limaçon loop,
algebraic cofactor HCIZ integration, 2D $A_2$ Poisson instanton duality on $S^2$ and $T^2$, and nine
signed $2^{-80}$ certificates). The HTTP sidecar implements Part I and the Part II mosaic sampler,
while Parts III and IV are formal specification only (with `/gauge-emote confine` drawing Part III's
certified rows). The strong-coupling results are classical (Osterwalder–Seiler, 1978); the
contribution is their kernel-checked formalization. All of it holds at fixed lattice spacing in $D
\ge 3$ and says nothing about four-dimensional continuum Yang–Mills theory or its mass gap.

The companion explanatory monograph ([Dark PDF](/Botge/papers/botge-analysis-book.pdf) ·
[Light PDF](/Botge/papers/botge-analysis-book-light.pdf) ·
[botge-analysis-book.tex](https://github.com/MrewyOrg/Botge/blob/main/analysis/docs/botge-analysis-book.tex))
provides geometric and physical intuition, custom diagrams, worked low-dimensional examples, and
self-contained proofs faithful to `BotgeAnalysisLean`.

- **Lean 4 + Mathlib (`analysis/proofs/lean/`)**: zero-backdoor formalization mapping all 35 `.tex`
  labels (8 Part I, 10 Part II, 8 Part III, 9 Part IV) in `BotgeAnalysisLean.Paper`, with
  precomputed $2^{-80}$ witness/data modules (`SU3CertData.lean`, `SU3DCertData.lean`,
  `SU3IVCertData.lean`). Rechecked per module by `leanchecker`, audited in a single pass by memoized
  `audit_axioms --write-owned` at `trustLevel = 0` (`propext`, `Classical.choice`, `Quot.sound`),
  checked for `owned.txt` and `export.ndjson` theorem completeness, and verified by 5-kernel
  `--paranoid` replay (`leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, `nanoda_bin`;
  pass `--skip-nanoda` to omit `nanoda_bin`).
- **Specification export (`analysis/proofs/spec.json`)**: generated by
  `BotgeAnalysisLean/ExportSpec.lean`, embedded in `crates/botge-analysis` via `include_str!` for
  Miri parity, and cross-checked by `analysis_tex.py` across Part I's 7 evaluated rows, Part II's 9
  couplings, Part III's 6 $D \in \{3, 4\}$ strong-coupling rows, and Part IV's 9 signed rows.
- **SymPy, Z3 & 50-digit mpmath (`analysis/proofs/symbolic/`)**: symbolic saddle split, Mehler
  prefactor/Green's inverse, $\mathrm{SU}(3)$ irreps/deltoid/Pieri/Abelian Bianchi/Cartan Laplacian,
  Weingarten/Makeenko–Migdal/HCIZ Schur/Vandermonde checks, Z3 domain bounds, and 50-digit continuum
  convergence, Hermite transfer spectrum, Cartan-torus factorization, $A_2$ Poisson instanton
  duality, and Parts III–IV certified tables.

```sh
uv sync --locked --group dev --group proofs --extra analysis
(cd analysis/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs analysis
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs analysis --paranoid
```
