# Analysis guidance

These rules add to the [root guidance](../AGENTS.md); the
[analysis guide](../docs/src/content/docs/science/analysis.md) owns setup and
`botge-dev proofs analysis`, and the [Lean audit](../.agents/references/lean/AUDIT.md) records
linter settings, `--paranoid` multi-kernel verification, and benchmarks.

- `analysis/docs/botge-analysis.tex` is the specification; change proofs and code to match it.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms --write-owned` reports only `propext`,
  `Classical.choice`, and `Quot.sound`; per-module `leanchecker` and 5-kernel `--paranoid` replay
  validate all 35 `.tex` theorems; `BotgeAnalysisLean/ExportSpec.lean` exports
  `analysis/proofs/spec.json` byte-for-byte. Reuse Mathlib lemmas instead of re-proving them.
- Scope covers four formally verified Euclidean path-integral tiers sharing `Embedding.lean`,
  `TransferOperator.lean`, and `FixedInterval.lean`:
  - Part I (runtime + proofs): 1D harmonic Euclidean path integral with symmetric transfer-kernel
    action $S_N(\phi_1, \dots, \phi_N; x_a, x_b)$, closed-form hyperbolic saddle, exact
    Mehler/Green's operators with even-$N$ diagonal mirror symmetry, Gaussian source MGF and lattice
    Schwinger--Dyson IBP (`Gibbs.lean`), global $\mathcal{O}(a^2)$ convergence rates & directional
    biases (`HarmonicRates.lean`), Cholesky Gaussian bridge sampling, folded Gibbs pushforward & 1D
    Neumann cosine Poisson duality (`HarmonicWallPoisson.lean`), canonical midpoint observable
    $F[\phi] = \phi(T/2)^2$, multi-slice Osterwalder--Schrader reflection positivity with
    Feynman--Kac kernel, periodic thermal circle trace, Cauchy--Schwarz effective-mass monotonicity,
    and lattice Hermite spectrum for $T_{a,\omega}$ (`HarmonicHermite.lean`,
    `HarmonicThermalTrace.lean`), and kernel-checked $2^{-80}$ ($10^{-6}$) certificates.
  - Part II (proofs + `/gauge-emote mosaic` sampler): 2D $\mathrm{SU}(3)$ Wilson lattice gauge
    theory on $L_r, L_t \in \{2,\dots,6\}$ with exact couplings $\beta \in \{1/2, 1, 2, 3, 4, 6, 9,
    12, 18\}$, covering gauge and $\mathbb{Z}_3$ ($\zeta^3 = 1$) center invariance, the Steiner
    deltoid trace domain, modified Bessel Jacobi--Anger Fourier series, Weyl character
    orthonormality and Pieri fusion, Bars--Creutz Bessel-determinant expansions, genus-1 torus
    Migdal expansion ($\chi(T^2) = 0$) and genus-0 sphere comparison, strong/weak Casimir scaling
    limits and Cartan-torus Gaussian bridge, multi-slice Osterwalder--Schrader reflection
    positivity, and kernel-checked $2^{-80}$ ($10^{-6}$) certificates (reserving $R$ strictly for
    Polyakov separation).
  - Part III (proofs; `/gauge-emote confine` draws its certificates): $D$-dimensional ($D \ge 2$,
    $2+1$D and $3+1$D) $\mathrm{SU}(3)$ Wilson lattice gauge theory, covering non-Abelian 3-cube
    lattice Bianchi identities, volume-uniform Elitzur and $\mathbb{Z}_3$ center-vanishing bounds,
    $D$-dim Osterwalder--Schrader reflection positivity and spatial transfer trace, abstract
    Kotecký–Preiss polymer expansion and Penrose tree bound, Klarner lattice-animal and 6-plaquette
    / 4-plaquette slab-girth bounds, strong-coupling Wilson-loop and Polyakov-correlator area laws
    (string-tension lower bound $\sigma_{\mathrm{sc}}(D,\beta)$), inverse-Boltzmann plaquette
    correlator decay (rate lower bound $m_G(D,\beta)$; not a transfer spectral gap), weak-coupling
    $D=2$ / Abelian Bianchi / Cartan-Laplacian bridges, and 6 kernel-checked $2^{-80}$ ($10^{-6}$)
    strong-coupling certificates in $D \in \{3, 4\}$.
  - Part IV (formal specification only): 2D continuum $\mathrm{SU}(3)$ Yang--Mills integral geometry
    linked to Part II by the $t = 6\tau$ torus bridge, covering strict heat-kernel positivity and
    semigroup flow (`SU3HeatKernel.lean`), $\mathbb{Z}_3$-graded pair-of-pants sewing and handle
    gluing (`SU3GenusHolonomy.lean`), triple-Bernoulli Witten moduli volumes
    (`SU3BernoulliVolumes.lean`), parabolic Jeffrey--Kirwan wall crossing
    (`SU3ParabolicChambers.lean`), exact $\mathrm{SU}(3)$ Weingarten calculus
    (`SU3Weingarten.lean`), Makeenko--Migdal loop equations (`SU3MakeenkoMigdal.lean`,
    `SU3LoopObservables.lean`), algebraic cofactor HCIZ integration (`SU3PolyIrrep.lean`,
    `SU3HCIZ.lean`), 2D $A_2$ Poisson instanton duality on $S^2$ and $T^2$ (`SU3A2Poisson.lean`,
    `SU3PoissonInstanton.lean`, `SU3TorusPoisson.lean`), and 9 signed kernel-checked $2^{-80}$
    ($10^{-6}$) certificates (`SU3IVCertData.lean`, `SU3IVCertBounds.lean`).
- Lean: set the license header through `[leanOptions]` in `lakefile.toml`, keep `defaultTargets`
  library-only (`['BotgeAnalysisLean']`), write lint options with an unquoted `weak.` prefix, and
  regenerate imports with `#min_imports` after edits.
- Symbolic proofs & Miri: avoid calling `sp.expand` on unsimplified rational `LUsolve` outputs
  (substitute/cancel first so `verify_analysis_symbolic.py` stays sub-second); embed `spec.json` via
  `include_str!` in Rust tests so Miri isolation does no host file I/O.
- The sidecar stays CPU-only and free to run (see the
  [cost policy](../docs/src/content/docs/hosting/production-contracts.md#cost-policy)).
