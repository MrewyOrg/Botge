/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeAnalysis2Lean.Paper

/-!
# Deterministic JSON theorem-index exporter

Prints `analysis2/proofs/spec.json` directly from the theorem-to-label manifest. Contains zero
numerical certificates or runtime parameters.
-/

/-- Canonical JSON theorem-index manifest for `BotgeAnalysis2Lean`. -/
def specJson : String :=
  "{\n" ++
  "  \"schema_version\": 1,\n" ++
  "  \"required_theorems\": [\n" ++
  "    \"BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_closed_range_hodge\",\n" ++
  "    \"BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_compactness_fredholm_resolvent\",\n" ++
  "    \"BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_mixed_hodge_well_posed\",\n" ++
  "    \"BotgeAnalysis2Lean.Core.thm_hodge_dirac_self_adjoint\",\n" ++
  "    \"BotgeAnalysis2Lean.Core.thm_hodge_dirac_spectral_functional_calculus\",\n" ++
  "    \"BotgeAnalysis2Lean.Core.quasi_optimal_mixed_error\",\n" ++
  "    \"BotgeAnalysis2Lean.Core.thm_feec_convergence_and_spectral\",\n" ++
  "    \"BotgeAnalysis2Lean.Discrete.FiniteCochainComplex.thm_discrete_hodge_helmholtz\",\n" ++
  "    \"BotgeAnalysis2Lean.Discrete.thm_discrete_invariance_and_euler_poincare\",\n" ++
  "    \"BotgeAnalysis2Lean.Discrete.thm_discrete_torus_hodge_spectrum\",\n" ++
  "    \"BotgeAnalysis2Lean.Flat.thm_flat_exterior_bochner\",\n" ++
  "    \"BotgeAnalysis2Lean.Flat.thm_sobolev_embedding_rellich_multiplier\",\n" ++
  "    \"BotgeAnalysis2Lean.Flat.thm_flat_hodge_dirac_cohomology\",\n" ++
  "    \"BotgeAnalysis2Lean.Flat.smoothHodge_decomp\",\n" ++
  "    \"BotgeAnalysis2Lean.Flat.flatDirac_spectral_functional_calculus\",\n" ++
  "    \"BotgeAnalysis2Lean.Flat.thm_rescaled_dft_bridge\",\n" ++
  "    \"BotgeAnalysis2Lean.Curved.thm_rough_curved_hodge_dirac\",\n" ++
  "    \"BotgeAnalysis2Lean.Curved.thm_lipschitz_garding_gaffney_spectrum\",\n" ++
  "    \"BotgeAnalysis2Lean.Curved.thm_curved_feec_fourier_galerkin\",\n" ++
  "    \"BotgeAnalysis2Lean.Curved.thm_smooth_curved_hodge\",\n" ++
  "    \"BotgeAnalysis2Lean.Kahler.thm_flat_dolbeault_hodge\",\n" ++
  "    \"BotgeAnalysis2Lean.Kahler.thm_flat_hard_lefschetz\",\n" ++
  "    \"BotgeAnalysis2Lean.Kahler.thm_curved_kahler_identities\",\n" ++
  "    \"BotgeAnalysis2Lean.Kahler.thm_curved_kahler_hodge\",\n" ++
  "    \"BotgeAnalysis2Lean.Kahler.thm_curved_hodge_riemann\",\n" ++
  "    \"BotgeAnalysis2Lean.Frontiers.thm_curved_bochner_rigidity\",\n" ++
  "    \"BotgeAnalysis2Lean.Frontiers.thm_heat_mckean_singer\",\n" ++
  "    \"BotgeAnalysis2Lean.Frontiers.thm_witten_twisted_hodge\",\n" ++
  "    \"BotgeAnalysis2Lean.Frontiers.thm_akm_kato_dirac\"\n" ++
  "  ],\n" ++
  "  \"theorems\": [\n" ++
  "    {\"tex\": \"thm:hilbert-complex-closed\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_closed_range_hodge\"},\n" ++
  "    {\"tex\": \"thm:hilbert-complex-compact\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_compactness_fredholm_resolvent\"},\n" ++
  "    {\"tex\": \"thm:mixed-hodge\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_mixed_hodge_well_posed\"},\n" ++
  "    {\"tex\": \"thm:hodge-dirac-selfadjoint\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Core.thm_hodge_dirac_self_adjoint\"},\n" ++
  "    {\"tex\": \"thm:hodge-dirac-spectral\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Core.thm_hodge_dirac_spectral_functional_calculus\"},\n" ++
  "    {\"tex\": \"thm:feec-convergence\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Core.quasi_optimal_mixed_error\"},\n" ++
  "    {\"tex\": \"thm:feec-convergence\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Core.thm_feec_convergence_and_spectral\"},\n" ++
  "    {\"tex\": \"thm:discrete-hodge\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Discrete.FiniteCochainComplex.thm_discrete_hodge_helmholtz\"},\n" ++
  "    {\"tex\": \"thm:discrete-invariance-euler\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Discrete.thm_discrete_invariance_and_euler_poincare\"},\n" ++
  "    {\"tex\": \"thm:discrete-torus\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Discrete.thm_discrete_torus_hodge_spectrum\"},\n" ++
  "    {\"tex\": \"thm:flat-exterior-bochner\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Flat.thm_flat_exterior_bochner\"},\n" ++
  "    {\"tex\": \"thm:sobolev-embedding-rellich-multiplier\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Flat.thm_sobolev_embedding_rellich_multiplier\"},\n" ++
  "    {\"tex\": \"thm:flat-hodge-dirac-cohomology\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Flat.thm_flat_hodge_dirac_cohomology\"},\n" ++
  "    {\"tex\": \"thm:flat-hodge-dirac-cohomology\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Flat.smoothHodge_decomp\"},\n" ++
  "    {\"tex\": \"thm:flat-hodge-dirac-cohomology\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Flat.flatDirac_spectral_functional_calculus\"},\n" ++
  "    {\"tex\": \"thm:rescaled-dft-bridge\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Flat.thm_rescaled_dft_bridge\"},\n" ++
  "    {\"tex\": \"thm:rough-curved-hodge-dirac\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Curved.thm_rough_curved_hodge_dirac\"},\n" ++
  "    {\"tex\": \"thm:lipschitz-garding-gaffney-spectrum\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Curved.thm_lipschitz_garding_gaffney_spectrum\"},\n" ++
  "    {\"tex\": \"thm:curved-feec-fourier-galerkin\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Curved.thm_curved_feec_fourier_galerkin\"},\n" ++
  "    {\"tex\": \"thm:smooth-curved-hodge\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Curved.thm_smooth_curved_hodge\"},\n" ++
  "    {\"tex\": \"thm:flat-dolbeault-hodge\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Kahler.thm_flat_dolbeault_hodge\"},\n" ++
  "    {\"tex\": \"thm:flat-hard-lefschetz\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Kahler.thm_flat_hard_lefschetz\"},\n" ++
  "    {\"tex\": \"thm:curved-kahler-identities\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Kahler.thm_curved_kahler_identities\"},\n" ++
  "    {\"tex\": \"thm:curved-kahler-hodge\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Kahler.thm_curved_kahler_hodge\"},\n" ++
  "    {\"tex\": \"thm:curved-hodge-riemann\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Kahler.thm_curved_hodge_riemann\"},\n" ++
  "    {\"tex\": \"thm:curved-bochner-rigidity\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Frontiers.thm_curved_bochner_rigidity\"},\n" ++
  "    {\"tex\": \"thm:heat-mckean-singer\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Frontiers.thm_heat_mckean_singer\"},\n" ++
  "    {\"tex\": \"thm:witten-twisted-hodge\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Frontiers.thm_witten_twisted_hodge\"},\n" ++
  "    {\"tex\": \"thm:akm-kato-dirac\", \"lean\": " ++
    "\"BotgeAnalysis2Lean.Frontiers.thm_akm_kato_dirac\"}\n" ++
  "  ]\n" ++
  "}\n"

/-- Entrypoint writing the JSON theorem-index manifest to stdout. -/
def main : IO Unit :=
  IO.print specJson
