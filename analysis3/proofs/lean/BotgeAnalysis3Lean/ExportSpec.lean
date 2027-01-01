/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeAnalysis3Lean.Paper

/-!
# Deterministic JSON theorem-index exporter

Prints `analysis3/proofs/spec.json` directly from the theorem-to-label manifest. Contains zero
numerical certificates or runtime parameters.
-/

/-- Canonical JSON theorem-index manifest for `BotgeAnalysis3Lean`. -/
def specJson : String :=
  "{\n" ++
  "  \"schema_version\": 1,\n" ++
  "  \"required_theorems\": [\n" ++
  "    \"BotgeAnalysis3Lean.Core.thm_marcinkiewicz_interpolation\",\n" ++
  "    \"BotgeAnalysis3Lean.Core.thm_young_minkowski_khintchine\",\n" ++
  "    \"BotgeAnalysis3Lean.Core.thm_hardy_littlewood_maximal\",\n" ++
  "    \"BotgeAnalysis3Lean.Core.thm_calderon_zygmund\",\n" ++
  "    \"BotgeAnalysis3Lean.Core.thm_calderon_mellin_duality_pinching\",\n" ++
  "    \"BotgeAnalysis3Lean.LittlewoodPaley.thm_periodic_distributions_poisson\",\n" ++
  "    \"BotgeAnalysis3Lean.LittlewoodPaley.thm_dyadic_partition_bernstein\",\n" ++
  "    \"BotgeAnalysis3Lean.LittlewoodPaley.thm_mihlin_hormander_torus\",\n" ++
  "    \"BotgeAnalysis3Lean.LittlewoodPaley.cor_riesz_transforms\",\n" ++
  "    \"BotgeAnalysis3Lean.LittlewoodPaley.thm_littlewood_paley_square_function\",\n" ++
  "    \"BotgeAnalysis3Lean.Besov.thm_besov_banach_invariance\",\n" ++
  "    \"BotgeAnalysis3Lean.Besov.thm_besov_embeddings_compactness\",\n" ++
  "    \"BotgeAnalysis3Lean.Besov.thm_holder_zygmund_besov\",\n" ++
  "    \"BotgeAnalysis3Lean.Besov.thm_besov_duality\",\n" ++
  "    \"BotgeAnalysis3Lean.TriebelLizorkin.thm_fefferman_stein_maximal\",\n" ++
  "    \"BotgeAnalysis3Lean.TriebelLizorkin.thm_triebel_lizorkin_core\",\n" ++
  "    \"BotgeAnalysis3Lean.TriebelLizorkin.thm_triebel_lizorkin_identifications\",\n" ++
  "    \"BotgeAnalysis3Lean.Paradifferential.thm_bony_decomposition_paraproduct\",\n" ++
  "    \"BotgeAnalysis3Lean.Paradifferential.thm_bony_paralinearization\",\n" ++
  "    \"BotgeAnalysis3Lean.Paradifferential.thm_paradifferential_calculus\",\n" ++
  "    \"BotgeAnalysis3Lean.Paradifferential.thm_paralinear_elliptic_regularity\",\n" ++
  "    \"BotgeAnalysis3Lean.Paradifferential.thm_tl_paradifferential\",\n" ++
  "    \"BotgeAnalysis3Lean.Frontiers.thm_matrix_paradifferential_systems\",\n" ++
  "    \"BotgeAnalysis3Lean.Frontiers.thm_garding_coercivity\",\n" ++
  "    \"BotgeAnalysis3Lean.Frontiers.thm_paracontrolled_anderson\",\n" ++
  "    \"BotgeAnalysis3Lean.Frontiers.thm_parabolic_transport_pde\"\n" ++
  "  ],\n" ++
  "  \"theorems\": [\n" ++
  "    {\"tex\": \"thm:book-marcinkiewicz\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Core.thm_marcinkiewicz_interpolation\"},\n" ++
  "    {\"tex\": \"thm:book-young-minkowski-khintchine\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Core.thm_young_minkowski_khintchine\"},\n" ++
  "    {\"tex\": \"thm:book-hardy-littlewood\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Core.thm_hardy_littlewood_maximal\"},\n" ++
  "    {\"tex\": \"thm:book-calderon-zygmund\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Core.thm_calderon_zygmund\"},\n" ++
  "    {\"tex\": \"thm:book-calderon-mellin\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Core.thm_calderon_mellin_duality_pinching\"},\n" ++
  "    {\"tex\": \"thm:book-distributions-poisson\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.LittlewoodPaley.thm_periodic_distributions_poisson\"},\n" ++
  "    {\"tex\": \"thm:book-dyadic-bernstein\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.LittlewoodPaley.thm_dyadic_partition_bernstein\"},\n" ++
  "    {\"tex\": \"thm:book-mihlin-hormander\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.LittlewoodPaley.thm_mihlin_hormander_torus\"},\n" ++
  "    {\"tex\": \"cor:riesz-transforms\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.LittlewoodPaley.cor_riesz_transforms\"},\n" ++
  "    {\"tex\": \"thm:book-square-function\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.LittlewoodPaley.thm_littlewood_paley_square_function\"},\n" ++
  "    {\"tex\": \"thm:book-besov-core\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Besov.thm_besov_banach_invariance\"},\n" ++
  "    {\"tex\": \"thm:book-besov-embeddings\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Besov.thm_besov_embeddings_compactness\"},\n" ++
  "    {\"tex\": \"thm:book-holder-zygmund\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Besov.thm_holder_zygmund_besov\"},\n" ++
  "    {\"tex\": \"thm:book-besov-duality\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Besov.thm_besov_duality\"},\n" ++
  "    {\"tex\": \"thm:book-fefferman-stein\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.TriebelLizorkin.thm_fefferman_stein_maximal\"},\n" ++
  "    {\"tex\": \"thm:book-triebel-lizorkin-core\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.TriebelLizorkin.thm_triebel_lizorkin_core\"},\n" ++
  "    {\"tex\": \"thm:book-scale-identifications\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.TriebelLizorkin.thm_triebel_lizorkin_identifications\"},\n" ++
  "    {\"tex\": \"thm:book-bony-paraproduct\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Paradifferential.thm_bony_decomposition_paraproduct\"},\n" ++
  "    {\"tex\": \"thm:book-paralinearization\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Paradifferential.thm_bony_paralinearization\"},\n" ++
  "    {\"tex\": \"thm:book-paradifferential-calculus\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Paradifferential.thm_paradifferential_calculus\"},\n" ++
  "    {\"tex\": \"thm:book-elliptic-regularity\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Paradifferential.thm_paralinear_elliptic_regularity\"},\n" ++
  "    {\"tex\": \"thm:book-tl-paradifferential\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Paradifferential.thm_tl_paradifferential\"},\n" ++
  "    {\"tex\": \"thm:book-matrix-systems\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Frontiers.thm_matrix_paradifferential_systems\"},\n" ++
  "    {\"tex\": \"thm:book-garding-coercivity\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Frontiers.thm_garding_coercivity\"},\n" ++
  "    {\"tex\": \"thm:book-paracontrolled-anderson\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Frontiers.thm_paracontrolled_anderson\"},\n" ++
  "    {\"tex\": \"thm:book-parabolic-transport\", \"lean\": " ++
    "\"BotgeAnalysis3Lean.Frontiers.thm_parabolic_transport_pde\"}\n" ++
  "  ]\n" ++
  "}\n"

/-- Entrypoint writing the JSON theorem-index manifest to stdout. -/
def main : IO Unit :=
  IO.print specJson
