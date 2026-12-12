/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeAnalysisLean.Paper
import Lean.Data.Json

/-!
# Deterministic JSON Specification Exporter

Emits `analysis/proofs/spec.json` directly from the Lean definitions and verified
`CertBounds.evaluatedRows` table so Python symbolic verification, Rust validation, and LaTeX
tables stay single-sourced.
-/

open BotgeAnalysisLean

private def evalRowToJson (r : EvalRow) : Lean.Json :=
  Lean.Json.mkObj
    [ ("n", Lean.Json.num r.n)
    , ("t", Lean.Json.num r.t)
    , ("omega_num", Lean.Json.num r.omegaNum)
    , ("omega_den", Lean.Json.num r.omegaDen)
    , ("kappa_lo_1e6", Lean.Json.num r.kappaLo)
    , ("kappa_hi_1e6", Lean.Json.num r.kappaHi)
    , ("ratio_lo_1e6", Lean.Json.num r.ratioLo)
    , ("ratio_hi_1e6", Lean.Json.num r.ratioHi)
    , ("g_mid_lo_1e6", Lean.Json.num r.gMidLo)
    , ("g_mid_hi_1e6", Lean.Json.num r.gMidHi) ]

private def theoremLabelsJson : Lean.Json :=
  Lean.Json.arr
    #[ Lean.Json.mkObj [("tex", "def:embedding"), ("lean", "BotgeAnalysisLean.Paper.def_embedding")]
     , Lean.Json.mkObj
        [ ("tex", "thm:laplacian-spectrum")
        , ("lean", "BotgeAnalysisLean.Paper.thm_laplacian_spectrum") ]
     , Lean.Json.mkObj
        [("tex", "thm:saddle-split"), ("lean", "BotgeAnalysisLean.Paper.thm_saddle_split")]
     , Lean.Json.mkObj
        [("tex", "thm:discrete-mehler"), ("lean", "BotgeAnalysisLean.Paper.thm_discrete_mehler")]
     , Lean.Json.mkObj
        [("tex", "def:gibbs-measure"), ("lean", "BotgeAnalysisLean.Paper.def_gibbs_measure")]
     , Lean.Json.mkObj
        [("tex", "thm:continuum-limit"), ("lean", "BotgeAnalysisLean.Paper.thm_continuum_limit")]
     , Lean.Json.mkObj
        [ ("tex", "thm:reflection-positivity")
        , ("lean", "BotgeAnalysisLean.Paper.thm_reflection_positivity") ]
     , Lean.Json.mkObj
        [("tex", "prop:certificate"), ("lean", "BotgeAnalysisLean.Paper.prop_certificate")] ]

/-- Full machine-checked specification payload serialized to `analysis/proofs/spec.json`. -/
def specJson : Lean.Json :=
  Lean.Json.mkObj
    [ ("schema_version", Lean.Json.num 1)
    , ("domain", Lean.Json.mkObj
        [ ("min_pool_size", Lean.Json.num minPool)
        , ("max_pool_size", Lean.Json.num maxPool)
        , ("min_slices", Lean.Json.num minSlices)
        , ("max_slices", Lean.Json.num maxSlices)
        , ("default_slices", Lean.Json.num defaultSlices)
        , ("max_total_layers", Lean.Json.num maxLayers)
        , ("allowed_horizons", Lean.Json.arr #[1, 2, 3, 4])
        , ("default_horizon", Lean.Json.num 2)
        , ("allowed_frequencies", Lean.Json.arr #[Lean.Json.num ⟨5, 1⟩, 1, 2])
        , ("default_frequency", Lean.Json.num 1)
        , ("field_min", Lean.Json.num (-2))
        , ("field_max", Lean.Json.num 2) ])
    , ("theorems", theoremLabelsJson)
    , ("evaluated_rows", Lean.Json.arr (evaluatedRows.toArray.map evalRowToJson)) ]

/-- Print canonical formatted JSON specification to stdout. -/
def main : IO Unit :=
  IO.println (specJson.pretty 2)
