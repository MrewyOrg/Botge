/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeAnalysisLean.Paper
import BotgeAnalysisLean.PaperPartIV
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

private def su3EvalRowToJson (r : SU3EvalRow) : Lean.Json :=
  Lean.Json.mkObj
    [ ("beta_num", Lean.Json.num r.betaNum)
    , ("beta_den", Lean.Json.num r.betaDen)
    , ("plaq_z_lo_1e6", Lean.Json.num r.plaqZLo)
    , ("plaq_z_hi_1e6", Lean.Json.num r.plaqZHi)
    , ("fund_ratio_lo_1e6", Lean.Json.num r.fundRatioLo)
    , ("fund_ratio_hi_1e6", Lean.Json.num r.fundRatioHi)
    , ("fund_tension_lo_1e6", Lean.Json.num r.fundTensionLo)
    , ("fund_tension_hi_1e6", Lean.Json.num r.fundTensionHi)
    , ("adj_ratio_lo_1e6", Lean.Json.num r.adjRatioLo)
    , ("adj_ratio_hi_1e6", Lean.Json.num r.adjRatioHi)
    , ("adj_tension_lo_1e6", Lean.Json.num r.adjTensionLo)
    , ("adj_tension_hi_1e6", Lean.Json.num r.adjTensionHi)
    , ("torus_ratio_4x4_lo_1e6", Lean.Json.num r.torusRatio4x4Lo)
    , ("torus_ratio_4x4_hi_1e6", Lean.Json.num r.torusRatio4x4Hi) ]

private def su3dEvalRowToJson (r : SU3DEvalRow) : Lean.Json :=
  Lean.Json.mkObj
    [ ("dim", Lean.Json.num r.dim)
    , ("beta_num", Lean.Json.num r.betaNum)
    , ("beta_den", Lean.Json.num r.betaDen)
    , ("plaq_z_lo_1e6", Lean.Json.num r.plaqZLo)
    , ("plaq_z_hi_1e6", Lean.Json.num r.plaqZHi)
    , ("eta_lo_1e6", Lean.Json.num r.etaLo)
    , ("eta_hi_1e6", Lean.Json.num r.etaHi)
    , ("sigma_lb_lo_1e6", Lean.Json.num r.sigmaLBlo)
    , ("sigma_lb_hi_1e6", Lean.Json.num r.sigmaLBhi)
    , ("mass_gap_lb_lo_1e6", Lean.Json.num r.massGapLBlo)
    , ("mass_gap_lb_hi_1e6", Lean.Json.num r.massGapLBhi) ]

private def su3ivEvalRowToJson (r : SU3IVEvalRow) : Lean.Json :=
  Lean.Json.mkObj
    [ ("row_id", Lean.Json.num r.rowId)
    , ("kind", Lean.Json.str r.kind)
    , ("val_lo_1e6", Lean.Json.num r.valLo)
    , ("val_hi_1e6", Lean.Json.num r.valHi) ]

private def su3CouplingToJson (c : ℕ × ℕ) : Lean.Json :=
  Lean.Json.mkObj
    [ ("beta_num", Lean.Json.num c.1)
    , ("beta_den", Lean.Json.num c.2) ]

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
        [("tex", "prop:certificate"), ("lean", "BotgeAnalysisLean.Paper.prop_certificate")]
     , Lean.Json.mkObj
        [("tex", "def:su3-embedding"), ("lean", "BotgeAnalysisLean.Paper.def_su3_embedding")]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-gauge-invariance")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_gauge_invariance") ]
     , Lean.Json.mkObj
        [("tex", "thm:su3-deltoid"), ("lean", "BotgeAnalysisLean.Paper.thm_su3_deltoid")]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-bessel-fourier")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_bessel_fourier") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-weyl-characters")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_weyl_characters") ]
     , Lean.Json.mkObj
        [("tex", "thm:su3-weyl-bessel"), ("lean", "BotgeAnalysisLean.Paper.thm_su3_weyl_bessel")]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-migdal-torus")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_migdal_torus") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-continuum-limit")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_continuum_limit") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-reflection-positivity")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_reflection_positivity") ]
     , Lean.Json.mkObj
        [ ("tex", "prop:su3-certificate")
        , ("lean", "BotgeAnalysisLean.Paper.prop_su3_certificate") ]
     , Lean.Json.mkObj
        [ ("tex", "def:su3d-lattice")
        , ("lean", "BotgeAnalysisLean.Paper.def_su3d_lattice") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3d-elitzur-center")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3d_elitzur_center") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3d-os-reflection")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3d_os_reflection") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:kotecky-preiss")
        , ("lean", "BotgeAnalysisLean.Paper.thm_kotecky_preiss") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3d-polymer-convergence")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3d_polymer_convergence") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3d-area-law")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3d_area_law") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3d-glueball-gap")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3d_glueball_gap") ]
     , Lean.Json.mkObj
        [ ("tex", "prop:su3d-certificate")
        , ("lean", "BotgeAnalysisLean.Paper.prop_su3d_certificate") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-heat-kernel")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_heat_kernel") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-genus-holonomy")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_genus_holonomy") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-witten-volumes")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_witten_volumes") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-parabolic-chambers")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_parabolic_chambers") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-weingarten")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_weingarten") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-makeenko-migdal")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_makeenko_migdal") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-hciz")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_hciz") ]
     , Lean.Json.mkObj
        [ ("tex", "thm:su3-poisson-instanton")
        , ("lean", "BotgeAnalysisLean.Paper.thm_su3_poisson_instanton") ]
     , Lean.Json.mkObj
        [ ("tex", "prop:su3iv-certificate")
        , ("lean", "BotgeAnalysisLean.Paper.prop_su3iv_certificate") ] ]

private def su3DomainJson : Lean.Json :=
  Lean.Json.mkObj
    [ ("min_pool_size", Lean.Json.num minPool)
    , ("max_pool_size", Lean.Json.num maxPool)
    , ("min_width", Lean.Json.num su3MinWidth)
    , ("max_width", Lean.Json.num su3MaxWidth)
    , ("default_width", Lean.Json.num su3DefaultWidth)
    , ("min_height", Lean.Json.num su3MinHeight)
    , ("max_height", Lean.Json.num su3MaxHeight)
    , ("default_height", Lean.Json.num su3DefaultHeight)
    , ("max_plaquettes", Lean.Json.num su3MaxPlaquettes)
    , ("allowed_couplings", Lean.Json.arr (su3AllowedCouplings.toArray.map su3CouplingToJson))
    , ("default_coupling", su3CouplingToJson (su3DefaultCouplingNum, su3DefaultCouplingDen))
    , ("trace_min", Lean.Json.num ⟨-5, 1⟩)
    , ("trace_max", Lean.Json.num 1) ]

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
    , ("evaluated_rows", Lean.Json.arr (evaluatedRows.toArray.map evalRowToJson))
    , ("su3_domain", su3DomainJson)
    , ("su3_evaluated_rows", Lean.Json.arr (su3EvaluatedRows.toArray.map su3EvalRowToJson))
    , ("su3d_evaluated_rows",
        Lean.Json.arr (su3dEvaluatedRows.toArray.map su3dEvalRowToJson))
    , ("su3iv_evaluated_rows",
        Lean.Json.arr (su3ivEvaluatedRows.toArray.map su3ivEvalRowToJson)) ]

/-- Print canonical formatted JSON specification to stdout. -/
def main : IO Unit :=
  IO.println (specJson.pretty 2)
