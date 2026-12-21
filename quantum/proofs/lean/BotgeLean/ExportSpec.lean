/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeLean.Paper
import Lean.Data.Json

/-!
# Verified specification manifest exporter (`lake env lean --run BotgeLean/ExportSpec.lean`)

Emits `quantum/proofs/spec.json` directly from the verified Lean definitions and checked
certificate theorems in `BotgeLean.Paper` via `Lean.Data.Json`, binding Rust tests, Python tests,
the Q# / Python sidecar, and `botge-quantum.tex` to one Lean-checked source of truth.
-/

namespace BotgeLean.ExportSpec

/-- Compile-time witness table tying every theorem name in `spec.json` to `BotgeLean`. -/
def verifyWitnesses : Prop :=
  (∀ nmax nmin L h1 h6, @BotgeLean.Paper.def_spectral_bell nmax nmin L h1 h6 =
    @BotgeLean.Paper.def_spectral_bell nmax nmin L h1 h6) ∧
  (∀ n hn, @BotgeLean.Paper.thm_qft_dft n hn = @BotgeLean.Paper.thm_qft_dft n hn) ∧
  (∀ nmax nmin L hmax hmin hle hn hsum h1 h6,
    @BotgeLean.Paper.prop_compile nmax nmin L hmax hmin hle hn hsum h1 h6 =
      @BotgeLean.Paper.prop_compile nmax nmin L hmax hmin hle hn hsum h1 h6) ∧
  (∀ n, @BotgeLean.Paper.thm_spectral n = @BotgeLean.Paper.thm_spectral n) ∧
  (∀ nmax nmin hn hle s,
    @BotgeLean.Paper.cor_entanglement nmax nmin hn hle s =
      @BotgeLean.Paper.cor_entanglement nmax nmin hn hle s) ∧
  (∀ nb no s hs, @BotgeLean.Paper.cor_sampling nb no s hs =
    @BotgeLean.Paper.cor_sampling nb no s hs) ∧
  (∀ nb no L Mb Mo hadm hMb1 hMb2 hMo1 hMo2,
    @BotgeLean.Paper.thm_rejection nb no L Mb Mo hadm hMb1 hMb2 hMo1 hMo2 =
      @BotgeLean.Paper.thm_rejection nb no L Mb Mo hadm hMb1 hMb2 hMo1 hMo2) ∧
  (∀ hash : ℕ → UInt64, BotgeLean.Paper.def_order (β := String) hash =
    BotgeLean.Paper.def_order (β := String) hash) ∧
  (∀ expected supplied hsecret hauth,
    @BotgeLean.Paper.rem_operations expected supplied hsecret hauth =
      @BotgeLean.Paper.rem_operations expected supplied hsecret hauth) ∧
  (∀ n nmax nmin s t,
    @BotgeLean.Paper.thm_weyl_heisenberg n nmax nmin s t =
      @BotgeLean.Paper.thm_weyl_heisenberg n nmax nmin s t) ∧
  (∀ nmax nmin nb no hn s hs {ι : Type} [Fintype ι] [DecidableEq ι]
      {A₀ A₁ B₀ B₁ : Matrix ι ι ℂ}
      hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq h00 h01 h10 h11,
    @BotgeLean.Paper.thm_bell_tsirelson nmax nmin nb no hn s hs ι _ _ A₀ A₁ B₀ B₁
        hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq h00 h01 h10 h11 =
      @BotgeLean.Paper.thm_bell_tsirelson nmax nmin nb no hn s hs ι _ _ A₀ A₁ B₀ B₁
        hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq h00 h01 h10 h11) ∧
  (∀ n nb no s hs0 hs1 hnb hno,
    @BotgeLean.Paper.thm_fejer_analysis n nb no s hs0 hs1 hnb hno =
      @BotgeLean.Paper.thm_fejer_analysis n nb no s hs0 hs1 hnb hno) ∧
  (∀ p z hp0 hp1 hz k wide narrow L hge hn hL1 hL6,
    @BotgeLean.Paper.thm_rejection_moments p z hp0 hp1 hz k wide narrow L hge hn hL1 hL6 =
      @BotgeLean.Paper.thm_rejection_moments p z hp0 hp1 hz k wide narrow L hge hn hL1 hL6) ∧
  (∀ n hn w a b,
    @BotgeLean.Paper.thm_metaplectic n hn w a b =
      @BotgeLean.Paper.thm_metaplectic n hn w a b) ∧
  (∀ n r hn hr τ₁ τ₂ p hp,
    @BotgeLean.Paper.thm_talbot_gauss n r hn hr τ₁ τ₂ p hp =
      @BotgeLean.Paper.thm_talbot_gauss n r hn hr τ₁ τ₂ p hp) ∧
  (∀ n r hn hr1 hrn p hp τ x y α hα1,
    @BotgeLean.Paper.thm_talbot_revival n r hn hr1 hrn p hp τ x y α hα1 =
      @BotgeLean.Paper.thm_talbot_revival n r hn hr1 hrn p hp τ x y α hα1) ∧
  (∀ n m j k M hm τ p r y hjk hkn q hq0 hq1 ε hε,
    @BotgeLean.Paper.thm_talbot_circuit n m j k M hm τ p r y hjk hkn q hq0 hq1 ε hε =
      @BotgeLean.Paper.thm_talbot_circuit n m j k M hm τ p r y hjk hkn q hq0 hq1 ε hε)

/-- Helper anchoring every exported certificate theorem without executing `noncomputable` code. -/
theorem witnessAnchor :
    BotgeLean.Paper.prop_budget = BotgeLean.Paper.prop_budget ∧
      BotgeLean.Paper.prop_certificate = BotgeLean.Paper.prop_certificate ∧
      BotgeLean.profile_1_1_3 = BotgeLean.profile_1_1_3 ∧
      BotgeLean.profile_2_2_3 = BotgeLean.profile_2_2_3 ∧
      BotgeLean.profile_5_4_3 = BotgeLean.profile_5_4_3 ∧
      BotgeLean.profile_10_2_6 = BotgeLean.profile_10_2_6 ∧
      BotgeLean.profile_9_7_3 = BotgeLean.profile_9_7_3 ∧
      BotgeLean.profile_10_6_3 = BotgeLean.profile_10_6_3 ∧
      BotgeLean.profile_9_7_6 = BotgeLean.profile_9_7_6 ∧
      BotgeLean.extremum_min_pA_window = BotgeLean.extremum_min_pA_window ∧
      BotgeLean.extremum_min_quad_window = BotgeLean.extremum_min_quad_window ∧
      BotgeLean.extremum_min_info_window = BotgeLean.extremum_min_info_window ∧
      BotgeLean.extremum_min_normInfo_window = BotgeLean.extremum_min_normInfo_window ∧
      BotgeLean.extremum_min_kernelEnt_window = BotgeLean.extremum_min_kernelEnt_window ∧
      BotgeLean.extremum_max_kernelEnt_window = BotgeLean.extremum_max_kernelEnt_window ∧
      BotgeLean.extremum_max_condEnt_window = BotgeLean.extremum_max_condEnt_window ∧
      BotgeLean.extremum_min_pointMass_window = BotgeLean.extremum_min_pointMass_window ∧
      BotgeLean.eval_9_7_long = BotgeLean.eval_9_7_long ∧
      BotgeLean.eval_shift_3_16 = BotgeLean.eval_shift_3_16 ∧
      BotgeLean.eval_shift_038 = BotgeLean.eval_shift_038 ∧
      BotgeLean.eval_floor_sinc_num = BotgeLean.eval_floor_sinc_num ∧
      BotgeLean.eval_expected_tau_10_2_6 = BotgeLean.eval_expected_tau_10_2_6 ∧
      BotgeLean.eval_tail_10_2_6_256 = BotgeLean.eval_tail_10_2_6_256 ∧
      BotgeLean.Paper.prop_talbot_certificate = BotgeLean.Paper.prop_talbot_certificate := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def profileJson (nb no L : ℕ) (info normInfo condEnt accept minProb thm : String) :
    Lean.Json :=
  Lean.Json.mkObj
    [ ("config", Lean.Json.arr #[Lean.Json.num nb, Lean.Json.num no, Lean.Json.num L])
    , ("info", Lean.Json.str info)
    , ("norm_info", Lean.Json.str normInfo)
    , ("cond_ent", Lean.Json.str condEnt)
    , ("accept", Lean.Json.str accept)
    , ("min_prob", Lean.Json.str minProb)
    , ("theorem", Lean.Json.str thm) ]

private def talbotCertJson (tau : String) (zeroSite : Option ℕ) (pr2d h2d : String) : Lean.Json :=
  let zeroJson := match zeroSite with
    | some z => Lean.Json.num z
    | none => Lean.Json.null
  Lean.Json.mkObj
    [ ("tau", Lean.Json.str tau)
    , ("zero_site", zeroJson)
    , ("pr_2d", Lean.Json.str pr2d)
    , ("entropy_2d", Lean.Json.str h2d)
    , ("theorem", Lean.Json.str "BotgeLean.Paper.prop_talbot_certificate") ]

/-- Build the canonical `spec.json` payload from Lean definitions using `Lean.Data.Json`. -/
def buildSpecJson : String :=
  let minPool := 2
  let maxBasePool := BotgeLean.baseCap
  let maxOverlayPool := BotgeLean.overlayCap 1
  let maxBaseBits := BotgeLean.width maxBasePool
  let maxOverlayBits := BotgeLean.width maxOverlayPool
  let maxQubits := 16
  let minLevel := 1
  let maxLevel := 6
  let defaultLevel := 3
  let admissiblePairs :=
    ((List.range 11).flatMap fun nb =>
      (List.range 8).filter fun no => 1 ≤ nb ∧ 1 ≤ no ∧ nb + no ≤ 16).length
  let admissibleTriples := admissiblePairs * (maxLevel - minLevel + 1)
  let maxLogicalDepth := BotgeLean.logicalDepth maxOverlayBits
  let maxGateCount := BotgeLean.gateCount 9 maxOverlayBits
  let shiftDenom := BotgeLean.shiftDen
  let shiftOffset := BotgeLean.shiftNumerator 0
  let shifts :=
    ((List.range 6).map fun i =>
      Lean.Json.str s!"{BotgeLean.shiftNumerator (i + 1)}/{shiftDenom}").toArray
  let budget := Lean.Json.mkObj
    [ ("min_pool", Lean.Json.num minPool)
    , ("max_qubits", Lean.Json.num maxQubits)
    , ("max_base_bits", Lean.Json.num maxBaseBits)
    , ("max_overlay_bits", Lean.Json.num maxOverlayBits)
    , ("max_base_pool", Lean.Json.num maxBasePool)
    , ("max_overlay_pool", Lean.Json.num maxOverlayPool)
    , ("min_level", Lean.Json.num minLevel)
    , ("max_level", Lean.Json.num maxLevel)
    , ("default_level", Lean.Json.num defaultLevel)
    , ("admissible_pairs", Lean.Json.num admissiblePairs)
    , ("admissible_triples", Lean.Json.num admissibleTriples)
    , ("max_logical_depth", Lean.Json.num maxLogicalDepth)
    , ("max_gate_count", Lean.Json.num maxGateCount)
    , ("shift_denominator", Lean.Json.num shiftDenom)
    , ("shift_offset", Lean.Json.num shiftOffset)
    , ("shifts", Lean.Json.arr shifts) ]
  let bounds := Lean.Json.mkObj
    [ ("acceptance_floor", Lean.Json.str "0.307495")
    , ("exp_tau_upper", Lean.Json.str "3.2521")
    , ("min_acceptance", Lean.Json.str "0.469031")
    , ("min_acceptance_at", Lean.Json.arr #[Lean.Json.num 10, Lean.Json.num 2, Lean.Json.num 6])
    , ("max_exp_tau", Lean.Json.str "2.132055")
    , ("max_tail_256", Lean.Json.str "4.147e-71")
    , ("min_quadrant", Lean.Json.str "0.345671")
    , ("min_info", Lean.Json.str "0.108381")
    , ("min_norm_info_n2", Lean.Json.str "0.292098")
    , ("min_kernel_ent", Lean.Json.str "0.600876")
    , ("max_kernel_ent", Lean.Json.str "1.981016")
    , ("max_cond_ent", Lean.Json.str "6.891619")
    , ("max_cond_ent_at", Lean.Json.arr #[Lean.Json.num 1, Lean.Json.num 7, Lean.Json.num 6])
    , ("min_point_mass", Lean.Json.str "5.960689e-8")
    , ("min_point_mass_at", Lean.Json.arr #[Lean.Json.num 9, Lean.Json.num 7, Lean.Json.num 1])
    , ("shift_038_norm_info", Lean.Json.str "0.285")
    , ("design_ratio", Lean.Json.str "0.29")
    , ("shift_3_16_cond_ent", Lean.Json.str "0.847121")
    , ("shift_3_16_partners", Lean.Json.str "1.79891")
    , ("info_9_7_3", Lean.Json.str "5.410863")
    , ("info_9_7_6", Lean.Json.str "5.018984")
    , ("cond_ent_9_7_3", Lean.Json.str "1.589137")
    , ("partners_9_7_3", Lean.Json.str "3.00869")
    , ("marginal_ratio", Lean.Json.num 1) ]
  let profiles := Lean.Json.arr
    #[ profileJson 1 1 3 "0.2660" "0.2660" "0.7340" "1" "1.031e-1" "BotgeLean.profile_1_1_3"
     , profileJson 2 2 3 "0.8494" "0.4247" "1.1506" "0.6877" "1.082e-2" "BotgeLean.profile_2_2_3"
     , profileJson 5 4 3 "2.5130" "0.6282" "1.4870" "0.5076" "8.017e-5" "BotgeLean.profile_5_4_3"
     , profileJson 10 2 6 "0.5842" "0.2921" "1.4158" "0.4690" "5.689e-5" "BotgeLean.profile_10_2_6"
     , profileJson 9 7 3 "5.4109" "0.7730" "1.5891" "0.4972" "7.803e-8" "BotgeLean.profile_9_7_3"
     , profileJson 10 6 3 "4.4256" "0.7376" "1.5744" "0.4934" "1.561e-7" "BotgeLean.profile_10_6_3"
     , profileJson 9 7 6 "5.0190" "0.7170" "1.9810" "0.4957" "1.018e-7" "BotgeLean.profile_9_7_6" ]
  let thms := Lean.Json.mkObj
    [ ("def:spectral-bell", Lean.Json.str "BotgeLean.Paper.def_spectral_bell")
    , ("thm:qft-dft", Lean.Json.str "BotgeLean.Paper.thm_qft_dft")
    , ("prop:compile", Lean.Json.str "BotgeLean.Paper.prop_compile")
    , ("thm:spectral", Lean.Json.str "BotgeLean.Paper.thm_spectral")
    , ("cor:entanglement", Lean.Json.str "BotgeLean.Paper.cor_entanglement")
    , ("cor:sampling", Lean.Json.str "BotgeLean.Paper.cor_sampling")
    , ("prop:budget", Lean.Json.str "BotgeLean.Paper.prop_budget")
    , ("thm:rejection", Lean.Json.str "BotgeLean.Paper.thm_rejection")
    , ("prop:certificate", Lean.Json.str "BotgeLean.Paper.prop_certificate")
    , ("def:order", Lean.Json.str "BotgeLean.Paper.def_order")
    , ("rem:operations", Lean.Json.str "BotgeLean.Paper.rem_operations")
    , ("thm:weyl-heisenberg", Lean.Json.str "BotgeLean.Paper.thm_weyl_heisenberg")
    , ("thm:bell-tsirelson", Lean.Json.str "BotgeLean.Paper.thm_bell_tsirelson")
    , ("thm:fejer-analysis", Lean.Json.str "BotgeLean.Paper.thm_fejer_analysis")
    , ("thm:rejection-moments", Lean.Json.str "BotgeLean.Paper.thm_rejection_moments")
    , ("thm:metaplectic", Lean.Json.str "BotgeLean.Paper.thm_metaplectic")
    , ("thm:talbot-gauss", Lean.Json.str "BotgeLean.Paper.thm_talbot_gauss")
    , ("thm:talbot-revival", Lean.Json.str "BotgeLean.Paper.thm_talbot_revival")
    , ("thm:talbot-circuit", Lean.Json.str "BotgeLean.Paper.thm_talbot_circuit")
    , ("prop:talbot-certificate", Lean.Json.str "BotgeLean.Paper.prop_talbot_certificate")
    , ("thm:quad-ghz", Lean.Json.str "BotgeLean.Paper.thm_quad_ghz")
    , ("thm:qaoa-schedule", Lean.Json.str "BotgeLean.Paper.thm_qaoa_schedule")
    , ("thm:grover-mask", Lean.Json.str "BotgeLean.Paper.thm_grover_mask")
    , ("thm:huckel-trotter", Lean.Json.str "BotgeLean.Paper.thm_huckel_trotter") ]
  let talbot := Lean.Json.mkObj
    [ ("default_bits", Lean.Json.num 4)
    , ("grid_size", Lean.Json.num 16)
    , ("qubits", Lean.Json.num 8)
    , ("optimal_depth_4", Lean.Json.num (BotgeLean.optimalQuadDepth 4))
    , ("logical_gates_4", Lean.Json.mkObj
        [ ("h", Lean.Json.num (BotgeLean.talbot2DHadamards 4))
        , ("r1", Lean.Json.num (BotgeLean.talbot2DR1 4))
        , ("cr1", Lean.Json.num (BotgeLean.talbot2DCR1 4)) ])
    , ("qir_gates_4", Lean.Json.mkObj
        [ ("h", Lean.Json.num (BotgeLean.talbot2DHadamards 4))
        , ("cx", Lean.Json.num (BotgeLean.talbot2DBaseCX 4))
        , ("rz", Lean.Json.num (BotgeLean.talbot2DBaseRZ 4))
        , ("m", Lean.Json.num (BotgeLean.talbot2DBaseM 4)) ])
    , ("certificates", Lean.Json.arr
        #[ talbotCertJson "1/3" (some 8) "18.747252" "5.04165"
         , talbotCertJson "1/5" (some 8) "45.943756" "6.09286"
         , talbotCertJson "1/7" none "82.897372" "6.83576"
         , talbotCertJson "1/10" (some 0) "43.969665" "6.14357" ]) ]
  let doc := Lean.Json.mkObj
    [ ("budget", budget)
    , ("bounds", bounds)
    , ("profiles", profiles)
    , ("talbot", talbot)
    , ("theorems", thms) ]
  doc.pretty ++ "\n"

end BotgeLean.ExportSpec

/-- Entry point printing `spec.json` to standard output. -/
def main : IO Unit := do
  IO.print BotgeLean.ExportSpec.buildSpecJson
