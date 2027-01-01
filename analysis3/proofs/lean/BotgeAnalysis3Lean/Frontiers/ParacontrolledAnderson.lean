/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.ParacontrolledAndersonCore
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Paracontrolled Parabolic/Elliptic Anderson Equation on `𝕋ⁿ`

Completes **Theorem 5.3** (`thm:book-paracontrolled-anderson`):

* `AndersonSpace n α := C_*^{α'}(𝕋ⁿ) × C_*^{β'}(𝕋ⁿ)` with `ε = (3α - 2)/10`, `α' = α - ε`,
  `β' = 2α - 2ε` for `2/3 < α < 1`.
* Bundled contraction kernel `andersonKernelCLM` with mass decay `O(m^{-ε} (‖Ξ‖ + ‖Ξ‖²))` and
  local Lipschitz dependence on the enhanced driver `Ξ = (ξ, ξ₂)`.
* `thm_paracontrolled_anderson`: combines the GIP commutator estimate (`besovNorm_gipComm_le`),
  Banach fixed-point existence & uniqueness for `(m² - Δ) u = u · ξ + f` for `m ≥ m₀(Ξ)`,
  exact PDE identity via `resOp_right_inv`, local Lipschitz continuous dependence on `(Ξ, f)`,
  and classical consistency for smooth noise `ξ ∈ C^∞(𝕋ⁿ)`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 4. Bundled paracontrolled contraction operator -/

/-- Paracontrolled solution space `C_*^{α'}(𝕋ⁿ) × C_*^{β'}(𝕋ⁿ)`. -/
abbrev AndersonSpace (n : ℕ) (α : ℝ) : Type :=
  BesovSpace n (gipAlpha' α) ∞ ∞ × BesovSpace n (gipBeta' α) ∞ ∞

private theorem anderson_gipSummable {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    (Ξ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m) {u : PeriodicDist n}
    (hu : MemBesov (gipAlpha' α) ∞ ∞ u) :
    GipSummable u (resOp m hm Ξ.xi) Ξ.xi := by
  obtain ⟨Cr, _, hres_bd⟩ := besovNorm_resOp_le n
  have hXm : MemBesov α ∞ ∞ (resOp m hm Ξ.xi) := by
    have h := hres_bd (s := α - 2) (δ := 0) hm le_rfl (by norm_num) le_top le_top Ξ.xi
    rw [show (α - 2) + 2 - 0 = α by ring] at h
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top Ξ.xiMem)
  exact gipSummable_of_besov
    (by unfold gipAlpha' gipEps; linarith) (by unfold gipAlpha' gipEps; linarith)
    (by linarith) (by unfold gipAlpha' gipEps; linarith) hu hXm Ξ.xiMem

private theorem anderson_resSummable_sharp {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α)
    (Ξ : EnhancedDriver n α) {uSharp : PeriodicDist n} (hs : MemBesov (gipBeta' α) ∞ ∞ uSharp) :
    ResonantSummable uSharp Ξ.xi :=
  resonantSummable_of_pos (s := α - 2) (t := gipBeta' α) (by unfold gipBeta' gipEps; linarith)
    (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞) le_top le_top le_top (by simp) hs Ξ.xiMem

private theorem anderson_resSummable_xi2 {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α)
    (Ξ : EnhancedDriver n α) {u : PeriodicDist n} (hu : MemBesov (gipAlpha' α) ∞ ∞ u) :
    ResonantSummable u Ξ.xi2 :=
  resonantSummable_of_pos (s := 2 * α - 2) (t := gipAlpha' α)
    (by unfold gipAlpha' gipEps; linarith)
    (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞) le_top le_top le_top (by simp) hu Ξ.xi2Mem

private theorem anderson_resDiff_mem {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    {xi₁ xi₂ : PeriodicDist n} (hxi₁ : MemBesov (α - 2) ∞ ∞ xi₁) (hxi₂ : MemBesov (α - 2) ∞ ∞ xi₂)
    (m : ℝ) (hm : 1 ≤ m) :
    MemBesov (gipEps α) ∞ ∞ (resonantRem (resOp m hm xi₁ - resOp 1 le_rfl xi₁) xi₂) := by
  set ε := gipEps α
  have hε0 : 0 < ε := by dsimp [ε, gipEps]; linarith
  have hε_lt : ε < 1 / 10 := by dsimp [ε, gipEps]; linarith
  obtain ⟨Cr, _, hres_bd⟩ := besovNorm_resOp_le n
  have hX1 : MemBesov α ∞ ∞ (resOp 1 le_rfl xi₁) := by
    have h := hres_bd (s := α - 2) (δ := 0) le_rfl le_rfl (by norm_num) le_top le_top xi₁
    rw [show (α - 2) + 2 - 0 = α by ring] at h
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hxi₁)
  have hRmX1 : MemBesov (2 - α + ε) ∞ ∞ (resOp m hm (resOp 1 le_rfl xi₁)) := by
    have h := hres_bd (s := α) (δ := 2 * α - ε) hm (by linarith) (by linarith)
      le_top le_top (resOp 1 le_rfl xi₁)
    rw [show α + 2 - (2 * α - ε) = 2 - α + ε by ring] at h
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX1)
  have hdiff : MemBesov (2 - α + ε) ∞ ∞ (resOp m hm xi₁ - resOp 1 le_rfl xi₁) := by
    rw [resOp_sub_one_eq m hm xi₁]
    rw [MemBesov, besovNorm_smul _ le_top]
    exact ENNReal.mul_lt_top (by simp) hRmX1
  have hr := besovNorm_resonantRem_le (n := n) (s := 2 - α + ε) (t := α - 2)
    (by linarith) (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
    le_top le_top le_top le_top le_top le_top (by simp) (by simp) xi₂
    (resOp m hm xi₁ - resOp 1 le_rfl xi₁)
  rw [resonantRem_comm, show (2 - α + ε) + (α - 2) = ε by ring] at hr
  exact hr.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top (by
      unfold remainderSeqConst besovBandedConst
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) hxi₂) hdiff)

private theorem anderson_resSummable_rdiff {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    (Ξ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m) {u : PeriodicDist n}
    (hu : MemBesov (gipAlpha' α) ∞ ∞ u) :
    ResonantSummable u (resonantRem (resOp m hm Ξ.xi - resOp 1 le_rfl Ξ.xi) Ξ.xi) :=
  resonantSummable_of_pos (s := gipEps α) (t := gipAlpha' α)
    (by unfold gipAlpha' gipEps; linarith)
    (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
    le_top le_top le_top (by simp) hu (anderson_resDiff_mem hα0 hα1 Ξ.xiMem Ξ.xiMem m hm)

theorem andersonRemDist_add {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    (Ξ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m)
    (x y : AndersonSpace n α) :
    andersonRemDist Ξ m hm (x + y).1.toDist (x + y).2.toDist =
      andersonRemDist Ξ m hm x.1.toDist x.2.toDist +
      andersonRemDist Ξ m hm y.1.toDist y.2.toDist := by
  unfold andersonRemDist; dsimp only [Prod.fst_add, Prod.snd_add, BesovSpace.add_toDist]
  have hr1 := anderson_resSummable_sharp hα0 Ξ x.2.mem
  have hr2 := anderson_resSummable_sharp hα0 Ξ y.2.mem
  have hg1 := anderson_gipSummable hα0 hα1 Ξ m hm x.1.mem
  have hg2 := anderson_gipSummable hα0 hα1 Ξ m hm y.1.mem
  have hg12 := anderson_gipSummable hα0 hα1 Ξ m hm (x.1 + y.1).mem
  have hx1 := anderson_resSummable_xi2 hα0 Ξ x.1.mem
  have hx2 := anderson_resSummable_xi2 hα0 Ξ y.1.mem
  have hd1 := anderson_resSummable_rdiff hα0 hα1 Ξ m hm x.1.mem
  have hd2 := anderson_resSummable_rdiff hα0 hα1 Ξ m hm y.1.mem
  rw [map_add (paraproduct (n := n)), LinearMap.add_apply, map_add (resOp m hm),
    LinearMap.add_apply,
    map_add (paraproduct Ξ.xi), map_add (resOp m hm),
    resonantRem_add_left hr1 hr2, map_add (resOp m hm),
    gipComm_add_left hg1 hg2 hg12, map_add (resOp m hm),
    bonyMul_add_left hx1 hx2, map_add (resOp m hm),
    bonyMul_add_left hd1 hd2, map_add (resOp m hm)]
  abel

theorem andersonRemDist_smul {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    (Ξ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m) (c : ℂ) (x : AndersonSpace n α) :
    andersonRemDist Ξ m hm (c • x).1.toDist (c • x).2.toDist =
      c • andersonRemDist Ξ m hm x.1.toDist x.2.toDist := by
  unfold andersonRemDist; dsimp only [Prod.smul_fst, Prod.smul_snd, BesovSpace.smul_toDist]
  have hr := anderson_resSummable_sharp hα0 Ξ x.2.mem
  have hg := anderson_gipSummable hα0 hα1 Ξ m hm x.1.mem
  have hcg := anderson_gipSummable hα0 hα1 Ξ m hm (c • x.1).mem
  have hx := anderson_resSummable_xi2 hα0 Ξ x.1.mem
  have hd := anderson_resSummable_rdiff hα0 hα1 Ξ m hm x.1.mem
  rw [map_smul (paraproduct (n := n)), LinearMap.smul_apply, map_smul (resOp m hm),
    LinearMap.smul_apply, ← smul_sub,
    map_smul (paraproduct Ξ.xi), map_smul (resOp m hm),
    resonantRem_smul_left c hr, map_smul (resOp m hm),
    gipComm_smul_left c hg hcg, map_smul (resOp m hm),
    bonyMul_smul_left c hx, map_smul (resOp m hm),
    bonyMul_smul_left c hd, map_smul (resOp m hm)]
  simp only [smul_add]

/-- Bundled linear contraction kernel `K_{Ξ, m} : AndersonSpace n α →L[ℂ] AndersonSpace n α`. -/
def andersonKernelCLM {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    (Ξ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m) :
    AndersonSpace n α →L[ℂ] AndersonSpace n α :=
  let hRem := (besovNorm_andersonRem_le n hα0 hα1).choose
  let hRem_spec := (besovNorm_andersonRem_le n hα0 hα1).choose_spec
  let hPar := (besovNorm_paraproduct_holder_le n (s := gipAlpha' α) (t := gipAlpha' α)
    (by unfold gipAlpha' gipEps; linarith)).choose
  let hPar_spec := (besovNorm_paraproduct_holder_le n (s := gipAlpha' α) (t := gipAlpha' α)
    (by unfold gipAlpha' gipEps; linarith)).choose_spec
  let hRes := (besovNorm_resOp_le n).choose
  let hRes_spec := (besovNorm_resOp_le n).choose_spec
  let hlt : gipAlpha' α < gipBeta' α := by unfold gipAlpha' gipBeta' gipEps; linarith
  let C_rem : ℝ := hRem * m ^ (-gipEps α) * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2)
  let C_par : ℝ := hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|) * m ^ (-gipEps α)) * Ξ.driverNorm
  let C_emb : ℝ := (besovScaleConst (gipBeta' α) (gipAlpha' α)).toReal
  let remLM : AndersonSpace n α →ₗ[ℂ] BesovSpace n (gipBeta' α) ∞ ∞ :=
    { toFun := fun x => ⟨andersonRemDist Ξ m hm x.1.toDist x.2.toDist, by
        have h := hRem_spec.2 m hm Ξ.xi Ξ.xi2 x.1.toDist x.2.toDist
        refine h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
        refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩
        · exact ENNReal.mul_lt_top Ξ.xiMem (ENNReal.add_lt_top.mpr ⟨x.1.mem, x.2.mem⟩)
        · exact ENNReal.mul_lt_top Ξ.xi2Mem x.1.mem
        · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top Ξ.xiMem Ξ.xiMem) x.1.mem⟩
      map_add' := fun x y => BesovSpace.ext (andersonRemDist_add hα0 hα1 Ξ m hm x y)
      map_smul' := fun c x => BesovSpace.ext (andersonRemDist_smul hα0 hα1 Ξ m hm c x) }
  let rem_bd : ∀ x : AndersonSpace n α, ‖remLM x‖ ≤ C_rem * ‖x‖ := fun x => by
    have h := hRem_spec.2 m hm Ξ.xi Ξ.xi2 x.1.toDist x.2.toDist
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩
      · exact ENNReal.mul_ne_top Ξ.xiMem.ne (ENNReal.add_ne_top.mpr ⟨x.1.mem.ne, x.2.mem.ne⟩)
      · exact ENNReal.mul_ne_top Ξ.xi2Mem.ne x.1.mem.ne
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top Ξ.xiMem.ne Ξ.xiMem.ne) x.1.mem.ne)) h
    have hxi_le : ‖(⟨Ξ.xi, Ξ.xiMem⟩ : BesovSpace n (α - 2) ∞ ∞)‖ ≤ Ξ.driverNorm :=
      le_max_left _ _
    have hxi2_le : ‖(⟨Ξ.xi2, Ξ.xi2Mem⟩ : BesovSpace n (2 * α - 2) ∞ ∞)‖ ≤ Ξ.driverNorm :=
      le_max_right _ _
    have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
    have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hRem_spec.1.le
      (Real.rpow_nonneg hm0.le _))] at htr
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top Ξ.xiMem.ne (ENNReal.add_ne_top.mpr ⟨x.1.mem.ne, x.2.mem.ne⟩),
         ENNReal.mul_ne_top Ξ.xi2Mem.ne x.1.mem.ne⟩)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top Ξ.xiMem.ne Ξ.xiMem.ne) x.1.mem.ne),
      ENNReal.toReal_add
        (ENNReal.mul_ne_top Ξ.xiMem.ne (ENNReal.add_ne_top.mpr ⟨x.1.mem.ne, x.2.mem.ne⟩))
        (ENNReal.mul_ne_top Ξ.xi2Mem.ne x.1.mem.ne),
      ENNReal.toReal_mul, ENNReal.toReal_add x.1.mem.ne x.2.mem.ne,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at htr
    change (besovNorm (gipBeta' α) ∞ ∞ _).toReal ≤ C_rem * ‖x‖
    refine htr.trans ?_; dsimp only [C_rem]
    have hd0 := Ξ.driverNorm_nonneg
    have hnn : 0 ≤ hRem * m ^ (-gipEps α) := mul_nonneg hRem_spec.1.le (Real.rpow_nonneg hm0.le _)
    have hbr : (besovNorm (α - 2) ∞ ∞ Ξ.xi).toReal * (‖x.1‖ + ‖x.2‖) +
        (besovNorm (2 * α - 2) ∞ ∞ Ξ.xi2).toReal * ‖x.1‖ +
        (besovNorm (α - 2) ∞ ∞ Ξ.xi).toReal * (besovNorm (α - 2) ∞ ∞ Ξ.xi).toReal * ‖x.1‖ ≤
        (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2) * ‖x‖ := by
      have ha1 : (besovNorm (α - 2) ∞ ∞ Ξ.xi).toReal ≤ Ξ.driverNorm := hxi_le
      have ha2 : (besovNorm (2 * α - 2) ∞ ∞ Ξ.xi2).toReal ≤ Ξ.driverNorm := hxi2_le
      have hsq : (besovNorm (α - 2) ∞ ∞ Ξ.xi).toReal * (besovNorm (α - 2) ∞ ∞ Ξ.xi).toReal ≤
          Ξ.driverNorm ^ 2 := by rw [sq]; exact mul_le_mul ha1 ha1 ENNReal.toReal_nonneg hd0
      nlinarith [norm_nonneg x.1, norm_nonneg x.2, norm_nonneg x]
    calc _ ≤ hRem * m ^ (-gipEps α) * ((3 * Ξ.driverNorm + Ξ.driverNorm ^ 2) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hbr hnn
      _ = _ := by ring
  let par_mem : ∀ x : AndersonSpace n α,
      MemBesov (gipAlpha' α) ∞ ∞ (paraproduct x.1.toDist (resOp m hm Ξ.xi)) := fun x => by
    have hXm := hRes_spec.2 (s := α - 2) (δ := gipEps α) hm (by unfold gipEps; linarith)
      (by unfold gipEps; linarith) le_top le_top Ξ.xi
    rw [show (α - 2) + 2 - gipEps α = gipAlpha' α by unfold gipAlpha'; ring] at hXm
    have hp := hPar_spec.2 x.1.toDist (resOp m hm Ξ.xi)
    exact hp.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top x.1.mem)
      (hXm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top Ξ.xiMem)))
  LinearMap.mkContinuous
    { toFun := fun x =>
        (⟨paraproduct x.1.toDist (resOp m hm Ξ.xi), par_mem x⟩ +
          besovEmbedS hlt ∞ ∞ ∞ (remLM x), remLM x)
      map_add' := fun x y => Prod.ext
        (BesovSpace.ext (by
          change paraproduct (x.1 + y.1).toDist _ + (remLM (x + y)).toDist =
            (paraproduct x.1.toDist _ + (remLM x).toDist) +
            (paraproduct y.1.toDist _ + (remLM y).toDist)
          rw [BesovSpace.add_toDist, map_add (paraproduct (n := n)), LinearMap.add_apply,
            map_add remLM, BesovSpace.add_toDist]; abel))
        (map_add remLM x y)
      map_smul' := fun c x => Prod.ext
        (BesovSpace.ext (by
          change paraproduct (c • x.1).toDist _ + (remLM (c • x)).toDist =
            c • (paraproduct x.1.toDist _ + (remLM x).toDist)
          rw [BesovSpace.smul_toDist, map_smul (paraproduct (n := n)), LinearMap.smul_apply,
            map_smul remLM, BesovSpace.smul_toDist, smul_add]))
        (map_smul remLM c x) }
    (max (C_par + C_emb * C_rem) C_rem) fun x => by
      have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
      have hr := rem_bd x
      have hp : ‖(⟨paraproduct x.1.toDist (resOp m hm Ξ.xi), par_mem x⟩ :
          BesovSpace n (gipAlpha' α) ∞ ∞)‖ ≤ C_par * ‖x‖ := by
        have hXm := hRes_spec.2 (s := α - 2) (δ := gipEps α) hm (by unfold gipEps; linarith)
          (by unfold gipEps; linarith) le_top le_top Ξ.xi
        rw [show (α - 2) + 2 - gipEps α = gipAlpha' α by unfold gipAlpha'; ring] at hXm
        have hp' := (hPar_spec.2 x.1.toDist (resOp m hm Ξ.xi)).trans
          (mul_le_mul_right hXm _)
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
          ENNReal.ofReal_ne_top x.1.mem.ne) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top Ξ.xiMem.ne))
          hp'
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hPar_spec.1.le,
          ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hRes_spec.1.le
            (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg hm0.le _))] at htr
        change (besovNorm (gipAlpha' α) ∞ ∞ _).toReal ≤ C_par * ‖x‖
        refine htr.trans ?_; dsimp only [C_par]
        have hxi : (besovNorm (α - 2) ∞ ∞ Ξ.xi).toReal ≤ Ξ.driverNorm := le_max_left _ _
        have h1 : (besovNorm (gipAlpha' α) ∞ ∞ x.1.toDist).toReal ≤ ‖x‖ := le_max_left _ _
        have hc : 0 ≤ hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|) * m ^ (-gipEps α)) := by
          have := hPar_spec.1; have := hRes_spec.1; positivity
        calc _ = hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|) * m ^ (-gipEps α)) *
                ((besovNorm (α - 2) ∞ ∞ Ξ.xi).toReal *
                  (besovNorm (gipAlpha' α) ∞ ∞ x.1.toDist).toReal) := by ring
          _ ≤ hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|) * m ^ (-gipEps α)) *
                (Ξ.driverNorm * ‖x‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hxi h1 ENNReal.toReal_nonneg
                Ξ.driverNorm_nonneg) hc
          _ = _ := by ring
      have hemb : ‖besovEmbedS hlt ∞ ∞ ∞ (remLM x)‖ ≤ C_emb * ‖remLM x‖ := by
        have h1 := besovNorm_lt_s hlt ∞ (q₁ := ∞) (q₂ := ∞) le_top le_top (remLM x).toDist
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (remLM x).mem.ne)
          h1
        rwa [ENNReal.toReal_mul] at htr
      have h1 : ‖(⟨paraproduct x.1.toDist (resOp m hm Ξ.xi), par_mem x⟩ +
          besovEmbedS hlt ∞ ∞ ∞ (remLM x))‖ ≤ (C_par + C_emb * C_rem) * ‖x‖ := by
        calc _ ≤ ‖(⟨paraproduct x.1.toDist (resOp m hm Ξ.xi), par_mem x⟩ :
                BesovSpace n (gipAlpha' α) ∞ ∞)‖ + ‖besovEmbedS hlt ∞ ∞ ∞ (remLM x)‖ :=
              norm_add_le _ _
          _ ≤ C_par * ‖x‖ + C_emb * (C_rem * ‖x‖) :=
              add_le_add hp (hemb.trans (mul_le_mul_of_nonneg_left hr ENNReal.toReal_nonneg))
          _ = _ := by ring
      exact max_le
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)))
        (hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)))

/-- Uniform operator-norm bound `‖K_{Ξ, m} x‖ ≤ C_K m^{-ε} (Ξ.driverNorm + Ξ.driverNorm²) ‖x‖`. -/
theorem exists_andersonKernel_bound (n : ℕ) {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ (Ξ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m)
      (x : AndersonSpace n α),
      ‖andersonKernelCLM hα0 hα1 Ξ m hm x‖ ≤
        C_K * m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2) * ‖x‖ := by
  let hRem := (besovNorm_andersonRem_le n hα0 hα1).choose
  let hRem_spec := (besovNorm_andersonRem_le n hα0 hα1).choose_spec
  let hPar := (besovNorm_paraproduct_holder_le n (s := gipAlpha' α) (t := gipAlpha' α)
    (by unfold gipAlpha' gipEps; linarith)).choose
  let hPar_spec := (besovNorm_paraproduct_holder_le n (s := gipAlpha' α) (t := gipAlpha' α)
    (by unfold gipAlpha' gipEps; linarith)).choose_spec
  let hRes := (besovNorm_resOp_le n).choose
  let hRes_spec := (besovNorm_resOp_le n).choose_spec
  set C_emb : ℝ := (besovScaleConst (gipBeta' α) (gipAlpha' α)).toReal
  set C_K : ℝ := hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|)) + (C_emb + 1) * 3 * hRem + 1
  have hCK_pos : 0 < C_K := by
    have := hPar_spec.1; have := hRes_spec.1; have := hRem_spec.1
    have : 0 ≤ C_emb := ENNReal.toReal_nonneg; positivity
  refine ⟨C_K, hCK_pos, fun Ξ m hm x => ?_⟩
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hle := ContinuousLinearMap.le_opNorm (andersonKernelCLM hα0 hα1 Ξ m hm) x
  have hnorm_le : ‖andersonKernelCLM hα0 hα1 Ξ m hm‖ ≤
      max
        (hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|) * m ^ (-gipEps α)) * Ξ.driverNorm +
          C_emb * (hRem * m ^ (-gipEps α) * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2)))
        (hRem * m ^ (-gipEps α) * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2)) := by
    unfold andersonKernelCLM
    refine LinearMap.mkContinuous_norm_le _ ?_ _
    exact le_max_of_le_right (mul_nonneg (mul_nonneg hRem_spec.1.le (Real.rpow_nonneg hm0.le _))
      (by have := Ξ.driverNorm_nonneg; positivity))
  have hd0 := Ξ.driverNorm_nonneg
  have hpow0 : 0 ≤ m ^ (-gipEps α) := Real.rpow_nonneg hm0.le _
  have hbound_max :
      max
        (hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|) * m ^ (-gipEps α)) * Ξ.driverNorm +
          C_emb * (hRem * m ^ (-gipEps α) * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2)))
        (hRem * m ^ (-gipEps α) * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2)) ≤
      C_K * m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2) := by
    have h1 : hRem * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2) ≤
        3 * hRem * (Ξ.driverNorm + Ξ.driverNorm ^ 2) := by
      have := hRem_spec.1; nlinarith [sq_nonneg Ξ.driverNorm]
    have hce0 : 0 ≤ C_emb := ENNReal.toReal_nonneg
    have h2 : C_emb * (hRem * m ^ (-gipEps α) * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2)) ≤
        C_emb * 3 * hRem * m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2) := by
      calc C_emb * (hRem * m ^ (-gipEps α) * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2))
          = C_emb * m ^ (-gipEps α) * (hRem * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2)) := by ring
        _ ≤ C_emb * m ^ (-gipEps α) * (3 * hRem * (Ξ.driverNorm + Ξ.driverNorm ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hce0 hpow0)
        _ = C_emb * 3 * hRem * m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2) := by ring
    have h3 : hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|) * m ^ (-gipEps α)) * Ξ.driverNorm ≤
        hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|)) * m ^ (-gipEps α) *
          (Ξ.driverNorm + Ξ.driverNorm ^ 2) := by
      have hc : 0 ≤ hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|)) * m ^ (-gipEps α) :=
        mul_nonneg (mul_nonneg hPar_spec.1.le (mul_nonneg hRes_spec.1.le
          (Real.rpow_nonneg zero_le_two _))) hpow0
      calc hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|) * m ^ (-gipEps α)) * Ξ.driverNorm
          = hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|)) * m ^ (-gipEps α) * Ξ.driverNorm := by ring
        _ ≤ hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|)) * m ^ (-gipEps α) *
              (Ξ.driverNorm + Ξ.driverNorm ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hc
    have h4 : hRem * m ^ (-gipEps α) * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2) ≤
        3 * hRem * m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2) := by
      calc hRem * m ^ (-gipEps α) * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2)
          = m ^ (-gipEps α) * (hRem * (3 * Ξ.driverNorm + Ξ.driverNorm ^ 2)) := by ring
        _ ≤ m ^ (-gipEps α) * (3 * hRem * (Ξ.driverNorm + Ξ.driverNorm ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hpow0
        _ = 3 * hRem * m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2) := by ring
    have hrem0 : 0 ≤ hRem := hRem_spec.1.le
    have hdm : 0 ≤ m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2) :=
      mul_nonneg hpow0 (add_nonneg hd0 (sq_nonneg _))
    refine max_le ?_ ?_
    · refine (add_le_add h3 h2).trans ?_
      have hcoef : hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|)) + C_emb * 3 * hRem ≤ C_K := by
        dsimp only [C_K]; linarith [mul_nonneg hce0 hrem0]
      calc _ = (hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|)) + C_emb * 3 * hRem) *
              (m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2)) := by ring
        _ ≤ C_K * (m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2)) :=
            mul_le_mul_of_nonneg_right hcoef hdm
        _ = _ := by ring
    · refine h4.trans ?_
      have hcoef : 3 * hRem ≤ C_K := by
        dsimp only [C_K]
        have hp0 : 0 ≤ hPar * (hRes * (2 : ℝ) ^ (|2 - gipEps α|)) :=
          mul_nonneg hPar_spec.1.le (mul_nonneg hRes_spec.1.le (Real.rpow_nonneg zero_le_two _))
        linarith [mul_nonneg hce0 hrem0]
      calc 3 * hRem * m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2)
          = (3 * hRem) * (m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2)) := by ring
        _ ≤ C_K * (m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2)) :=
            mul_le_mul_of_nonneg_right hcoef hdm
        _ = _ := by ring
  exact hle.trans (mul_le_mul_of_nonneg_right (hnorm_le.trans hbound_max) (norm_nonneg x))

private theorem anderson_resOp_sub_one_mem {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    (m : ℝ) (hm : 1 ≤ m) {a : PeriodicDist n} (ha : MemBesov (α - 2) ∞ ∞ a) :
    MemBesov (2 - α + gipEps α) ∞ ∞ (resOp m hm a - resOp 1 le_rfl a) := by
  obtain ⟨_, _, hres_bd⟩ := besovNorm_resOp_le n
  rw [resOp_sub_one_eq m hm, MemBesov, besovNorm_smul _ le_top]
  have h1 := hres_bd (s := α - 2) (δ := 0) le_rfl le_rfl (by norm_num) le_top le_top a
  rw [show (α - 2) + 2 - 0 = α by ring] at h1
  have h2 := hres_bd (s := α) (δ := 2 * α - gipEps α) hm
    (by unfold gipEps; linarith) (by unfold gipEps; linarith) le_top le_top (resOp 1 le_rfl a)
  rw [show α + 2 - (2 * α - gipEps α) = 2 - α + gipEps α by ring] at h2
  exact ENNReal.mul_lt_top (by simp) (h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha))))

private theorem anderson_gip_split {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    (Ξ₁ Ξ₂ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m) {u : PeriodicDist n}
    (hu : MemBesov (gipAlpha' α) ∞ ∞ u) :
    gipComm u (resOp m hm Ξ₁.xi) Ξ₁.xi - gipComm u (resOp m hm Ξ₂.xi) Ξ₂.xi =
      gipComm u (resOp m hm (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi +
      gipComm u (resOp m hm Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi) := by
  have hα'0 : 0 < gipAlpha' α := by unfold gipAlpha' gipEps; linarith
  have hα'1 : gipAlpha' α < 1 := by unfold gipAlpha' gipEps; linarith
  have hbc : α + (α - 2) < 0 := by linarith
  have hsum : 0 < gipAlpha' α + α + (α - 2) := by unfold gipAlpha' gipEps; linarith
  have hxi_diff : MemBesov (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi) := by
    change besovNorm (α - 2) ∞ ∞ (Ξ₁.xi + -Ξ₂.xi) < ⊤
    refine (besovNorm_add_le (α - 2) le_top le_top Ξ₁.xi (-Ξ₂.xi)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨Ξ₁.xiMem, ?_⟩)
    rw [besovNorm_neg]; exact Ξ₂.xiMem
  obtain ⟨_, _, hres_bd⟩ := besovNorm_resOp_le n
  have hRm : ∀ {a : PeriodicDist n}, MemBesov (α - 2) ∞ ∞ a → MemBesov α ∞ ∞ (resOp m hm a) :=
    fun {a} ha => by
      have h := hres_bd (s := α - 2) (δ := 0) hm le_rfl (by norm_num) le_top le_top a
      rw [show (α - 2) + 2 - 0 = α by ring] at h
      exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha)
  have heq : resOp m hm (Ξ₁.xi - Ξ₂.xi) + resOp m hm Ξ₂.xi = resOp m hm Ξ₁.xi := by
    rw [map_sub, sub_add_cancel]
  have h1 : gipComm u (resOp m hm Ξ₁.xi) Ξ₁.xi =
      gipComm u (resOp m hm (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi +
      gipComm u (resOp m hm Ξ₂.xi) Ξ₁.xi := by
    have hs1 := gipSummable_of_besov hα'0 hα'1 hbc hsum hu (hRm hxi_diff) Ξ₁.xiMem
    have hs2 := gipSummable_of_besov hα'0 hα'1 hbc hsum hu (hRm Ξ₂.xiMem) Ξ₁.xiMem
    have hs12 := gipSummable_of_besov hα'0 hα'1 hbc hsum hu (hRm Ξ₁.xiMem) Ξ₁.xiMem
    rw [← heq] at hs12
    have hadd := gipComm_add_mid hs1 hs2 hs12
    rwa [heq] at hadd
  have h2 : gipComm u (resOp m hm Ξ₂.xi) Ξ₁.xi =
      gipComm u (resOp m hm Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi) +
      gipComm u (resOp m hm Ξ₂.xi) Ξ₂.xi := by
    have hs1 := gipSummable_of_besov hα'0 hα'1 hbc hsum hu (hRm Ξ₂.xiMem) hxi_diff
    have hs2 := gipSummable_of_besov hα'0 hα'1 hbc hsum hu (hRm Ξ₂.xiMem) Ξ₂.xiMem
    have hs12 := gipSummable_of_besov hα'0 hα'1 hbc hsum hu (hRm Ξ₂.xiMem) Ξ₁.xiMem
    rw [← sub_add_cancel Ξ₁.xi Ξ₂.xi] at hs12
    have hadd := gipComm_add_right hs1 hs2 hs12
    rwa [sub_add_cancel] at hadd
  rw [h1, h2]; abel

private theorem anderson_rdiff_split {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    (Ξ₁ Ξ₂ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m) {u : PeriodicDist n}
    (hu : MemBesov (gipAlpha' α) ∞ ∞ u) :
    bonyMul u (resonantRem (resOp m hm Ξ₁.xi - resOp 1 le_rfl Ξ₁.xi) Ξ₁.xi) -
      bonyMul u (resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) Ξ₂.xi) =
    bonyMul u (resonantRem (resOp m hm (Ξ₁.xi - Ξ₂.xi) - resOp 1 le_rfl (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi) +
    bonyMul u (resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi)) := by
  have hxi_diff : MemBesov (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi) := by
    change besovNorm (α - 2) ∞ ∞ (Ξ₁.xi + -Ξ₂.xi) < ⊤
    refine (besovNorm_add_le (α - 2) le_top le_top Ξ₁.xi (-Ξ₂.xi)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨Ξ₁.xiMem, ?_⟩)
    rw [besovNorm_neg]; exact Ξ₂.xiMem
  have hpos1 : 0 < 2 - α + gipEps α + (α - 2) := by unfold gipEps; linarith
  have hpos2 : 0 < gipEps α + gipAlpha' α := by unfold gipAlpha' gipEps; linarith
  have hrs : ∀ {a b : PeriodicDist n}, MemBesov (α - 2) ∞ ∞ a → MemBesov (α - 2) ∞ ∞ b →
      ResonantSummable (resOp m hm a - resOp 1 le_rfl a) b := fun ha hb =>
    resonantSummable_symm (resonantSummable_of_pos (s := 2 - α + gipEps α) (t := α - 2)
      hpos1 (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
      le_top le_top le_top (by simp) hb (anderson_resOp_sub_one_mem hα0 hα1 m hm ha))
  have hinner :
      resonantRem (resOp m hm Ξ₁.xi - resOp 1 le_rfl Ξ₁.xi) Ξ₁.xi -
        resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) Ξ₂.xi =
      resonantRem (resOp m hm (Ξ₁.xi - Ξ₂.xi) - resOp 1 le_rfl (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi +
      resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi) := by
    have hs1 := resonantRem_sub_left (hrs Ξ₁.xiMem Ξ₁.xiMem) (hrs Ξ₂.xiMem Ξ₁.xiMem)
    have hs2 := resonantRem_sub_right (hrs Ξ₂.xiMem Ξ₁.xiMem) (hrs Ξ₂.xiMem Ξ₂.xiMem)
    have hdiff_op : (resOp m hm Ξ₁.xi - resOp 1 le_rfl Ξ₁.xi) -
        (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) =
        resOp m hm (Ξ₁.xi - Ξ₂.xi) - resOp 1 le_rfl (Ξ₁.xi - Ξ₂.xi) := by
      rw [map_sub, map_sub]; abel
    rw [hdiff_op] at hs1
    calc _ = (resonantRem (resOp m hm Ξ₁.xi - resOp 1 le_rfl Ξ₁.xi) Ξ₁.xi -
              resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) Ξ₁.xi) +
             (resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) Ξ₁.xi -
              resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) Ξ₂.xi) := by abel
      _ = _ := by rw [← hs1, ← hs2]
  have hrb1 := resonantSummable_of_pos (s := gipEps α) (t := gipAlpha' α) hpos2
    (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
    le_top le_top le_top (by simp) hu (anderson_resDiff_mem hα0 hα1 hxi_diff Ξ₁.xiMem m hm)
  have hrb2 := resonantSummable_of_pos (s := gipEps α) (t := gipAlpha' α) hpos2
    (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
    le_top le_top le_top (by simp) hu (anderson_resDiff_mem hα0 hα1 Ξ₂.xiMem hxi_diff m hm)
  rw [← bonyMul_sub_right (anderson_resSummable_rdiff hα0 hα1 Ξ₁ m hm hu)
    (anderson_resSummable_rdiff hα0 hα1 Ξ₂ m hm hu), hinner, bonyMul_add_right hrb1 hrb2]

private theorem mul_triple_le {K p a b n D M : ℝ} (hKp : 0 ≤ K * p) (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (hn0 : 0 ≤ n) (ha : a ≤ D) (hb : b ≤ M) :
    K * p * (a * b * n) ≤ K * p * (D * M * n) :=
  mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul ha hb hb0 (ha0.trans ha)) hn0) hKp

private theorem exists_andersonRemDist_sub_bound (n : ℕ) {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1) :
    ∃ C_rem : ℝ, 0 < C_rem ∧ ∀ (Ξ₁ Ξ₂ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m)
      (x : AndersonSpace n α),
      ‖(andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).2‖ ≤
        C_rem * m ^ (-gipEps α) * (1 + max Ξ₁.driverNorm Ξ₂.driverNorm) *
          Ξ₁.driverDist Ξ₂ * ‖x‖ := by
  let hRem := (besovNorm_andersonRem_le n hα0 hα1).choose
  let hRem_spec := (besovNorm_andersonRem_le n hα0 hα1).choose_spec
  let hRes := (besovNorm_resOp_le n).choose
  let hRes_spec := (besovNorm_resOp_le n).choose_spec
  set ε := gipEps α; set α' := gipAlpha' α; set β' := gipBeta' α
  have hε0 : 0 < ε := by dsimp [ε, gipEps]; linarith
  have hε_lt : ε < 1 / 10 := by dsimp [ε, gipEps]; linarith
  have hα'0 : 0 < α' := by dsimp [α', gipAlpha', ε, gipEps]; linarith
  have hα'1 : α' < 1 := by dsimp [α', gipAlpha', ε, gipEps]; linarith
  obtain ⟨C4, hC4, hgip_bd⟩ := besovNorm_gipComm_le n (α := α') (β := α) (γ := α - 2)
    hα'0 hα'1 (by linarith) (by dsimp [α', gipAlpha', ε, gipEps]; linarith)
  obtain ⟨C6, hC6, hbm6_bd⟩ := besovNorm_bonyMul_pos_le n (s := α') (t := ε) hε0
    (by dsimp [α', gipAlpha', ε, gipEps]; linarith)
  obtain ⟨C1, hC1, hcomm_bd⟩ := besovNorm_comm_resOp_paraproduct_le n
    (α := α') (δ := ε) (s := α - 2) hα'0 hα'1 hε0.le (by linarith) le_top le_top
  obtain ⟨C5, hC5, hbm5_bd⟩ := besovNorm_bonyMul_le n (s := α') (t := 2 * α - 2)
    hα'0 (by linarith) (by dsimp [α', gipAlpha', ε, gipEps]; linarith)
  set Kres : ℝ → ℝ := fun δ => hRes * (2 : ℝ) ^ (|2 - δ|)
  set K2 : ℝ := Kres ε * lpUniformConst n * (besovBandedConst 2 (α' + (α - 2))).toReal *
    (paraproductSeqConst (α - 2)).toReal
  set K3 : ℝ := Kres α * lpUniformConst n * (remainderSeqConst β' (α - 2) 4).toReal
  set K4 : ℝ := Kres (α + ε) * C4 * Kres 0
  set K5 : ℝ := Kres (2 * ε) * C5
  set δ1 : ℝ := 2 * α - ε
  set δ2 : ℝ := 2 - 2 * α + 3 * ε
  set K6 : ℝ := Kres δ2 * C6 * lpUniformConst n *
    (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal * Kres δ1 * Kres 0
  set C_lin : ℝ := C1 + K2 + K3 + K5 + 1
  set C_rem : ℝ := C_lin + 2 * K4 + 2 * K6 + 1
  have hKres_nn : ∀ δ, 0 ≤ Kres δ := fun δ => by have := hRes_spec.1; dsimp [Kres]; positivity
  have hK2_nn : 0 ≤ K2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hKres_nn ε) (lpUniformConst_pos n).le)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hK3_nn : 0 ≤ K3 :=
    mul_nonneg (mul_nonneg (hKres_nn α) (lpUniformConst_pos n).le) ENNReal.toReal_nonneg
  have hK4_nn : 0 ≤ K4 :=
    mul_nonneg (mul_nonneg (hKres_nn (α + ε)) hC4.le) (hKres_nn 0)
  have hK5_nn : 0 ≤ K5 := mul_nonneg (hKres_nn (2 * ε)) hC5.le
  have hK6_nn : 0 ≤ K6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hKres_nn δ2) hC6.le)
      (lpUniformConst_pos n).le) ENNReal.toReal_nonneg) (hKres_nn δ1)) (hKres_nn 0)
  have hClin_pos : 0 < C_lin := by dsimp [C_lin]; linarith
  have hCrem_pos : 0 < C_rem := by dsimp [C_rem]; linarith
  refine ⟨C_rem, hCrem_pos, fun Ξ₁ Ξ₂ m hm x => ?_⟩
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hpow0 : 0 ≤ m ^ (-ε) := Real.rpow_nonneg hm0.le _
  have hpow_mono : ∀ δ : ℝ, ε ≤ δ → m ^ (-δ) ≤ m ^ (-ε) := fun δ hδ =>
    Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  set D : ℝ := Ξ₁.driverDist Ξ₂
  set M : ℝ := max Ξ₁.driverNorm Ξ₂.driverNorm
  have hD0 : 0 ≤ D := Ξ₁.driverDist_nonneg Ξ₂
  have hM0 : 0 ≤ M := le_max_of_le_left Ξ₁.driverNorm_nonneg
  have hd_xi : (besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal ≤ D := le_max_left _ _
  have hd_xi2 : (besovNorm (2 * α - 2) ∞ ∞ (Ξ₁.xi2 - Ξ₂.xi2)).toReal ≤ D := le_max_right _ _
  have hm_xi1 : (besovNorm (α - 2) ∞ ∞ Ξ₁.xi).toReal ≤ M :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hm_xi2 : (besovNorm (α - 2) ∞ ∞ Ξ₂.xi).toReal ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hxi_diff_mem : MemBesov (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi) := by
    change besovNorm (α - 2) ∞ ∞ (Ξ₁.xi + -Ξ₂.xi) < ⊤
    refine (besovNorm_add_le (α - 2) le_top le_top Ξ₁.xi (-Ξ₂.xi)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨Ξ₁.xiMem, ?_⟩)
    rw [besovNorm_neg]; exact Ξ₂.xiMem
  have hxi2_diff_mem : MemBesov (2 * α - 2) ∞ ∞ (Ξ₁.xi2 - Ξ₂.xi2) := by
    change besovNorm (2 * α - 2) ∞ ∞ (Ξ₁.xi2 + -Ξ₂.xi2) < ⊤
    refine (besovNorm_add_le (2 * α - 2) le_top le_top Ξ₁.xi2 (-Ξ₂.xi2)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨Ξ₁.xi2Mem, ?_⟩)
    rw [besovNorm_neg]; exact Ξ₂.xi2Mem
  -- Helper bound on `R_m (gipComm u (R_m a) b)` in `C_*^{β'}`.
  have hgip_term : ∀ a b : PeriodicDist n,
      besovNorm β' ∞ ∞ (resOp m hm (gipComm x.1.toDist (resOp m hm a) b)) ≤
        ENNReal.ofReal (K4 * m ^ (-ε)) *
          (besovNorm (α - 2) ∞ ∞ a * besovNorm (α - 2) ∞ ∞ b * besovNorm α' ∞ ∞ x.1.toDist) :=
    fun a b => by
      have hs_eq : (α' + α + (α - 2)) + 2 - (α + ε) = β' := by
        dsimp [α', β', gipAlpha', gipBeta', ε, gipEps]; ring
      have hres := hRes_spec.2 (s := α' + α + (α - 2)) (δ := α + ε) hm (by linarith)
        (by linarith) le_top le_top (gipComm x.1.toDist (resOp m hm a) b)
      rw [hs_eq] at hres
      have hXa := hRes_spec.2 (s := α - 2) (δ := 0) hm le_rfl (by norm_num) le_top le_top a
      rw [show (α - 2) + 2 - 0 = α by ring, neg_zero, Real.rpow_zero, mul_one] at hXa
      calc _ ≤ ENNReal.ofReal (Kres (α + ε) * m ^ (-(α + ε))) *
              (ENNReal.ofReal C4 * besovNorm α' ∞ ∞ x.1.toDist * besovNorm α ∞ ∞ (resOp m hm a) *
                besovNorm (α - 2) ∞ ∞ b) :=
            hres.trans (mul_le_mul_right (hgip_bd x.1.toDist (resOp m hm a) b) _)
        _ ≤ ENNReal.ofReal (Kres (α + ε) * m ^ (-(α + ε))) *
              (ENNReal.ofReal C4 * besovNorm α' ∞ ∞ x.1.toDist *
                (ENNReal.ofReal (Kres 0) * besovNorm (α - 2) ∞ ∞ a) *
                besovNorm (α - 2) ∞ ∞ b) :=
            mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hXa _) _) _
        _ = ENNReal.ofReal (K4 * m ^ (-(α + ε))) *
              (besovNorm (α - 2) ∞ ∞ a * besovNorm (α - 2) ∞ ∞ b *
                besovNorm α' ∞ ∞ x.1.toDist) := by
            have hc : ENNReal.ofReal (Kres (α + ε) * m ^ (-(α + ε))) *
                ENNReal.ofReal C4 * ENNReal.ofReal (Kres 0) =
                ENNReal.ofReal (K4 * m ^ (-(α + ε))) := by
              dsimp only [K4]
              rw [← ENNReal.ofReal_mul (mul_nonneg (hKres_nn _) (Real.rpow_nonneg hm0.le _)),
                ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hKres_nn _)
                  (Real.rpow_nonneg hm0.le _)) hC4.le)]
              congr 1; ring
            rw [← hc]; ring
        _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hpow_mono (α + ε) (by linarith)) hK4_nn)) _
  -- Helper bound on `R_m (bonyMul u (R(R_m a - R_1 a, b)))` in `C_*^{β'}`.
  have hrdiff_term : ∀ a b : PeriodicDist n,
      besovNorm β' ∞ ∞
        (resOp m hm (bonyMul x.1.toDist (resonantRem (resOp m hm a - resOp 1 le_rfl a) b))) ≤
        ENNReal.ofReal (K6 * m ^ (-ε)) *
          (besovNorm (α - 2) ∞ ∞ a * besovNorm (α - 2) ∞ ∞ b * besovNorm α' ∞ ∞ x.1.toDist) :=
    fun a b => by
      have hX1 := hRes_spec.2 (s := α - 2) (δ := 0) le_rfl le_rfl (by norm_num) le_top le_top a
      rw [show (α - 2) + 2 - 0 = α by ring, neg_zero, Real.rpow_zero, mul_one] at hX1
      have hRmX1 := hRes_spec.2 (s := α) (δ := δ1) hm (by dsimp [δ1, ε, gipEps]; linarith)
        (by dsimp [δ1, ε, gipEps]; linarith) le_top le_top (resOp 1 le_rfl a)
      rw [show α + 2 - δ1 = 2 - α + ε by dsimp [δ1]; ring] at hRmX1
      have hdiff_bd : besovNorm (2 - α + ε) ∞ ∞ (resOp m hm a - resOp 1 le_rfl a) ≤
          ENNReal.ofReal (Kres δ1 * Kres 0 * m ^ (2 - δ1)) * besovNorm (α - 2) ∞ ∞ a := by
        rw [resOp_sub_one_eq m hm a, besovNorm_smul _ le_top]
        have hcoef : ‖(-((m ^ 2 - 1 : ℝ) : ℂ))‖ₑ ≤ ENNReal.ofReal (m ^ 2) := by
          rw [eNorm_neg, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (by nlinarith : 0 ≤ m ^ 2 - 1)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        calc _ ≤ ENNReal.ofReal (m ^ 2) *
                (ENNReal.ofReal (Kres δ1 * m ^ (-δ1)) *
                  (ENNReal.ofReal (Kres 0) * besovNorm (α - 2) ∞ ∞ a)) :=
              mul_le_mul' hcoef (hRmX1.trans (mul_le_mul_right hX1 _))
          _ = ENNReal.ofReal (Kres δ1 * Kres 0 * m ^ (2 - δ1)) * besovNorm (α - 2) ∞ ∞ a := by
              simp_rw [← mul_assoc]; congr 1
              rw [← ENNReal.ofReal_mul (sq_nonneg m),
                ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg m)
                  (mul_nonneg (hKres_nn δ1) (Real.rpow_nonneg hm0.le _)))]
              congr 1
              have hp : m ^ 2 * m ^ (-δ1) = m ^ (2 - δ1) := by
                rw [← Real.rpow_natCast m 2, ← Real.rpow_add hm0]; congr 1
              calc m ^ 2 * (Kres δ1 * m ^ (-δ1)) * Kres 0
                  = Kres δ1 * Kres 0 * (m ^ 2 * m ^ (-δ1)) := by ring
                _ = _ := by rw [hp]
      have hcr : remainderSeqConst (2 - α + ε) (α - 2) 4 ≠ ⊤ := by
        unfold remainderSeqConst besovBandedConst
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      have hr := besovNorm_resonantRem_le (n := n) (s := 2 - α + ε) (t := α - 2)
        (by linarith) (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
        le_top le_top le_top le_top le_top le_top (by simp) (by simp) b
        (resOp m hm a - resOp 1 le_rfl a)
      rw [show (2 - α + ε) + (α - 2) = ε by ring, ← resonantRem_comm] at hr
      have hres := hRes_spec.2 (s := ε) (δ := δ2) hm (by dsimp [δ2, ε, gipEps]; linarith)
        (by dsimp [δ2, ε, gipEps]; linarith) le_top le_top
        (bonyMul x.1.toDist (resonantRem (resOp m hm a - resOp 1 le_rfl a) b))
      rw [show ε + 2 - δ2 = β' by dsimp [δ2, β', gipBeta', ε]; ring] at hres
      calc _ ≤ ENNReal.ofReal (Kres δ2 * m ^ (-δ2)) *
              (ENNReal.ofReal C6 * besovNorm α' ∞ ∞ x.1.toDist *
                (ENNReal.ofReal (lpUniformConst n) * remainderSeqConst (2 - α + ε) (α - 2) 4 *
                  besovNorm (α - 2) ∞ ∞ b *
                  (ENNReal.ofReal (Kres δ1 * Kres 0 * m ^ (2 - δ1)) *
                    besovNorm (α - 2) ∞ ∞ a))) :=
            hres.trans (mul_le_mul_right ((hbm6_bd x.1.toDist _).trans
              (mul_le_mul_right (hr.trans (mul_le_mul_right hdiff_bd _)) _)) _)
        _ = ENNReal.ofReal (K6 * m ^ (-(2 * ε))) *
              (besovNorm (α - 2) ∞ ∞ a * besovNorm (α - 2) ∞ ∞ b *
                besovNorm α' ∞ ∞ x.1.toDist) := by
            rw [← ENNReal.ofReal_toReal hcr]
            have hp : m ^ (-δ2) * m ^ (2 - δ1) = m ^ (-(2 * ε)) := by
              rw [← Real.rpow_add hm0]; congr 1; dsimp [δ1, δ2]; ring
            have hlu : 0 ≤ lpUniformConst n := (lpUniformConst_pos n).le
            have hc : ENNReal.ofReal (Kres δ2 * m ^ (-δ2)) * ENNReal.ofReal C6 *
                ENNReal.ofReal (lpUniformConst n) *
                ENNReal.ofReal (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal *
                ENNReal.ofReal (Kres δ1 * Kres 0 * m ^ (2 - δ1)) =
                ENNReal.ofReal (K6 * m ^ (-(2 * ε))) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg (hKres_nn δ2) (Real.rpow_nonneg hm0.le _)),
                ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hKres_nn δ2)
                  (Real.rpow_nonneg hm0.le _)) hC6.le),
                ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (hKres_nn δ2)
                  (Real.rpow_nonneg hm0.le _)) hC6.le) hlu),
                ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hKres_nn δ2)
                  (Real.rpow_nonneg hm0.le _)) hC6.le) hlu) ENNReal.toReal_nonneg)]
              congr 1; dsimp only [K6]
              calc Kres δ2 * m ^ (-δ2) * C6 * lpUniformConst n *
                    (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal *
                    (Kres δ1 * Kres 0 * m ^ (2 - δ1))
                  = Kres δ2 * C6 * lpUniformConst n *
                      (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal *
                      Kres δ1 * Kres 0 * (m ^ (-δ2) * m ^ (2 - δ1)) := by ring
                _ = _ := by rw [hp]
            rw [← hc]; ring
        _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hpow_mono (2 * ε) (by linarith)) hK6_nn)) _
  -- Decompose `andersonRemDist Ξ₁ - andersonRemDist Ξ₂` into linear part + 2 bilinear differences.
  set linDiff :=
    (resOp m hm (paraproduct x.1.toDist (Ξ₁.xi - Ξ₂.xi)) -
      paraproduct x.1.toDist (resOp m hm (Ξ₁.xi - Ξ₂.xi))) +
    resOp m hm (paraproduct (Ξ₁.xi - Ξ₂.xi) x.1.toDist) +
    resOp m hm (resonantRem x.2.toDist (Ξ₁.xi - Ξ₂.xi)) +
    resOp m hm (bonyMul x.1.toDist (Ξ₁.xi2 - Ξ₂.xi2))
  have hsub_eq : andersonRemDist Ξ₁ m hm x.1.toDist x.2.toDist -
        andersonRemDist Ξ₂ m hm x.1.toDist x.2.toDist =
      linDiff +
      (resOp m hm (gipComm x.1.toDist (resOp m hm (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi) +
       resOp m hm (gipComm x.1.toDist (resOp m hm Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi))) +
      (resOp m hm (bonyMul x.1.toDist
        (resonantRem (resOp m hm (Ξ₁.xi - Ξ₂.xi) - resOp 1 le_rfl (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi)) +
       resOp m hm (bonyMul x.1.toDist
        (resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi)))) := by
    have hg_split := anderson_gip_split hα0 hα1 Ξ₁ Ξ₂ m hm x.1.mem
    have hd_split := anderson_rdiff_split hα0 hα1 Ξ₁ Ξ₂ m hm x.1.mem
    have hlin_exp : linDiff =
        ((resOp m hm (paraproduct x.1.toDist Ξ₁.xi) -
            resOp m hm (paraproduct x.1.toDist Ξ₂.xi)) -
          (paraproduct x.1.toDist (resOp m hm Ξ₁.xi) -
            paraproduct x.1.toDist (resOp m hm Ξ₂.xi))) +
        (resOp m hm (paraproduct Ξ₁.xi x.1.toDist) -
          resOp m hm (paraproduct Ξ₂.xi x.1.toDist)) +
        (resOp m hm (resonantRem x.2.toDist Ξ₁.xi) -
          resOp m hm (resonantRem x.2.toDist Ξ₂.xi)) +
        (resOp m hm (bonyMul x.1.toDist Ξ₁.xi2) -
          resOp m hm (bonyMul x.1.toDist Ξ₂.xi2)) := by
      dsimp only [linDiff]
      rw [map_sub (paraproduct x.1.toDist), map_sub (resOp m hm), map_sub (resOp m hm),
        map_sub (paraproduct x.1.toDist), map_sub (paraproduct (n := n)), LinearMap.sub_apply,
        map_sub (resOp m hm),
        resonantRem_sub_right (anderson_resSummable_sharp hα0 Ξ₁ x.2.mem)
          (anderson_resSummable_sharp hα0 Ξ₂ x.2.mem), map_sub (resOp m hm),
        bonyMul_sub_right (anderson_resSummable_xi2 hα0 Ξ₁ x.1.mem)
          (anderson_resSummable_xi2 hα0 Ξ₂ x.1.mem), map_sub (resOp m hm)]
    have hg_res : resOp m hm (gipComm x.1.toDist (resOp m hm Ξ₁.xi) Ξ₁.xi) -
        resOp m hm (gipComm x.1.toDist (resOp m hm Ξ₂.xi) Ξ₂.xi) =
        resOp m hm (gipComm x.1.toDist (resOp m hm (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi) +
        resOp m hm (gipComm x.1.toDist (resOp m hm Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi)) := by
      rw [← map_sub, hg_split, map_add]
    have hd_res :
        resOp m hm (bonyMul x.1.toDist
          (resonantRem (resOp m hm Ξ₁.xi - resOp 1 le_rfl Ξ₁.xi) Ξ₁.xi)) -
        resOp m hm (bonyMul x.1.toDist
          (resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) Ξ₂.xi)) =
        resOp m hm (bonyMul x.1.toDist
          (resonantRem (resOp m hm (Ξ₁.xi - Ξ₂.xi) - resOp 1 le_rfl (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi)) +
        resOp m hm (bonyMul x.1.toDist
          (resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi))) := by
      rw [← map_sub, hd_split, map_add]
    rw [hlin_exp, ← hg_res, ← hd_res]; unfold andersonRemDist
    simp only [sub_eq_add_neg]; abel
  have hrem_diff :
      ‖(andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).2‖ ≤
        C_rem * m ^ (-ε) * (1 + M) * D * ‖x‖ := by
    have hlin := hRem_spec.2 m hm (Ξ₁.xi - Ξ₂.xi) (Ξ₁.xi2 - Ξ₂.xi2) x.1.toDist x.2.toDist
    have hlin_enn : besovNorm β' ∞ ∞ linDiff ≤ ENNReal.ofReal (C_lin * m ^ (-ε) * D * ‖x‖) := by
      have ht1 : besovNorm β' ∞ ∞ (resOp m hm (paraproduct x.1.toDist (Ξ₁.xi - Ξ₂.xi)) -
            paraproduct x.1.toDist (resOp m hm (Ξ₁.xi - Ξ₂.xi))) ≤
          ENNReal.ofReal (C1 * m ^ (-ε) * D * ‖x‖) := by
        have h := hcomm_bd hm x.1.toDist (Ξ₁.xi - Ξ₂.xi)
        rw [show (α - 2) + α' + 2 - ε = β' by dsimp [α', β', gipAlpha', gipBeta', ε]; ring] at h
        refine h.trans ?_
        rw [← BesovSpace.ofReal_norm_eq x.1,
          ← ENNReal.ofReal_toReal hxi_diff_mem.ne,
          ← ENNReal.ofReal_mul (mul_nonneg hC1.le hpow0),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
          have hprod : (besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal * ‖x.1‖ ≤ D * ‖x‖ :=
            mul_le_mul hd_xi h1 (norm_nonneg _) hD0
          calc C1 * m ^ (-ε) * ‖x.1‖ * (besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal
              = (C1 * m ^ (-ε)) * ((besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal * ‖x.1‖) := by
                ring
            _ ≤ (C1 * m ^ (-ε)) * (D * ‖x‖) :=
                mul_le_mul_of_nonneg_left hprod (mul_nonneg hC1.le hpow0)
            _ = C1 * m ^ (-ε) * D * ‖x‖ := by ring)
      have ht2 : besovNorm β' ∞ ∞ (resOp m hm (paraproduct (Ξ₁.xi - Ξ₂.xi) x.1.toDist)) ≤
          ENNReal.ofReal (K2 * m ^ (-ε) * D * ‖x‖) := by
        have hres := hRes_spec.2 (s := α' + (α - 2)) (δ := ε) hm hε0.le (by linarith)
          le_top le_top (paraproduct (Ξ₁.xi - Ξ₂.xi) x.1.toDist)
        rw [show α' + (α - 2) + 2 - ε = β' by dsimp [α', β', gipAlpha', gipBeta', ε]; ring] at hres
        have hp := besovNorm_paraproduct_neg_le (n := n) (s := α') (t := α - 2) (by linarith)
          (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
          le_top le_top le_top le_top le_top (by simp) (by simp) (Ξ₁.xi - Ξ₂.xi) x.1.toDist
        have hcb : besovBandedConst 2 (α' + (α - 2)) ≠ ⊤ := by
          unfold besovBandedConst; exact ENNReal.ofReal_ne_top
        have hcp : paraproductSeqConst (α - 2) ≠ ⊤ := by
          unfold paraproductSeqConst; exact ENNReal.ofReal_ne_top
        have hlu0 : 0 ≤ lpUniformConst n := (lpUniformConst_pos n).le
        have hcb0 : 0 ≤ (besovBandedConst 2 (α' + (α - 2))).toReal := ENNReal.toReal_nonneg
        have hcp0 : 0 ≤ (paraproductSeqConst (α - 2)).toReal := ENNReal.toReal_nonneg
        have hm1 : 0 ≤ Kres ε * m ^ (-ε) := mul_nonneg (hKres_nn ε) hpow0
        refine (hres.trans (mul_le_mul_right hp _)).trans ?_
        rw [← ENNReal.ofReal_toReal hcb, ← ENNReal.ofReal_toReal hcp,
          ← ENNReal.ofReal_toReal hxi_diff_mem.ne, ← BesovSpace.ofReal_norm_eq x.1]
        simp_rw [← mul_assoc]
        rw [← ENNReal.ofReal_mul hm1,
          ← ENNReal.ofReal_mul (mul_nonneg hm1 hlu0),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hm1 hlu0) hcb0),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hm1 hlu0) hcb0) hcp0),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm1 hlu0) hcb0)
            hcp0) ENNReal.toReal_nonneg)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
        have hprod : (besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal * ‖x.1‖ ≤ D * ‖x‖ :=
          mul_le_mul hd_xi h1 (norm_nonneg _) hD0
        calc _ = (K2 * m ^ (-ε)) *
                ((besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal * ‖x.1‖) := by
              dsimp only [K2]; ring
          _ ≤ (K2 * m ^ (-ε)) * (D * ‖x‖) :=
              mul_le_mul_of_nonneg_left hprod (mul_nonneg hK2_nn hpow0)
          _ = K2 * m ^ (-ε) * D * ‖x‖ := by ring
      have ht3 : besovNorm β' ∞ ∞ (resOp m hm (resonantRem x.2.toDist (Ξ₁.xi - Ξ₂.xi))) ≤
          ENNReal.ofReal (K3 * m ^ (-ε) * D * ‖x‖) := by
        have hres := hRes_spec.2 (s := β' + (α - 2)) (δ := α) hm (by linarith) (by linarith)
          le_top le_top (resonantRem x.2.toDist (Ξ₁.xi - Ξ₂.xi))
        rw [show (β' + (α - 2)) + 2 - α = β' by dsimp [β', gipBeta', ε, gipEps]; ring,
          resonantRem_comm x.2.toDist] at hres
        have hr := besovNorm_resonantRem_le (n := n) (s := β') (t := α - 2)
          (by dsimp [β', gipBeta', ε, gipEps]; linarith)
          (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
          le_top le_top le_top le_top le_top le_top (by simp) (by simp) (Ξ₁.xi - Ξ₂.xi) x.2.toDist
        rw [resonantRem_comm x.2.toDist]
        have hcr : remainderSeqConst β' (α - 2) 4 ≠ ⊤ := by
          unfold remainderSeqConst besovBandedConst
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        have hlu0 : 0 ≤ lpUniformConst n := (lpUniformConst_pos n).le
        have hcr0 : 0 ≤ (remainderSeqConst β' (α - 2) 4).toReal := ENNReal.toReal_nonneg
        have hma : 0 ≤ Kres α * m ^ (-α) := mul_nonneg (hKres_nn α) (Real.rpow_nonneg hm0.le _)
        refine (hres.trans (mul_le_mul_right hr _)).trans ?_
        rw [← ENNReal.ofReal_toReal hcr, ← ENNReal.ofReal_toReal hxi_diff_mem.ne,
          ← BesovSpace.ofReal_norm_eq x.2]
        simp_rw [← mul_assoc]
        rw [← ENNReal.ofReal_mul hma,
          ← ENNReal.ofReal_mul (mul_nonneg hma hlu0),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hma hlu0) hcr0),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hma hlu0) hcr0)
            ENNReal.toReal_nonneg)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
        have hpa : m ^ (-α) ≤ m ^ (-ε) := hpow_mono α (by dsimp [ε, gipEps]; linarith)
        have h1' : K3 * m ^ (-α) ≤ K3 * m ^ (-ε) := mul_le_mul_of_nonneg_left hpa hK3_nn
        have h2' : (besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal * ‖x.2‖ ≤ D * ‖x‖ :=
          mul_le_mul hd_xi h2 (norm_nonneg _) hD0
        calc _ = (K3 * m ^ (-α)) *
                ((besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal * ‖x.2‖) := by
              dsimp only [K3]; ring
          _ ≤ (K3 * m ^ (-ε)) * (D * ‖x‖) :=
              mul_le_mul h1' h2' (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
                (mul_nonneg hK3_nn hpow0)
          _ = K3 * m ^ (-ε) * D * ‖x‖ := by ring
      have ht5 : besovNorm β' ∞ ∞ (resOp m hm (bonyMul x.1.toDist (Ξ₁.xi2 - Ξ₂.xi2))) ≤
          ENNReal.ofReal (K5 * m ^ (-ε) * D * ‖x‖) := by
        have hres := hRes_spec.2 (s := 2 * α - 2) (δ := 2 * ε) hm (by linarith) (by linarith)
          le_top le_top (bonyMul x.1.toDist (Ξ₁.xi2 - Ξ₂.xi2))
        rw [show (2 * α - 2) + 2 - 2 * ε = β' by dsimp [β', gipBeta', ε]; ring] at hres
        have hm2e : 0 ≤ Kres (2 * ε) * m ^ (-(2 * ε)) :=
          mul_nonneg (hKres_nn (2 * ε)) (Real.rpow_nonneg hm0.le _)
        refine (hres.trans (mul_le_mul_right (hbm5_bd x.1.toDist (Ξ₁.xi2 - Ξ₂.xi2)) _)).trans ?_
        rw [← BesovSpace.ofReal_norm_eq x.1, ← ENNReal.ofReal_toReal hxi2_diff_mem.ne]
        simp_rw [← mul_assoc]
        rw [← ENNReal.ofReal_mul hm2e,
          ← ENNReal.ofReal_mul (mul_nonneg hm2e hC5.le),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hm2e hC5.le) (norm_nonneg x.1))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
        have hpa : m ^ (-(2 * ε)) ≤ m ^ (-ε) := hpow_mono (2 * ε) (by linarith)
        have h1' : K5 * m ^ (-(2 * ε)) ≤ K5 * m ^ (-ε) := mul_le_mul_of_nonneg_left hpa hK5_nn
        have h2' : (besovNorm (2 * α - 2) ∞ ∞ (Ξ₁.xi2 - Ξ₂.xi2)).toReal * ‖x.1‖ ≤ D * ‖x‖ :=
          mul_le_mul hd_xi2 h1 (norm_nonneg _) hD0
        calc _ = (K5 * m ^ (-(2 * ε))) *
                ((besovNorm (2 * α - 2) ∞ ∞ (Ξ₁.xi2 - Ξ₂.xi2)).toReal * ‖x.1‖) := by
              dsimp only [K5]; ring
          _ ≤ (K5 * m ^ (-ε)) * (D * ‖x‖) :=
              mul_le_mul h1' h2' (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
                (mul_nonneg hK5_nn hpow0)
          _ = K5 * m ^ (-ε) * D * ‖x‖ := by ring
      dsimp only [linDiff]
      refine ((besovNorm_add_le β' le_top le_top _ _).trans
        (add_le_add_left ((besovNorm_add_le β' le_top le_top _ _).trans
          (add_le_add_left (besovNorm_add_le β' le_top le_top _ _) _)) _)).trans ?_
      refine (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht5).trans ?_
      have hdn : 0 ≤ m ^ (-ε) * D * ‖x‖ := mul_nonneg (mul_nonneg hpow0 hD0) (norm_nonneg x)
      have hc1 : 0 ≤ C1 * m ^ (-ε) * D * ‖x‖ := by
        simpa [mul_assoc] using mul_nonneg hC1.le hdn
      have hc2 : 0 ≤ K2 * m ^ (-ε) * D * ‖x‖ := by
        simpa [mul_assoc] using mul_nonneg hK2_nn hdn
      have hc3 : 0 ≤ K3 * m ^ (-ε) * D * ‖x‖ := by
        simpa [mul_assoc] using mul_nonneg hK3_nn hdn
      rw [← ENNReal.ofReal_add hc1 hc2, ← ENNReal.ofReal_add (add_nonneg hc1 hc2) hc3,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hc1 hc2) hc3)
          (by simpa [mul_assoc] using mul_nonneg hK5_nn hdn)]
      exact ENNReal.ofReal_le_ofReal (by dsimp [C_lin]; nlinarith [hdn])
    have hlin_bd : (besovNorm β' ∞ ∞ linDiff).toReal ≤ C_lin * m ^ (-ε) * D * ‖x‖ := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_enn
      rwa [ENNReal.toReal_ofReal (by
        simpa [mul_assoc] using mul_nonneg hClin_pos.le
          (mul_nonneg (mul_nonneg hpow0 hD0) (norm_nonneg x)))] at htr
    have hlin_fin : besovNorm β' ∞ ∞ linDiff ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin_enn
    have hg1 := hgip_term (Ξ₁.xi - Ξ₂.xi) Ξ₁.xi
    have hg2 := hgip_term Ξ₂.xi (Ξ₁.xi - Ξ₂.xi)
    have hd1 := hrdiff_term (Ξ₁.xi - Ξ₂.xi) Ξ₁.xi
    have hd2 := hrdiff_term Ξ₂.xi (Ξ₁.xi - Ξ₂.xi)
    have hg_toReal : ∀ a b : PeriodicDist n,
        MemBesov (α - 2) ∞ ∞ a → MemBesov (α - 2) ∞ ∞ b →
        (besovNorm β' ∞ ∞ (resOp m hm (gipComm x.1.toDist (resOp m hm a) b))).toReal ≤
          K4 * m ^ (-ε) * ((besovNorm (α - 2) ∞ ∞ a).toReal *
            (besovNorm (α - 2) ∞ ∞ b).toReal * ‖x‖) := fun a b ha hb => by
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha.ne hb.ne) x.1.mem.ne)) (hgip_term a b)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg hK4_nn hpow0)] at htr
      exact htr.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg)) (mul_nonneg hK4_nn hpow0))
    have hd_toReal : ∀ a b : PeriodicDist n,
        MemBesov (α - 2) ∞ ∞ a → MemBesov (α - 2) ∞ ∞ b →
        (besovNorm β' ∞ ∞ (resOp m hm (bonyMul x.1.toDist
          (resonantRem (resOp m hm a - resOp 1 le_rfl a) b)))).toReal ≤
          K6 * m ^ (-ε) * ((besovNorm (α - 2) ∞ ∞ a).toReal *
            (besovNorm (α - 2) ∞ ∞ b).toReal * ‖x‖) := fun a b ha hb => by
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha.ne hb.ne) x.1.mem.ne)) (hrdiff_term a b)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg hK6_nn hpow0)] at htr
      exact htr.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg)) (mul_nonneg hK6_nn hpow0))
    have hg1_fin := (hg1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hxi_diff_mem Ξ₁.xiMem) x.1.mem))).ne
    have hg2_fin := (hg2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top Ξ₂.xiMem hxi_diff_mem) x.1.mem))).ne
    have hd1_fin := (hd1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hxi_diff_mem Ξ₁.xiMem) x.1.mem))).ne
    have hd2_fin := (hd2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top Ξ₂.xiMem hxi_diff_mem) x.1.mem))).ne
    have htri_enn :
        besovNorm β' ∞ ∞ (andersonRemDist Ξ₁ m hm x.1.toDist x.2.toDist -
          andersonRemDist Ξ₂ m hm x.1.toDist x.2.toDist) ≤
        besovNorm β' ∞ ∞ linDiff +
        (besovNorm β' ∞ ∞ (resOp m hm (gipComm x.1.toDist (resOp m hm (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi)) +
         besovNorm β' ∞ ∞ (resOp m hm (gipComm x.1.toDist (resOp m hm Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi)))) +
        (besovNorm β' ∞ ∞ (resOp m hm (bonyMul x.1.toDist
            (resonantRem (resOp m hm (Ξ₁.xi - Ξ₂.xi) - resOp 1 le_rfl (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi))) +
         besovNorm β' ∞ ∞ (resOp m hm (bonyMul x.1.toDist
            (resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi))))) := by
      rw [hsub_eq]
      exact (besovNorm_add_le β' le_top le_top _ _).trans
        (add_le_add ((besovNorm_add_le β' le_top le_top _ _).trans
          (add_le_add le_rfl (besovNorm_add_le β' le_top le_top _ _)))
          (besovNorm_add_le β' le_top le_top _ _))
    have hfg1 := hg_toReal (Ξ₁.xi - Ξ₂.xi) Ξ₁.xi hxi_diff_mem Ξ₁.xiMem
    have hfg2 := hg_toReal Ξ₂.xi (Ξ₁.xi - Ξ₂.xi) Ξ₂.xiMem hxi_diff_mem
    have hfd1 := hd_toReal (Ξ₁.xi - Ξ₂.xi) Ξ₁.xi hxi_diff_mem Ξ₁.xiMem
    have hfd2 := hd_toReal Ξ₂.xi (Ξ₁.xi - Ξ₂.xi) Ξ₂.xiMem hxi_diff_mem
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hlin_fin, ENNReal.add_ne_top.mpr ⟨hg1_fin, hg2_fin⟩⟩,
       ENNReal.add_ne_top.mpr ⟨hd1_fin, hd2_fin⟩⟩) htri_enn
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
          ⟨hlin_fin, ENNReal.add_ne_top.mpr ⟨hg1_fin, hg2_fin⟩⟩)
        (ENNReal.add_ne_top.mpr ⟨hd1_fin, hd2_fin⟩),
      ENNReal.toReal_add hlin_fin (ENNReal.add_ne_top.mpr ⟨hg1_fin, hg2_fin⟩),
      ENNReal.toReal_add hg1_fin hg2_fin,
      ENNReal.toReal_add hd1_fin hd2_fin] at htr
    change (besovNorm β' ∞ ∞ (andersonRemDist Ξ₁ m hm x.1.toDist x.2.toDist -
      andersonRemDist Ξ₂ m hm x.1.toDist x.2.toDist)).toReal ≤ _
    have hfg1' : (besovNorm β' ∞ ∞
        (resOp m hm (gipComm x.1.toDist (resOp m hm (Ξ₁.xi - Ξ₂.xi)) Ξ₁.xi))).toReal ≤
        K4 * m ^ (-ε) * (D * M * ‖x‖) :=
      hfg1.trans (mul_triple_le (mul_nonneg hK4_nn hpow0) ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg (norm_nonneg x) hd_xi hm_xi1)
    have hfg2' : (besovNorm β' ∞ ∞
        (resOp m hm (gipComm x.1.toDist (resOp m hm Ξ₂.xi) (Ξ₁.xi - Ξ₂.xi)))).toReal ≤
        K4 * m ^ (-ε) * (D * M * ‖x‖) := by
      rw [mul_comm D M]
      exact hfg2.trans (mul_triple_le (mul_nonneg hK4_nn hpow0) ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg (norm_nonneg x) hm_xi2 hd_xi)
    have hfd1' : (besovNorm β' ∞ ∞ (resOp m hm (bonyMul x.1.toDist
        (resonantRem (resOp m hm (Ξ₁.xi - Ξ₂.xi) - resOp 1 le_rfl (Ξ₁.xi - Ξ₂.xi))
          Ξ₁.xi)))).toReal ≤ K6 * m ^ (-ε) * (D * M * ‖x‖) :=
      hfd1.trans (mul_triple_le (mul_nonneg hK6_nn hpow0) ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg (norm_nonneg x) hd_xi hm_xi1)
    have hfd2' : (besovNorm β' ∞ ∞ (resOp m hm (bonyMul x.1.toDist
        (resonantRem (resOp m hm Ξ₂.xi - resOp 1 le_rfl Ξ₂.xi)
          (Ξ₁.xi - Ξ₂.xi))))).toReal ≤ K6 * m ^ (-ε) * (D * M * ‖x‖) := by
      rw [mul_comm D M]
      exact hfd2.trans (mul_triple_le (mul_nonneg hK6_nn hpow0) ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg (norm_nonneg x) hm_xi2 hd_xi)
    have hsum_le := htr.trans (add_le_add (add_le_add hlin_bd (add_le_add hfg1' hfg2'))
      (add_le_add hfd1' hfd2'))
    refine hsum_le.trans ?_
    have hmdn : 0 ≤ m ^ (-ε) * D * ‖x‖ := mul_nonneg (mul_nonneg hpow0 hD0) (norm_nonneg x)
    dsimp only [C_rem]
    have hcoef_le : C_lin + (2 * K4 + 2 * K6) * M ≤ (C_lin + 2 * K4 + 2 * K6 + 1) * (1 + M) := by
      have h1 : 0 ≤ C_lin * M := mul_nonneg hClin_pos.le hM0
      have h2 : 0 ≤ 2 * K4 + 2 * K6 :=
        add_nonneg (mul_nonneg zero_le_two hK4_nn) (mul_nonneg zero_le_two hK6_nn)
      have h3 : (C_lin + 2 * K4 + 2 * K6 + 1) * (1 + M) =
          C_lin + (2 * K4 + 2 * K6) * M + (C_lin * M + (2 * K4 + 2 * K6) + 1 + M) := by ring
      rw [h3]
      exact le_add_of_nonneg_right
        (add_nonneg (add_nonneg (add_nonneg h1 h2) zero_le_one) hM0)
    calc C_lin * m ^ (-ε) * D * ‖x‖ +
            (K4 * m ^ (-ε) * (D * M * ‖x‖) + K4 * m ^ (-ε) * (D * M * ‖x‖)) +
            (K6 * m ^ (-ε) * (D * M * ‖x‖) + K6 * m ^ (-ε) * (D * M * ‖x‖))
        = (C_lin + (2 * K4 + 2 * K6) * M) * (m ^ (-ε) * D * ‖x‖) := by ring
      _ ≤ ((C_lin + 2 * K4 + 2 * K6 + 1) * (1 + M)) * (m ^ (-ε) * D * ‖x‖) :=
          mul_le_mul_of_nonneg_right hcoef_le hmdn
      _ = (C_lin + 2 * K4 + 2 * K6 + 1) * m ^ (-ε) * (1 + M) * D * ‖x‖ := by ring
  exact hrem_diff

/-- Local Lipschitz bound on `K_{Ξ₁, m} - K_{Ξ₂, m}` in terms of `Ξ₁.driverDist Ξ₂`. -/
theorem exists_andersonKernel_sub_bound (n : ℕ) {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ (Ξ₁ Ξ₂ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m)
      (x : AndersonSpace n α),
      ‖andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x‖ ≤
        C_d * m ^ (-gipEps α) * (1 + max Ξ₁.driverNorm Ξ₂.driverNorm) *
          Ξ₁.driverDist Ξ₂ * ‖x‖ := by
  obtain ⟨C_rem, hCrem_pos, hrem_bd⟩ := exists_andersonRemDist_sub_bound n hα0 hα1
  let hPar := (besovNorm_paraproduct_holder_le n (s := gipAlpha' α) (t := gipAlpha' α)
    (by unfold gipAlpha' gipEps; linarith)).choose
  let hPar_spec := (besovNorm_paraproduct_holder_le n (s := gipAlpha' α) (t := gipAlpha' α)
    (by unfold gipAlpha' gipEps; linarith)).choose_spec
  let hRes := (besovNorm_resOp_le n).choose
  let hRes_spec := (besovNorm_resOp_le n).choose_spec
  set ε := gipEps α; set α' := gipAlpha' α; set β' := gipBeta' α
  have hε0 : 0 < ε := by dsimp [ε, gipEps]; linarith
  have hε_lt : ε < 1 / 10 := by dsimp [ε, gipEps]; linarith
  set Kres : ℝ := hRes * (2 : ℝ) ^ (|2 - ε|)
  set C_emb : ℝ := (besovScaleConst β' α').toReal
  set C_d : ℝ := hPar * Kres + (C_emb + 1) * C_rem + 1
  have hKres_nn : 0 ≤ Kres := by have := hRes_spec.1; dsimp [Kres]; positivity
  have hCd_pos : 0 < C_d := by
    have : 0 ≤ C_emb := ENNReal.toReal_nonneg
    have := mul_nonneg hPar_spec.1.le hKres_nn
    have := mul_nonneg (by linarith : 0 ≤ C_emb + 1) hCrem_pos.le
    dsimp [C_d]; linarith
  refine ⟨C_d, hCd_pos, fun Ξ₁ Ξ₂ m hm x => ?_⟩
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hpow0 : 0 ≤ m ^ (-ε) := Real.rpow_nonneg hm0.le _
  set D : ℝ := Ξ₁.driverDist Ξ₂
  set M : ℝ := max Ξ₁.driverNorm Ξ₂.driverNorm
  have hD0 : 0 ≤ D := Ξ₁.driverDist_nonneg Ξ₂
  have hM0 : 0 ≤ M := le_max_of_le_left Ξ₁.driverNorm_nonneg
  have hd_xi : (besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal ≤ D := le_max_left _ _
  have hxi_diff_mem : MemBesov (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi) := by
    change besovNorm (α - 2) ∞ ∞ (Ξ₁.xi + -Ξ₂.xi) < ⊤
    refine (besovNorm_add_le (α - 2) le_top le_top Ξ₁.xi (-Ξ₂.xi)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨Ξ₁.xiMem, ?_⟩)
    rw [besovNorm_neg]; exact Ξ₂.xiMem
  have hrem_diff := hrem_bd Ξ₁ Ξ₂ m hm x
  have hαβ : α' < β' := by dsimp [α', β', gipAlpha', gipBeta', ε, gipEps]; linarith
  have hpar_diff :
      ‖(andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).1 -
        besovEmbedS hαβ ∞ ∞ ∞
          ((andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).2)‖ ≤
        hPar * Kres * m ^ (-ε) * D * ‖x‖ := by
    have heq : ((andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).1 -
        besovEmbedS hαβ ∞ ∞ ∞
          ((andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).2)).toDist =
        paraproduct x.1.toDist (resOp m hm (Ξ₁.xi - Ξ₂.xi)) := by
      change (paraproduct x.1.toDist (resOp m hm Ξ₁.xi) +
            andersonRemDist Ξ₁ m hm x.1.toDist x.2.toDist) -
          (paraproduct x.1.toDist (resOp m hm Ξ₂.xi) +
            andersonRemDist Ξ₂ m hm x.1.toDist x.2.toDist) -
          (andersonRemDist Ξ₁ m hm x.1.toDist x.2.toDist -
            andersonRemDist Ξ₂ m hm x.1.toDist x.2.toDist) = _
      rw [map_sub (resOp m hm), map_sub (paraproduct x.1.toDist)]; abel
    have hXd := hRes_spec.2 (s := α - 2) (δ := ε) hm hε0.le (by linarith) le_top le_top
      (Ξ₁.xi - Ξ₂.xi)
    rw [show (α - 2) + 2 - ε = α' by dsimp [α', gipAlpha', ε]; ring] at hXd
    have hp := (hPar_spec.2 x.1.toDist (resOp m hm (Ξ₁.xi - Ξ₂.xi))).trans
      (mul_le_mul_right hXd _)
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top x.1.mem.ne) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hxi_diff_mem.ne))
      hp
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hPar_spec.1.le,
      ENNReal.toReal_ofReal (mul_nonneg hKres_nn hpow0)] at htr
    change (besovNorm α' ∞ ∞ _).toReal ≤ _
    rw [heq]
    exact htr.trans (by
      have hc : 0 ≤ hPar * Kres * m ^ (-ε) := by have := hPar_spec.1; positivity
      have hx1 : (besovNorm α' ∞ ∞ x.1.toDist).toReal ≤ ‖x‖ := le_max_left _ _
      have hprod : (besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal *
          (besovNorm α' ∞ ∞ x.1.toDist).toReal ≤ D * ‖x‖ :=
        mul_le_mul hd_xi hx1 ENNReal.toReal_nonneg hD0
      calc hPar * (besovNorm α' ∞ ∞ x.1.toDist).toReal *
              (Kres * m ^ (-ε) * (besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal)
          = (hPar * Kres * m ^ (-ε)) *
              ((besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal *
                (besovNorm α' ∞ ∞ x.1.toDist).toReal) := by ring
        _ ≤ (hPar * Kres * m ^ (-ε)) * (D * ‖x‖) := mul_le_mul_of_nonneg_left hprod hc
        _ = hPar * Kres * m ^ (-ε) * D * ‖x‖ := by ring)
  have hemb_diff :
      ‖besovEmbedS hαβ ∞ ∞ ∞
          ((andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).2)‖ ≤
        C_emb * ‖(andersonKernelCLM hα0 hα1 Ξ₁ m hm x -
          andersonKernelCLM hα0 hα1 Ξ₂ m hm x).2‖ := by
    have h1 := besovNorm_lt_s (n := n) hαβ ∞ (q₁ := ∞) (q₂ := ∞) le_top le_top
      ((andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).2).toDist
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).2.mem.ne) h1
    rwa [ENNReal.toReal_mul] at htr
  have h1_bd : ‖(andersonKernelCLM hα0 hα1 Ξ₁ m hm x -
        andersonKernelCLM hα0 hα1 Ξ₂ m hm x).1‖ ≤
      (hPar * Kres + C_emb * C_rem) * m ^ (-ε) * (1 + M) * D * ‖x‖ := by
    set e := besovEmbedS hαβ ∞ ∞ ∞
      ((andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).2)
    have hsp : (andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).1 =
        ((andersonKernelCLM hα0 hα1 Ξ₁ m hm x - andersonKernelCLM hα0 hα1 Ξ₂ m hm x).1 - e) + e :=
      (sub_add_cancel _ _).symm
    rw [hsp]
    have h2 : ‖e‖ ≤ C_emb * C_rem * m ^ (-ε) * (1 + M) * D * ‖x‖ := by
      have hc : 0 ≤ C_emb := ENNReal.toReal_nonneg
      exact (hemb_diff.trans (mul_le_mul_of_nonneg_left hrem_diff hc)).trans_eq (by ring)
    have h1' : hPar * Kres * m ^ (-ε) * D * ‖x‖ ≤
        hPar * Kres * m ^ (-ε) * (1 + M) * D * ‖x‖ := by
      have hnn : 0 ≤ hPar * Kres * m ^ (-ε) * D * ‖x‖ := by
        have := hPar_spec.1.le; positivity
      have hle1 : 1 ≤ 1 + M := by linarith
      calc hPar * Kres * m ^ (-ε) * D * ‖x‖
          = (hPar * Kres * m ^ (-ε) * D * ‖x‖) * 1 := (mul_one _).symm
        _ ≤ (hPar * Kres * m ^ (-ε) * D * ‖x‖) * (1 + M) := mul_le_mul_of_nonneg_left hle1 hnn
        _ = hPar * Kres * m ^ (-ε) * (1 + M) * D * ‖x‖ := by ring
    exact (norm_add_le _ _).trans ((add_le_add (hpar_diff.trans h1') h2).trans_eq (by ring))
  have hfactor : 0 ≤ m ^ (-ε) * (1 + M) * D * ‖x‖ := by positivity
  refine max_le ?_ ?_
  · refine h1_bd.trans ?_
    have hc : hPar * Kres + C_emb * C_rem ≤ C_d := by
      dsimp only [C_d]; linarith [hCrem_pos.le]
    calc (hPar * Kres + C_emb * C_rem) * m ^ (-ε) * (1 + M) * D * ‖x‖
        = (hPar * Kres + C_emb * C_rem) * (m ^ (-ε) * (1 + M) * D * ‖x‖) := by ring
      _ ≤ C_d * (m ^ (-ε) * (1 + M) * D * ‖x‖) := mul_le_mul_of_nonneg_right hc hfactor
      _ = C_d * m ^ (-ε) * (1 + M) * D * ‖x‖ := by ring
  · refine hrem_diff.trans ?_
    have hc : C_rem ≤ C_d := by
      have h1 : 0 ≤ hPar * Kres := mul_nonneg hPar_spec.1.le hKres_nn
      have h2 : 0 ≤ C_emb * C_rem := mul_nonneg ENNReal.toReal_nonneg hCrem_pos.le
      dsimp only [C_d]; linarith
    calc C_rem * m ^ (-ε) * (1 + M) * D * ‖x‖
        = C_rem * (m ^ (-ε) * (1 + M) * D * ‖x‖) := by ring
      _ ≤ C_d * (m ^ (-ε) * (1 + M) * D * ‖x‖) := mul_le_mul_of_nonneg_right hc hfactor
      _ = C_d * m ^ (-ε) * (1 + M) * D * ‖x‖ := by ring

/-! ### 5. Main theorem: Paracontrolled Anderson equation (`Theorem 5.3`) -/

/-- Right-hand side `(R_m f, R_m f) ∈ AndersonSpace n α` of the paracontrolled fixed-point map. -/
def andersonRhs {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (_hα1 : α < 1)
    (m : ℝ) (hm : 1 ≤ m) (f : BesovSpace n (gipBeta' α - 2) ∞ ∞) : AndersonSpace n α :=
  let rf := resOpBesovCLM m hm le_rfl (by norm_num) (gipBeta' α - 2) ∞ ∞ f
  let rf_b : BesovSpace n (gipBeta' α) ∞ ∞ :=
    besovCastS (by ring : gipBeta' α - 2 + 2 - 0 = gipBeta' α) ∞ ∞ rf
  (besovEmbedS (by unfold gipAlpha' gipBeta' gipEps; linarith) ∞ ∞ ∞ rf_b, rf_b)

/-- Exact equivalence between the paracontrolled fixed-point equation and the Anderson PDE
`(m² - Δ) u = paracontrolledProd Ξ m hm u uSharp + f`. -/
theorem anderson_fixedPoint_pde {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    (Ξ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m)
    (f : BesovSpace n (gipBeta' α - 2) ∞ ∞) (x : AndersonSpace n α)
    (hfix : andersonRhs hα0 hα1 m hm f + andersonKernelCLM hα0 hα1 Ξ m hm x = x) :
    x.1.toDist = paraproduct x.1.toDist (resOp m hm Ξ.xi) + x.2.toDist ∧
    ((m ^ 2 : ℝ) : ℂ) • x.1.toDist - laplacianDist x.1.toDist =
      paracontrolledProd Ξ m hm x.1.toDist x.2.toDist + f.toDist := by
  have h1 := congrArg (fun z : AndersonSpace n α => z.1.toDist) hfix
  have h2 := congrArg (fun z : AndersonSpace n α => z.2.toDist) hfix
  change resOp m hm f.toDist +
      (paraproduct x.1.toDist (resOp m hm Ξ.xi) +
        andersonRemDist Ξ m hm x.1.toDist x.2.toDist) = x.1.toDist at h1
  change resOp m hm f.toDist + andersonRemDist Ξ m hm x.1.toDist x.2.toDist = x.2.toDist at h2
  have hpara : x.1.toDist = paraproduct x.1.toDist (resOp m hm Ξ.xi) + x.2.toDist := by
    calc x.1.toDist
        = resOp m hm f.toDist +
            (paraproduct x.1.toDist (resOp m hm Ξ.xi) +
              andersonRemDist Ξ m hm x.1.toDist x.2.toDist) := h1.symm
      _ = paraproduct x.1.toDist (resOp m hm Ξ.xi) +
            (resOp m hm f.toDist + andersonRemDist Ξ m hm x.1.toDist x.2.toDist) := by abel
      _ = paraproduct x.1.toDist (resOp m hm Ξ.xi) + x.2.toDist := by rw [h2]
  refine ⟨hpara, ?_⟩
  have hu_eq : x.1.toDist =
      resOp m hm (paracontrolledProd Ξ m hm x.1.toDist x.2.toDist + f.toDist) := by
    calc x.1.toDist
        = resOp m hm f.toDist +
            (paraproduct x.1.toDist (resOp m hm Ξ.xi) +
              andersonRemDist Ξ m hm x.1.toDist x.2.toDist) := h1.symm
      _ = resOp m hm (paracontrolledProd Ξ m hm x.1.toDist x.2.toDist + f.toDist) := by
          unfold andersonRemDist paracontrolledProd
          simp only [map_add (resOp m hm)]; abel
  conv_lhs => rw [hu_eq]
  rw [resOp_left_inv]

/-- **Theorem 5.3 (`thm:book-paracontrolled-anderson`) — Paracontrolled Anderson Equation on `𝕋ⁿ`**:

For every dimension `n : ℕ` and Hölder–Zygmund regularity `2/3 < α < 1`, setting
`ε = (3α - 2)/10`, `α' = α - ε`, and `β' = 2α - 2ε`:

1. **(GIP commutator estimate)**:
   For `0 < a < 1`, `b + c < 0`, and `a + b + c > 0`, `gipComm` is bounded trilinear
   `C_*^a × C_*^b × C_*^c → C_*^{a+b+c}`.
2. **(Mass-shifted well-posedness, uniqueness, and local Lipschitz stability)**:
   There exist constants `C_K, C_d > 0` depending only on `(n, α)` such that for every enhanced
   driver `Ξ = (ξ, ξ₂) ∈ C_*^{α-2} × C_*^{2α-2}`, every mass
   `m ≥ m₀(Ξ) := max 1 ((2 C_K (‖Ξ‖ + ‖Ξ‖²) + 1)^{1/ε})`, and every forcing
   `f ∈ C_*^{β' - 2}(𝕋ⁿ)`:
   - There exists a unique paracontrolled pair `(u, uSharp) ∈ C_*^{α'} × C_*^{β'}` solving the
     fixed-point equation (equivalently `u = T_u R_m ξ + uSharp` and
     `(m² - Δ) u = paracontrolledProd Ξ m hm u uSharp + f`).
   - For any two drivers `Ξ₁, Ξ₂`, any `m ≥ max (m₀ Ξ₁) (m₀ Ξ₂)`, and any
     `f₁, f₂ ∈ C_*^{β' - 2}(𝕋ⁿ)`, the corresponding unique solutions satisfy the local Lipschitz
     stability estimate
     `‖x₁ - x₂‖ ≤ 2 (‖R_m (f₁ - f₂)‖ + C_d m^{-ε} (1 + max ‖Ξ₁‖ ‖Ξ₂‖) d(Ξ₁, Ξ₂) ‖x₂‖)`.
3. **(Classical consistency)**:
   For smooth noise `ξ ∈ C^∞(𝕋ⁿ)` and `Ξ = EnhancedDriver.canonical ξ`, the unique solution
   satisfies the classical PDE `(m² - Δ) u = u · ξ + f` in `𝒟'(𝕋ⁿ)`. -/
theorem thm_paracontrolled_anderson (n : ℕ) {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1) :
    (∀ {a b c : ℝ}, 0 < a → a < 1 → b + c < 0 → 0 < a + b + c →
      ∃ C : ℝ, 0 < C ∧ ∀ f g h : PeriodicDist n,
        besovNorm (a + b + c) ∞ ∞ (gipComm f g h) ≤
          ENNReal.ofReal C * besovNorm a ∞ ∞ f * besovNorm b ∞ ∞ g * besovNorm c ∞ ∞ h) ∧
    (∃ (C_K C_d : ℝ), 0 < C_K ∧ 0 < C_d ∧
      let m0 : EnhancedDriver n α → ℝ := fun Ξ =>
        max 1 ((2 * C_K * (Ξ.driverNorm + Ξ.driverNorm ^ 2) + 1) ^ ((gipEps α)⁻¹))
      (∀ (Ξ : EnhancedDriver n α) (m : ℝ) (hm : m0 Ξ ≤ m)
          (f : BesovSpace n (gipBeta' α - 2) ∞ ∞),
        ∃! x : AndersonSpace n α,
          andersonRhs hα0 hα1 m (le_trans (le_max_left _ _) hm) f +
            andersonKernelCLM hα0 hα1 Ξ m (le_trans (le_max_left _ _) hm) x = x) ∧
      (∀ (Ξ : EnhancedDriver n α) (m : ℝ) (hm : m0 Ξ ≤ m)
          (f : BesovSpace n (gipBeta' α - 2) ∞ ∞) (x : AndersonSpace n α),
        andersonRhs hα0 hα1 m (le_trans (le_max_left _ _) hm) f +
          andersonKernelCLM hα0 hα1 Ξ m (le_trans (le_max_left _ _) hm) x = x →
        x.1.toDist =
          paraproduct x.1.toDist (resOp m (le_trans (le_max_left _ _) hm) Ξ.xi) + x.2.toDist ∧
        ((m ^ 2 : ℝ) : ℂ) • x.1.toDist - laplacianDist x.1.toDist =
          paracontrolledProd Ξ m (le_trans (le_max_left _ _) hm) x.1.toDist x.2.toDist + f.toDist) ∧
      (∀ (Ξ₁ Ξ₂ : EnhancedDriver n α) (m : ℝ) (hm : max (m0 Ξ₁) (m0 Ξ₂) ≤ m)
          (f₁ f₂ : BesovSpace n (gipBeta' α - 2) ∞ ∞) (x₁ x₂ : AndersonSpace n α),
        andersonRhs hα0 hα1 m (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)) f₁ +
          andersonKernelCLM hα0 hα1 Ξ₁ m
            (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)) x₁ = x₁ →
        andersonRhs hα0 hα1 m (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)) f₂ +
          andersonKernelCLM hα0 hα1 Ξ₂ m
            (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)) x₂ = x₂ →
        ‖x₁ - x₂‖ ≤ 2 * (‖andersonRhs hα0 hα1 m
            (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)) (f₁ - f₂)‖ +
          C_d * m ^ (-gipEps α) * (1 + max Ξ₁.driverNorm Ξ₂.driverNorm) *
            Ξ₁.driverDist Ξ₂ * ‖x₂‖)) ∧
      (∀ (ξ : SmoothPeriodic n) (m : ℝ) (hm : m0 (EnhancedDriver.canonical ξ) ≤ m)
          (f : BesovSpace n (gipBeta' α - 2) ∞ ∞) (x : AndersonSpace n α),
        andersonRhs hα0 hα1 m (le_trans (le_max_left _ _) hm) f +
          andersonKernelCLM hα0 hα1 (EnhancedDriver.canonical ξ) m
            (le_trans (le_max_left _ _) hm) x = x →
        ((m ^ 2 : ℝ) : ℂ) • x.1.toDist - laplacianDist x.1.toDist =
          continuousToDist n
            (besovHolderToCont n (by unfold gipAlpha' gipEps; linarith) x.1 * ξ.onTorus) +
          f.toDist)) := by
  obtain ⟨C_K, hCK, hK_bd⟩ := exists_andersonKernel_bound n hα0 hα1
  obtain ⟨C_d, hCd, hKd_bd⟩ := exists_andersonKernel_sub_bound n hα0 hα1
  have hε0 : 0 < gipEps α := by unfold gipEps; linarith
  have hsmall : ∀ (Ξ : EnhancedDriver n α) (m : ℝ)
      (hm : max 1 ((2 * C_K * (Ξ.driverNorm + Ξ.driverNorm ^ 2) + 1) ^ ((gipEps α)⁻¹)) ≤ m),
      C_K * m ^ (-gipEps α) * (Ξ.driverNorm + Ξ.driverNorm ^ 2) ≤ 1 / 2 := fun Ξ m hm => by
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
    have hpow : 2 * C_K * (Ξ.driverNorm + Ξ.driverNorm ^ 2) + 1 ≤ m ^ gipEps α := by
      have hb0 : 0 ≤ 2 * C_K * (Ξ.driverNorm + Ξ.driverNorm ^ 2) + 1 := by
        have := Ξ.driverNorm_nonneg; positivity
      calc 2 * C_K * (Ξ.driverNorm + Ξ.driverNorm ^ 2) + 1
          = ((2 * C_K * (Ξ.driverNorm + Ξ.driverNorm ^ 2) + 1) ^ ((gipEps α)⁻¹)) ^ gipEps α := by
            rw [← Real.rpow_mul hb0, inv_mul_cancel₀ hε0.ne', Real.rpow_one]
        _ ≤ m ^ gipEps α :=
            Real.rpow_le_rpow (Real.rpow_nonneg hb0 _) (le_trans (le_max_right _ _) hm) hε0.le
    rw [Real.rpow_neg hm0.le]
    have hpos : 0 < m ^ gipEps α := Real.rpow_pos_of_pos hm0 _
    have hmul : C_K * (Ξ.driverNorm + Ξ.driverNorm ^ 2) ≤ (1 / 2) * m ^ gipEps α := by linarith
    calc C_K * (m ^ gipEps α)⁻¹ * (Ξ.driverNorm + Ξ.driverNorm ^ 2)
        = (C_K * (Ξ.driverNorm + Ξ.driverNorm ^ 2)) * (m ^ gipEps α)⁻¹ := by ring
      _ ≤ ((1 / 2) * m ^ gipEps α) * (m ^ gipEps α)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos.le)
      _ = 1 / 2 := by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  refine ⟨fun ha0 ha1 hbc hsum => besovNorm_gipComm_le n ha0 ha1 hbc hsum,
    C_K, C_d, hCK, hCd, ?_, ?_, ?_, ?_⟩
  · intro Ξ m hm f
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    let rhs := andersonRhs hα0 hα1 m hm1 f
    let K := andersonKernelCLM hα0 hα1 Ξ m hm1
    have hsm := hsmall Ξ m hm
    let g : AndersonSpace n α → AndersonSpace n α := fun x => rhs + K x
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) g :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => by
        rw [dist_eq_norm, dist_eq_norm]
        change ‖(rhs + K u) - (rhs + K v)‖ ≤ (1 / 2 : ℝ) * ‖u - v‖
        rw [add_sub_add_left_eq_sub, ← map_sub K u v]
        exact (hK_bd Ξ m hm1 (u - v)).trans
          (mul_le_mul_of_nonneg_right hsm (norm_nonneg _))⟩
    obtain ⟨x, hfix, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
    exact ⟨x, hfix, fun y hy =>
      (hcontr.fixedPoint_unique hy).trans (hcontr.fixedPoint_unique hfix).symm⟩
  · intro Ξ m hm f x hx
    exact anderson_fixedPoint_pde hα0 hα1 Ξ m (le_trans (le_max_left _ _) hm) f x hx
  · intro Ξ₁ Ξ₂ m hm f₁ f₂ x₁ x₂ h1 h2
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
    let K₁ := andersonKernelCLM hα0 hα1 Ξ₁ m hm1
    let K₂ := andersonKernelCLM hα0 hα1 Ξ₂ m hm1
    have hsm1 := hsmall Ξ₁ m (le_trans (le_max_left _ _) hm)
    have hrhs_sub : andersonRhs hα0 hα1 m hm1 f₁ - andersonRhs hα0 hα1 m hm1 f₂ =
        andersonRhs hα0 hα1 m hm1 (f₁ - f₂) :=
      Prod.ext
        (BesovSpace.ext (by
          change resOp m hm1 f₁.toDist - resOp m hm1 f₂.toDist =
            resOp m hm1 (f₁.toDist - f₂.toDist)
          rw [map_sub]))
        (BesovSpace.ext (by
          change resOp m hm1 f₁.toDist - resOp m hm1 f₂.toDist =
            resOp m hm1 (f₁.toDist - f₂.toDist)
          rw [map_sub]))
    have hdiff : x₁ - x₂ =
        (andersonRhs hα0 hα1 m hm1 (f₁ - f₂) + K₁ (x₁ - x₂)) + (K₁ x₂ - K₂ x₂) := by
      have hb1 : x₁ - K₁ x₁ = andersonRhs hα0 hα1 m hm1 f₁ := (eq_sub_of_add_eq h1).symm
      have hb2 : x₂ - K₂ x₂ = andersonRhs hα0 hα1 m hm1 f₂ := (eq_sub_of_add_eq h2).symm
      have hsub : (x₁ - x₂) = (x₁ - K₁ x₁) - (x₂ - K₂ x₂) + K₁ (x₁ - x₂) + (K₁ x₂ - K₂ x₂) := by
        rw [map_sub K₁ x₁ x₂]; abel
      conv_lhs => rw [hsub, hb1, hb2, hrhs_sub]
    have ht1 : ‖x₁ - x₂‖ ≤
        ‖andersonRhs hα0 hα1 m hm1 (f₁ - f₂) + K₁ (x₁ - x₂)‖ + ‖K₁ x₂ - K₂ x₂‖ := by
      conv_lhs => rw [hdiff]
      exact norm_add_le _ _
    have ht2 := norm_add_le (andersonRhs hα0 hα1 m hm1 (f₁ - f₂)) (K₁ (x₁ - x₂))
    have ht3 : ‖K₁ (x₁ - x₂)‖ ≤ (1 / 2) * ‖x₁ - x₂‖ :=
      (hK_bd Ξ₁ m hm1 (x₁ - x₂)).trans (mul_le_mul_of_nonneg_right hsm1 (norm_nonneg _))
    have ht4 : ‖K₁ x₂ - K₂ x₂‖ ≤
        C_d * m ^ (-gipEps α) * (1 + max Ξ₁.driverNorm Ξ₂.driverNorm) *
          Ξ₁.driverDist Ξ₂ * ‖x₂‖ := hKd_bd Ξ₁ Ξ₂ m hm1 x₂
    linarith
  · intro ξ m hm f x hx
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    obtain ⟨hpara, hpde⟩ :=
      anderson_fixedPoint_pde hα0 hα1 (EnhancedDriver.canonical ξ) m hm1 f x hx
    rw [hpde, paracontrolledProd_canonical_eq_mul hα0 hα1 ξ m hm1 x.1 x.2 hpara]

end BotgeAnalysis3Lean.Frontiers

