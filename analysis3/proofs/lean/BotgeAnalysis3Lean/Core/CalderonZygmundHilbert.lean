/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.CalderonZygmundHilbertCore

/-!
# Hilbert-to-Hilbert Calderón–Zygmund Extension, Duality, and Capstone (`H₁ → H₂`)

Completes `thm_calderon_zygmund_hilbert` (Theorem 0.4 of Analysis Book Three) on top of
`BotgeAnalysis3Lean.Core.CalderonZygmundHilbertCore`:

* `czExtendHH`: canonical weak-type `(1, 1)` extension from `L²(𝕋ⁿ; H₁)` to `L¹(𝕋ⁿ; H₁)`.
* `czExtendHH_strongType_le_two`: strong-type `(p, p)` for `1 < p ≤ 2` via Marcinkiewicz.
* `HormanderDataHH.adjoint`: adjoint kernel `K^*(x) = (K(-x))^*` with identical `A, B`.
* `czExtendHH_strongType` and `thm_calderon_zygmund_hilbert`: strong-type `(p, p)` for all
  `1 < p < ∞` by Hilbert-space duality.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Topology ComplexConjugate InnerProductSpace
open Filter MeasureTheory Set
namespace BotgeAnalysis3Lean.Core

section HormanderHHOps

variable {n : ℕ} {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private theorem cz_weak_one_of_approxHH (D : HormanderDataHH n H₁ H₂) {f : TorusHH n → H₁}
    (hf1 : Integrable f volume) {Tf : TorusHH n → H₂} {lam : ℝ} (hlam : 0 < lam)
    (happrox : ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun k : ℕ =>
      distFunc volume (fun x => Tf x -
        D.eval (czTruncVec_memLp_two hf1.aestronglyMeasurable k) x) ε) Filter.atTop (𝓝 0)) :
    distFunc volume Tf lam ≤
      ENNReal.ofReal (czWeakConstHH n * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
  have hstep : ∀ ε : ℝ, 0 < ε → ε < lam →
      distFunc volume Tf lam ≤
        ENNReal.ofReal (czWeakConstHH n * (D.A + D.B) * (∫ y, ‖f y‖) / (lam - ε)) := by
    intro ε hε hε_lt; refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.mp (happrox ε hε) (η : ℝ≥0∞)
      (ENNReal.coe_pos.mpr hη)
    let fk2 := czTruncVec_memLp_two hf1.aestronglyMeasurable k
    have hsplit := distFunc_add_le (show ∀ᵐ x : TorusHH n,
      ‖Tf x‖ ≤ ‖D.eval fk2 x‖ + ‖Tf x - D.eval fk2 x‖ from Eventually.of_forall fun x => by
        simpa [add_sub_cancel] using norm_add_le (D.eval fk2 x) (Tf x - D.eval fk2 x)) (lam - ε) ε
    rw [sub_add_cancel] at hsplit
    have h1 : distFunc volume (D.eval fk2) (lam - ε) ≤
        ENNReal.ofReal (czWeakConstHH n * (D.A + D.B) * (∫ y, ‖f y‖) / (lam - ε)) := by
      refine (cz_weak_one_of_memLp_topHH D (czTruncVec_memLp_top hf1.aestronglyMeasurable k)
        (sub_pos.mpr hε_lt)).trans (ENNReal.ofReal_le_ofReal ?_)
      have := integral_mono (memLp_one_iff_integrable.mp (fk2.mono_exponent one_le_two)).norm
        hf1.norm (czTruncVec_norm_le_self f k)
      have := add_nonneg D.hA D.hB; have := (czWeakConstHH_pos n).le
      have := sub_pos.mpr hε_lt; gcongr
    exact hsplit.trans (add_le_add h1 (hk k le_rfl))
  have htend_rhs : Filter.Tendsto
      (fun ε : ℝ => ENNReal.ofReal (czWeakConstHH n * (D.A + D.B) * (∫ y, ‖f y‖) / (lam - ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (czWeakConstHH n * (D.A + D.B) * (∫ y, ‖f y‖) / lam))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div (by
      simpa using tendsto_const_nhds.sub
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)) hlam.ne')
  refine ge_of_tendsto htend_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hlam] with ε hε; exact hstep ε hε.1 hε.2

/-- Weak-type `(1, 1)` estimate for `D.op` on all of `L²(𝕋ⁿ; H₁)`. -/
theorem cz_weak_one_of_memLp_twoHH (D : HormanderDataHH n H₁ H₂) {f : UnitAddTorus (Fin n) → H₁}
    (hf : MemLp f 2 volume) {lam : ℝ} (hlam : 0 < lam) :
    distFunc volume (D.eval hf) lam ≤
      ENNReal.ofReal (czWeakConstHH n * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
  refine cz_weak_one_of_approxHH D (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two))
    hlam fun ε hε => ?_
  rw [ENNReal.tendsto_atTop_zero]; intro η hη; by_cases htop : η = ⊤
  · subst htop; exact ⟨0, fun _ _ => le_top⟩
  have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (czTruncVec_tendsto_L2 hf)
    (ε * Real.sqrt η.toReal / (D.A + 1)) (by have := D.hA; positivity)
  refine ⟨K, fun k hk => ?_⟩
  let fk2 := czTruncVec_memLp_two hf.aestronglyMeasurable k
  let diff : Lp H₁ 2 (volume : Measure (TorusHH n)) := hf.toLp f - fk2.toLp (czTruncVec f k)
  have hk_norm : ‖diff‖ < ε * Real.sqrt η.toReal / (D.A + 1) := by
    simpa [diff, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK k hk
  rw [distFunc_congr_ae (show (fun x => D.eval hf x - D.eval fk2 x) =ᵐ[volume]
    (D.op diff : TorusHH n → H₂) from by
      dsimp [diff, HormanderDataHH.eval]; rw [map_sub]; exact (Lp.coeFn_sub _ _).symm)]
  have hop_norm : ‖D.op diff‖ ≤ ε * Real.sqrt η.toReal := by
    have h1 := (D.op.le_opNorm diff).trans (mul_le_mul_of_nonneg_right D.op_norm_le (norm_nonneg _))
    calc ‖D.op diff‖ ≤ (D.A + 1) * ‖diff‖ := by nlinarith [norm_nonneg diff]
      _ ≤ (D.A + 1) * (ε * Real.sqrt η.toReal / (D.A + 1)) :=
          mul_le_mul_of_nonneg_left hk_norm.le (by linarith [D.hA])
      _ = ε * Real.sqrt η.toReal := mul_div_cancel₀ _ (by linarith [D.hA])
  have hcheb := distFunc_le_chebyshev (p := 2) (by norm_num) (by norm_num) hε
    (f := (D.op diff : TorusHH n → H₂)) (μ := volume)
  calc distFunc volume (D.op diff : TorusHH n → H₂) ε
      ≤ ENNReal.ofReal ((‖D.op diff‖ / ε) ^ 2) :=
        (by simpa using hcheb : _ ≤ (eLpNorm (D.op diff : TorusHH n → H₂) 2 volume /
          ENNReal.ofReal ε) ^ (2 : ℝ)).trans_eq (by
            rw [eLpNorm_two_eq_ofReal_normHH, ← ENNReal.ofReal_div_of_pos hε, ENNReal.rpow_two,
              ← ENNReal.ofReal_pow (div_nonneg (norm_nonneg _) hε.le)])
    _ ≤ ENNReal.ofReal ((ε * Real.sqrt η.toReal / ε) ^ 2) := ENNReal.ofReal_le_ofReal (by gcongr)
    _ = η := by
        rw [mul_div_cancel_left₀ _ hε.ne', Real.sq_sqrt hη_pos.le, ENNReal.ofReal_toReal htop]

/-- Canonical weak-type `(1, 1)` extension of `D : HormanderDataHH n H₁ H₂` to `L¹(𝕋ⁿ; H₁)`. -/
def czExtendHH (D : HormanderDataHH n H₁ H₂) (f : UnitAddTorus (Fin n) → H₁) :
    UnitAddTorus (Fin n) → H₂ := by
  classical
  exact if hf : Integrable f volume then
    fun x => limUnder Filter.atTop fun m : ℕ =>
      D.eval (czTruncVec_memLp_two hf.aestronglyMeasurable
        (Classical.choose (czTruncVec_fast_seq hf) m)) x
  else 0

private theorem czExtendHH_ae_tendsto_trunc (D : HormanderDataHH n H₁ H₂) {f : TorusHH n → H₁}
    (hf : Integrable f volume) :
    let idx : ℕ → ℕ := Classical.choose (czTruncVec_fast_seq hf)
    ∀ᵐ x : TorusHH n, Filter.Tendsto (fun m : ℕ =>
      D.eval (czTruncVec_memLp_two hf.aestronglyMeasurable (idx m)) x)
      Filter.atTop (𝓝 (czExtendHH D f x)) := by
  classical
  let idx : ℕ → ℕ := Classical.choose (czTruncVec_fast_seq hf)
  have hidx := Classical.choose_spec (czTruncVec_fast_seq hf)
  let u : ℕ → Lp H₂ 2 (volume : Measure (TorusHH n)) := fun m =>
    D.op ((czTruncVec_memLp_two hf.aestronglyMeasurable (idx m)).toLp (czTruncVec f (idx m)))
  let E : ℕ → Set (TorusHH n) := fun m =>
    {x | (2 : ℝ)⁻¹ ^ m < ‖(u (m + 1) : TorusHH n → H₂) x - (u m : TorusHH n → H₂) x‖}
  have hvol_E : ∀ m : ℕ,
      volume (E m) ≤ ENNReal.ofReal (2 * czWeakConstHH n * (D.A + D.B) * (2 : ℝ)⁻¹ ^ m) :=
    fun m => by
      let g_m : TorusHH n → H₁ := czTruncVec f (idx (m + 1)) - czTruncVec f (idx m)
      have hg_m : MemLp g_m 2 volume :=
        (czTruncVec_memLp_two hf.aestronglyMeasurable (idx (m + 1))).sub
          (czTruncVec_memLp_two hf.aestronglyMeasurable (idx m))
      have hae_eq : (fun x => (u (m + 1) : TorusHH n → H₂) x - (u m : TorusHH n → H₂) x) =ᵐ[volume]
          D.eval hg_m := by
        rw [HormanderDataHH.eval, ← show u (m + 1) - u m = D.op (hg_m.toLp g_m) from by
          dsimp [u]; rw [← map_sub, ← MemLp.toLp_sub]]
        exact (Lp.coeFn_sub _ _).symm
      have hg_l1 : ∫ x, ‖g_m x‖ ≤ 2 * (2 : ℝ)⁻¹ ^ (2 * m) := by
        have htri : ∫ x, ‖g_m x‖ ≤ (∫ x, ‖f x - czTruncVec f (idx (m + 1)) x‖) +
            ∫ x, ‖f x - czTruncVec f (idx m) x‖ := integral_norm_sub_triHH hf
          (memLp_one_iff_integrable.mp
            ((czTruncVec_memLp_two hf.aestronglyMeasurable (idx (m + 1))).mono_exponent one_le_two))
          (memLp_one_iff_integrable.mp
            ((czTruncVec_memLp_two hf.aestronglyMeasurable (idx m)).mono_exponent one_le_two))
        have hnext : (2 : ℝ)⁻¹ ^ (2 * (m + 1)) ≤ (2 : ℝ)⁻¹ ^ (2 * m) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hm1 : ∫ x, ‖f x - czTruncVec f (idx (m + 1)) x‖ ≤ (2 : ℝ)⁻¹ ^ (2 * (m + 1)) :=
          hidx (m + 1)
        have hm0 : ∫ x, ‖f x - czTruncVec f (idx m) x‖ ≤ (2 : ℝ)⁻¹ ^ (2 * m) := hidx m
        linarith
      rw [show volume (E m) = distFunc volume (D.eval hg_m) ((2 : ℝ)⁻¹ ^ m) from
        distFunc_congr_ae hae_eq _]
      refine (cz_weak_one_of_memLp_twoHH D hg_m (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have := add_nonneg D.hA D.hB; have := (czWeakConstHH_pos n).le
      calc czWeakConstHH n * (D.A + D.B) * (∫ x, ‖g_m x‖) / (2 : ℝ)⁻¹ ^ m
          ≤ czWeakConstHH n * (D.A + D.B) * (2 * (2 : ℝ)⁻¹ ^ (2 * m)) / (2 : ℝ)⁻¹ ^ m := by gcongr
        _ = 2 * czWeakConstHH n * (D.A + D.B) * (2 : ℝ)⁻¹ ^ m := by
            rw [show (2 : ℝ)⁻¹ ^ (2 * m) = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ m from by
              rw [← pow_add, two_mul]]
            have : (2 : ℝ)⁻¹ ^ m ≠ 0 := by positivity
            field_simp
  have hsum_ne_top : ∑' m : ℕ, volume (E m) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by
        have := add_nonneg D.hA D.hB; have := (czWeakConstHH_pos n).le; positivity)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num)).mul_left (2 * czWeakConstHH n * (D.A + D.B)))]
      exact tsum_le_tsum hvol_E)
  have hbc : ∀ᵐ x : TorusHH n, ∀ᶠ m in Filter.atTop, x ∉ E m := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (measure_limsup_atTop_eq_zero hsum_ne_top)
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
    intro N; by_contra hnot; push Not at hnot
    exact hx (Filter.eventually_atTop.mpr ⟨N, fun m hm => hnot m hm⟩)
  filter_upwards [hbc] with x hx
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hx
  have hcauchy : CauchySeq (fun m : ℕ => (u m : TorusHH n → H₂) x) := by
    have hc_shift : CauchySeq (fun m : ℕ => (u (m + M) : TorusHH n → H₂) x) :=
      cauchySeq_of_le_geometric (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ ^ M) (by norm_num) fun m => by
        have h : ‖(u (m + M + 1) : TorusHH n → H₂) x - (u (m + M) : TorusHH n → H₂) x‖ ≤
            (2 : ℝ)⁻¹ ^ (m + M) := not_lt.mp (hM (m + M) (Nat.le_add_left M m))
        rw [dist_comm, dist_eq_norm, show m + 1 + M = m + M + 1 by omega]
        simpa [pow_add, mul_comm] using h
    rw [Metric.cauchySeq_iff] at hc_shift ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hc_shift ε hε
    refine ⟨N + M, fun a ha b hb => ?_⟩
    have h1 := hN (a - M) (by omega) (b - M) (by omega)
    rwa [Nat.sub_add_cancel (le_trans (Nat.le_add_left M N) ha),
      Nat.sub_add_cancel (le_trans (Nat.le_add_left M N) hb)] at h1
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [show czExtendHH D f x = y by simp only [czExtendHH, hf, ↓reduceDIte]; exact hy.limUnder_eq]

theorem czExtendHH_aestronglyMeasurable (D : HormanderDataHH n H₁ H₂)
    {f : UnitAddTorus (Fin n) → H₁} (hf : Integrable f volume) :
    AEStronglyMeasurable (czExtendHH D f) volume :=
  aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun _ => Lp.aestronglyMeasurable _) (czExtendHH_ae_tendsto_trunc D hf)

theorem czExtendHH_tendsto_measure (D : HormanderDataHH n H₁ H₂) {f : UnitAddTorus (Fin n) → H₁}
    (hf : Integrable f volume) {g : ℕ → UnitAddTorus (Fin n) → H₁}
    (hg : ∀ k, MemLp (g k) 2 volume)
    (hconv : Filter.Tendsto (fun k => ∫ x, ‖f x - g k x‖) Filter.atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun k => distFunc volume (fun x => czExtendHH D f x - D.eval (hg k) x) ε)
      Filter.atTop (𝓝 0) := by
  classical
  let idx : ℕ → ℕ := Classical.choose (czTruncVec_fast_seq hf)
  have hidx := Classical.choose_spec (czTruncVec_fast_seq hf)
  let u : ℕ → TorusHH n → H₂ := fun m =>
    D.eval (czTruncVec_memLp_two hf.aestronglyMeasurable (idx m))
  have hu_tend := distFunc_tendsto_zero_of_ae_tendstoHH (fun _ => Lp.aestronglyMeasurable _)
    (czExtendHH_aestronglyMeasurable D hf) (czExtendHH_ae_tendsto_trunc D hf) (half_pos hε)
  rw [ENNReal.tendsto_atTop_zero]; intro η hη; by_cases htop : η = ⊤
  · subst htop; exact ⟨0, fun _ _ => le_top⟩
  let η₂ : ℝ≥0∞ := η / 2
  have hη₂_pos : 0 < η₂ := ENNReal.div_pos hη.ne' (by norm_num)
  have hη₂_top : η₂ ≠ ⊤ := ENNReal.div_ne_top htop (by norm_num)
  obtain ⟨m, hm⟩ := ENNReal.tendsto_atTop_zero.mp hu_tend η₂ hη₂_pos
  have hAB_nn : 0 ≤ D.A + D.B := add_nonneg D.hA D.hB
  let C : ℝ := czWeakConstHH n * (D.A + D.B) / (ε / 2) + 1
  have hC_pos : 0 < C := by have := (czWeakConstHH_pos n).le; positivity
  have hgap : 0 < η₂.toReal / (2 * C) :=
    div_pos (ENNReal.toReal_pos hη₂_pos.ne' hη₂_top) (mul_pos (by norm_num) hC_pos)
  obtain ⟨m', hm'⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (2 : ℝ)⁻¹ < 1)
  let M : ℕ := max m m'
  have htrunc_le : ∫ x, ‖f x - czTruncVec f (idx M) x‖ < η₂.toReal / (2 * C) :=
    (hidx M).trans_lt ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hm')
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hconv (η₂.toReal / (2 * C)) hgap
  refine ⟨K, fun k hk => ?_⟩
  have hk_l1 : ∫ x, ‖f x - g k x‖ < η₂.toReal / (2 * C) := by
    have := hK k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
  have hsplit := distFunc_add_half_le (show ∀ᵐ x : TorusHH n,
      ‖czExtendHH D f x - D.eval (hg k) x‖ ≤
        ‖u M x - czExtendHH D f x‖ + ‖u M x - D.eval (hg k) x‖ from Eventually.of_forall fun x => by
    rw [show czExtendHH D f x - D.eval (hg k) x =
      -(u M x - czExtendHH D f x) + (u M x - D.eval (hg k) x) by abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg])) ε
  let d_k : TorusHH n → H₁ := czTruncVec f (idx M) - g k
  have hd_k : MemLp d_k 2 volume :=
    (czTruncVec_memLp_two hf.aestronglyMeasurable (idx M)).sub (hg k)
  have hd_eq : (fun x => u M x - D.eval (hg k) x) =ᵐ[volume] D.eval hd_k := by
    dsimp [u, HormanderDataHH.eval]
    rw [← show D.op ((czTruncVec_memLp_two hf.aestronglyMeasurable (idx M)).toLp
        (czTruncVec f (idx M))) - D.op ((hg k).toLp (g k)) = D.op (hd_k.toLp d_k) from by
      rw [← map_sub, ← MemLp.toLp_sub]]
    exact (Lp.coeFn_sub _ _).symm
  have hd_l1 : ∫ x, ‖d_k x‖ ≤ η₂.toReal / C := by
    have htr : ∫ x, ‖d_k x‖ ≤ (∫ x, ‖f x - czTruncVec f (idx M) x‖) +
        ∫ x, ‖f x - g k x‖ := integral_norm_sub_triHH hf
      (memLp_one_iff_integrable.mp
        ((czTruncVec_memLp_two hf.aestronglyMeasurable (idx M)).mono_exponent one_le_two))
      (memLp_one_iff_integrable.mp ((hg k).mono_exponent one_le_two))
    have : η₂.toReal / (2 * C) + η₂.toReal / (2 * C) = η₂.toReal / C := by
      have := hC_pos.ne'; field_simp; ring
    linarith
  have h2 : distFunc volume (fun x => u M x - D.eval (hg k) x) (ε / 2) ≤ η₂ := by
    rw [distFunc_congr_ae hd_eq]
    refine (cz_weak_one_of_memLp_twoHH D hd_k (half_pos hε)).trans ?_
    rw [← ENNReal.ofReal_toReal hη₂_top]; refine ENNReal.ofReal_le_ofReal ?_
    calc czWeakConstHH n * (D.A + D.B) * (∫ x, ‖d_k x‖) / (ε / 2)
        = (czWeakConstHH n * (D.A + D.B) / (ε / 2)) * ∫ x, ‖d_k x‖ := by ring
      _ ≤ C * (η₂.toReal / C) := mul_le_mul (by dsimp [C]; linarith) hd_l1
          (integral_nonneg fun _ => norm_nonneg _) hC_pos.le
      _ = η₂.toReal := mul_div_cancel₀ _ hC_pos.ne'
  exact (hsplit.trans (add_le_add (hm M (le_max_left _ _)) h2)).trans_eq (ENNReal.add_halves η)

theorem czExtendHH_ae_eq_op (D : HormanderDataHH n H₁ H₂) {f : UnitAddTorus (Fin n) → H₁}
    (hf : MemLp f 2 volume) : czExtendHH D f =ᵐ[volume] D.eval hf :=
  ae_eq_of_forall_distFunc_sub_eq_zeroHH fun ε hε =>
    tendsto_nhds_unique tendsto_const_nhds
      (czExtendHH_tendsto_measure D (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two))
        (g := fun _ => f) (fun _ => hf) (by simp) hε)

theorem czExtendHH_weakType_one (D : HormanderDataHH n H₁ H₂) :
    WeakType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtendHH D) 1
      (czWeakConstHH n * (D.A + D.B)) :=
  weakType_one_of_integral (mul_nonneg (czWeakConstHH_pos n).le (add_nonneg D.hA D.hB))
    fun _f hf _lam hlam =>
      let hf1 := memLp_one_iff_integrable.mp hf
      cz_weak_one_of_approxHH D hf1 hlam fun _ hε =>
        czExtendHH_tendsto_measure D hf1 (czTruncVec_memLp_two hf1.aestronglyMeasurable)
          (czTruncVec_tendsto_L1 hf1) hε

private theorem czExtendHH_linear_comb_ae (D : HormanderDataHH n H₁ H₂) (a b : ℂ)
    {f g : TorusHH n → H₁} (hf : Integrable f volume) (hg : Integrable g volume) :
    czExtendHH D (a • f + b • g) =ᵐ[volume] fun x => a • czExtendHH D f x + b • czExtendHH D g x :=
  by
    refine ae_eq_of_forall_distFunc_sub_eq_zeroHH fun ε hε => le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_; rw [zero_add]
    have hη3 : 0 < (η : ℝ≥0∞) / 3 := ENNReal.div_pos (ENNReal.coe_pos.mpr hη).ne' (by norm_num)
    have hfk2 := czTruncVec_memLp_two hf.aestronglyMeasurable
    have hgk2 := czTruncVec_memLp_two hg.aestronglyMeasurable
    have hcomb2 : ∀ k, MemLp (a • czTruncVec f k + b • czTruncVec g k) 2 volume := fun k =>
      ((hfk2 k).const_smul a).add ((hgk2 k).const_smul b)
    have hfg_conv : Filter.Tendsto (fun k =>
        ∫ x, ‖(a • f + b • g) x - (a • czTruncVec f k + b • czTruncVec g k) x‖)
        Filter.atTop (𝓝 0) := by
      have hlim0 : Filter.Tendsto
          (fun k => ‖a‖ * (∫ x, ‖f x - czTruncVec f k x‖) + ‖b‖ * ∫ x, ‖g x - czTruncVec g k x‖)
          Filter.atTop (𝓝 0) := by
        simpa using ((czTruncVec_tendsto_L1 hf).const_mul ‖a‖).add
          ((czTruncVec_tendsto_L1 hg).const_mul ‖b‖)
      refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) hlim0
      have hi1 : Integrable (fun x => ‖f x - czTruncVec f k x‖) volume :=
        (hf.sub (memLp_one_iff_integrable.mp ((hfk2 k).mono_exponent one_le_two))).norm
      have hi2 : Integrable (fun x => ‖g x - czTruncVec g k x‖) volume :=
        (hg.sub (memLp_one_iff_integrable.mp ((hgk2 k).mono_exponent one_le_two))).norm
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
      refine integral_mono (((hf.smul a).add (hg.smul b)).sub
        (memLp_one_iff_integrable.mp ((hcomb2 k).mono_exponent one_le_two))).norm
        ((hi1.const_mul _).add (hi2.const_mul _)) fun x => ?_
      rw [show (a • f + b • g) x - (a • czTruncVec f k + b • czTruncVec g k) x =
        a • (f x - czTruncVec f k x) + b • (g x - czTruncVec g k x) by
          simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    obtain ⟨K1, hK1⟩ := ENNReal.tendsto_atTop_zero.mp (czExtendHH_tendsto_measure D
      ((hf.smul a).add (hg.smul b)) hcomb2 hfg_conv (by positivity : 0 < ε / 3)) _ hη3
    obtain ⟨K2, hK2⟩ := ENNReal.tendsto_atTop_zero.mp (czExtendHH_tendsto_measure D hf hfk2
      (czTruncVec_tendsto_L1 hf) (by positivity : 0 < ε / 3 / (‖a‖ + 1))) _ hη3
    obtain ⟨K3, hK3⟩ := ENNReal.tendsto_atTop_zero.mp (czExtendHH_tendsto_measure D hg hgk2
      (czTruncVec_tendsto_L1 hg) (by positivity : 0 < ε / 3 / (‖b‖ + 1))) _ hη3
    let k : ℕ := max K1 (max K2 K3)
    have hlin : D.eval (hcomb2 k) =ᵐ[volume]
        fun x => a • D.eval (hfk2 k) x + b • D.eval (hgk2 k) x := by
      dsimp [HormanderDataHH.eval]
      rw [show D.op ((hcomb2 k).toLp (a • czTruncVec f k + b • czTruncVec g k)) =
          a • D.op ((hfk2 k).toLp (czTruncVec f k)) +
            b • D.op ((hgk2 k).toLp (czTruncVec g k)) from by
          rw [← map_smul, ← map_smul, ← map_add, ← MemLp.toLp_const_smul,
            ← MemLp.toLp_const_smul, ← MemLp.toLp_add]]
      filter_upwards [Lp.coeFn_add (a • D.op ((hfk2 k).toLp (czTruncVec f k)))
        (b • D.op ((hgk2 k).toLp (czTruncVec g k))),
        Lp.coeFn_smul a (D.op ((hfk2 k).toLp (czTruncVec f k))),
        Lp.coeFn_smul b (D.op ((hgk2 k).toLp (czTruncVec g k)))] with x h1 h2 h3
      simp only [h1, Pi.add_apply, h2, h3, Pi.smul_apply]
    let err1 : TorusHH n → H₂ := fun x => czExtendHH D (a • f + b • g) x - D.eval (hcomb2 k) x
    let err2 : TorusHH n → H₂ := fun x => a • (czExtendHH D f x - D.eval (hfk2 k) x)
    let err3 : TorusHH n → H₂ := fun x => b • (czExtendHH D g x - D.eval (hgk2 k) x)
    have hsp1 := distFunc_add_le (show ∀ᵐ x : TorusHH n,
        ‖czExtendHH D (a • f + b • g) x - (a • czExtendHH D f x + b • czExtendHH D g x)‖ ≤
          ‖err1 x‖ + ‖err2 x + err3 x‖ from by
      filter_upwards [hlin] with x hx
      rw [show czExtendHH D (a • f + b • g) x - (a • czExtendHH D f x + b • czExtendHH D g x) =
        err1 x - (err2 x + err3 x) from by
          dsimp [err1, err2, err3]; rw [hx, smul_sub, smul_sub]; abel]
      exact norm_sub_le _ _) (ε / 3) (2 * ε / 3)
    rw [show ε / 3 + 2 * ε / 3 = ε by ring] at hsp1
    have hsp2 := distFunc_add_le
      (show ∀ᵐ x : TorusHH n, ‖err2 x + err3 x‖ ≤ ‖err2 x‖ + ‖err3 x‖ from
        Eventually.of_forall fun x => norm_add_le (err2 x) (err3 x)) (ε / 3) (ε / 3)
    rw [show ε / 3 + ε / 3 = 2 * ε / 3 by ring] at hsp2
    have hle_smul : ∀ (c : ℂ) (v : TorusHH n → H₂),
        distFunc volume (fun x => c • v x) (ε / 3) ≤ distFunc volume v (ε / 3 / (‖c‖ + 1)) :=
      fun c v => measure_mono fun x hx => by
        simp only [Set.mem_ofPred_eq, norm_smul] at hx ⊢; rw [div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (v x)]
    calc distFunc volume (fun x =>
            czExtendHH D (a • f + b • g) x - (a • czExtendHH D f x + b • czExtendHH D g x)) ε
        ≤ (η : ℝ≥0∞) / 3 + ((η : ℝ≥0∞) / 3 + (η : ℝ≥0∞) / 3) :=
          (hsp1.trans (add_le_add le_rfl hsp2)).trans (add_le_add (hK1 k (le_max_left _ _))
            (add_le_add ((hle_smul a _).trans (hK2 k (le_trans (le_max_left _ _)
                (le_max_right _ _))))
              ((hle_smul b _).trans (hK3 k (le_trans (le_max_right _ _)
                (le_max_right _ _))))))
      _ = (η : ℝ≥0∞) := by
          rw [← add_assoc, ENNReal.div_add_div_same, ENNReal.div_add_div_same,
            show (η : ℝ≥0∞) + (η : ℝ≥0∞) + (η : ℝ≥0∞) = (η : ℝ≥0∞) * 3 by ring,
            ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

theorem czExtendHH_unique (D : HormanderDataHH n H₁ H₂)
    (S : (UnitAddTorus (Fin n) → H₁) → (UnitAddTorus (Fin n) → H₂))
    (hS_L2 : ∀ (g : UnitAddTorus (Fin n) → H₁) (hg : MemLp g 2 volume), S g =ᵐ[volume] D.eval hg)
    (hS_cont : ∀ (f : UnitAddTorus (Fin n) → H₁), Integrable f volume →
      ∀ (g : ℕ → UnitAddTorus (Fin n) → H₁), (∀ k, MemLp (g k) 2 volume) →
      Filter.Tendsto (fun k => ∫ x, ‖f x - g k x‖) Filter.atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun k => distFunc volume (fun x => S f x - S (g k) x) ε)
          Filter.atTop (𝓝 0))
    {f : UnitAddTorus (Fin n) → H₁} (hf : Integrable f volume) : S f =ᵐ[volume] czExtendHH D f := by
  refine ae_eq_of_forall_distFunc_sub_eq_zeroHH fun ε hε => le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_; rw [zero_add]
  have hη2 : 0 < (η : ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.mpr hη).ne' (by norm_num)
  have hfk2 := czTruncVec_memLp_two hf.aestronglyMeasurable
  obtain ⟨K1, hK1⟩ := ENNReal.tendsto_atTop_zero.mp
    (hS_cont f hf (fun k => czTruncVec f k) hfk2 (czTruncVec_tendsto_L1 hf)
      (ε / 2) (half_pos hε)) _ hη2
  obtain ⟨K2, hK2⟩ := ENNReal.tendsto_atTop_zero.mp
    (czExtendHH_tendsto_measure D hf hfk2 (czTruncVec_tendsto_L1 hf) (half_pos hε)) _ hη2
  let k : ℕ := max K1 K2
  have htri : ∀ᵐ x : TorusHH n, ‖S f x - czExtendHH D f x‖ ≤
      ‖S f x - S (czTruncVec f k) x‖ + ‖czExtendHH D f x - D.eval (hfk2 k) x‖ := by
    filter_upwards [hS_L2 (czTruncVec f k) (hfk2 k)] with x hx
    rw [show S f x - czExtendHH D f x =
      (S f x - S (czTruncVec f k) x) - (czExtendHH D f x - D.eval (hfk2 k) x) by rw [hx]; abel]
    exact norm_sub_le _ _
  exact ((distFunc_add_half_le htri ε).trans
    (add_le_add (hK1 k (le_max_left _ _)) (hK2 k (le_max_right _ _)))).trans_eq
    (ENNReal.add_halves _)

theorem czExtendHH_strongType_two (D : HormanderDataHH n H₁ H₂) :
    StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtendHH D) 2 (D.A + D.B) := by
  refine ⟨add_nonneg D.hA D.hB, fun f hf => ?_⟩
  rw [eLpNorm_congr_ae (czExtendHH_ae_eq_op D hf)]
  calc eLpNorm (D.eval hf) 2 volume
      ≤ ENNReal.ofReal D.A * eLpNorm f 2 volume := by
        rw [← eLpNorm_congr_ae hf.coeFn_toLp]; exact op_eLpNorm_two_leHH D (hf.toLp f)
    _ ≤ ENNReal.ofReal (D.A + D.B) * eLpNorm f 2 volume := by gcongr; linarith [D.hB]

theorem czExtendHH_strongType_le_two (D : HormanderDataHH n H₁ H₂) {p : ℝ≥0∞} (hp₁ : 1 < p)
    (hp₂ : p ≤ 2) :
    StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtendHH D) p
      (czStrongConstHH n p * (D.A + D.B)) := by
  rcases eq_or_lt_of_le hp₂ with rfl | hlt2
  · simpa [czStrongConstHH] using czExtendHH_strongType_two D
  have hsub : IsSublinearOn ℂ (volume : Measure (TorusHH n))
      (lpSumDomain volume 1 2) (czExtendHH D) := by
    have h1 : ∀ f : TorusHH n → H₁, f ∈ lpSumDomain (volume : Measure (TorusHH n)) (1 : ℝ≥0∞) 2 →
        Integrable f volume := by
      rintro f ⟨_, _, hf₀, hf₁, rfl⟩
      exact (memLp_one_iff_integrable.mp hf₀).add
        (memLp_one_iff_integrable.mp (hf₁.mono_exponent one_le_two))
    exact isSublinearOn_of_ae_linear
      (fun f hf g hg => (czExtendHH_linear_comb_ae D 1 1 (h1 f hf) (h1 g hg)).mono fun x hx => by
        simpa using hx)
      (fun c f hf => (czExtendHH_linear_comb_ae D c 0 (h1 f hf)
        (integrable_zero _ _ _)).mono fun x hx => by simpa using hx)
  have hst := marcinkiewicz_strongType (𝕜 := ℂ) (p₀ := 1) (p₁ := 2) (p := p)
    (M₀ := czWeakConstHH n * (D.A + D.B)) (M₁ := D.A + D.B) le_rfl hp₁ hlt2 hsub
    (czExtendHH_weakType_one D) ((czExtendHH_strongType_two D).weakType (by norm_num))
    (fun _ hf => czExtendHH_aestronglyMeasurable D
      (memLp_one_iff_integrable.mp (hf.mono_exponent hp₁.le)))
  rwa [show marcinkiewiczConst 1 2 p * (czWeakConstHH n * (D.A + D.B)) ^ (1 - interpTheta 1 2 p) *
      (D.A + D.B) ^ interpTheta 1 2 p = czStrongConstHH n p * (D.A + D.B) from by
    have hθ := interpTheta_lt_one (p₀ := 1) (p₁ := 2) (p := p) le_rfl hp₁ hlt2
    have hAB := add_nonneg D.hA D.hB
    rw [Real.mul_rpow (czWeakConstHH_pos n).le hAB, mul_assoc, mul_assoc,
      show (D.A + D.B) ^ (1 - interpTheta 1 2 p) * (D.A + D.B) ^ interpTheta 1 2 p =
        D.A + D.B from by
          by_cases h0 : D.A + D.B = 0
          · rw [h0, Real.zero_rpow (by linarith), zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne hAB (Ne.symm h0)), sub_add_cancel, Real.rpow_one],
      show czStrongConstHH n p =
        marcinkiewiczConst 1 2 p * (czWeakConstHH n) ^ (1 - interpTheta 1 2 p)
        by simp [czStrongConstHH, hlt2.ne, hlt2]]; ring] at hst

/-- Adjoint Hilbert-to-Hilbert Hörmander operator `T^* : L²(𝕋ⁿ; H₂) → L²(𝕋ⁿ; H₁)` with kernel
`K^*(x) = (K(-x))^*` and identical constants `A, B`. -/
def HormanderDataHH.adjoint (D : HormanderDataHH n H₁ H₂) : HormanderDataHH n H₂ H₁ where
  op := ContinuousLinearMap.adjoint D.op
  kernel := fun x => ContinuousLinearMap.adjoint (D.kernel (-x))
  A := D.A; B := D.B; hA := D.hA; hB := D.hB
  op_norm_le := by rw [ContinuousLinearMap.adjoint.norm_map]; exact D.op_norm_le
  kernel_meas :=
    ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable
      (D.kernel_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_neg volume).quasiMeasurePreserving)
  kernel_loc_int := fun δ hδ => by
    let S : Set (TorusHH n) := {x | δ ≤ torusDist x 0}
    have hcomp : IntegrableOn (fun x => D.kernel (-x)) S volume := by
      have h := ((Measure.measurePreserving_neg
        (volume : Measure (TorusHH n))).integrableOn_comp_preimage
        (MeasurableEquiv.neg _).measurableEmbedding (f := D.kernel)).mpr (D.kernel_loc_int δ hδ)
      rwa [show Neg.neg ⁻¹' S = S from by ext x; simp [S, torusDist]] at h
    exact hcomp.norm.mono'
      (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hcomp.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [ContinuousLinearMap.adjoint.norm_map])
  kernel_repr := fun f hf => by
    let U : Set (TorusHH n) := (closure (Function.support f))ᶜ
    have hU_open : IsOpen U := isClosed_closure.isOpen_compl
    have hf2 : MemLp f 2 volume := hf.mono_exponent le_top
    let lhs : TorusHH n → H₁ := (ContinuousLinearMap.adjoint D.op (hf2.toLp f) : TorusHH n → H₁)
    let rhs : TorusHH n → H₁ := fun y =>
      ∫ x, ContinuousLinearMap.adjoint (D.kernel (-(y - x))) (f x)
    have hball_ae : ∀ (z : TorusHH n) (r : ℝ), 0 < r → torusClosedBall z (2 * r) ⊆ U →
        ∀ᵐ y ∂(volume.restrict (torusBall z r)), lhs y = rhs y := fun z r hr hcl_sub => by
      let B : Set (TorusHH n) := torusBall z r
      have hB_meas : MeasurableSet B := measurableSet_torusBall z r
      have hdist_r : ∀ x ∈ closure (Function.support f), ∀ y ∈ B, r ≤ torusDist x y :=
        fun x hx y hy => by
          have hx_out : 2 * r < torusDist x z := by
            by_contra hle; exact hcl_sub (not_lt.mp hle) hx
          linarith [torusDist_triangle x y z, show torusDist y z < r from hy]
      have hK_prod : Integrable (fun p : TorusHH n × TorusHH n =>
          ContinuousLinearMap.adjoint (D.kernel (p.1 - p.2)) (f p.1))
          ((volume : Measure (TorusHH n)).prod (volume.restrict B)) := by
        let Mf : ℝ := (eLpNorm f ∞ volume).toReal
        have hmeas_adj : AEStronglyMeasurable
            (fun p : TorusHH n × TorusHH n => ContinuousLinearMap.adjoint (D.kernel (p.1 - p.2)))
            ((volume : Measure (TorusHH n)).prod volume) :=
          ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable
            (kernel_sub_aestronglyMeasurableHH D)
        have hmeas_prod : AEStronglyMeasurable
            (fun p : TorusHH n × TorusHH n =>
              ContinuousLinearMap.adjoint (D.kernel (p.1 - p.2)) (f p.1))
            ((volume : Measure (TorusHH n)).prod (volume.restrict B)) :=
          (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
            (hmeas_adj.prodMk (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst))).mono_measure
            (Measure.prod_mono le_rfl Measure.restrict_le_self)
        refine ⟨hmeas_prod, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas_prod.eNorm]
        have hslice : ∀ y ∈ B, ∫⁻ x,
            ‖ContinuousLinearMap.adjoint (D.kernel (x - y)) (f x)‖ₑ ≤
            ENNReal.ofReal Mf * ∫⁻ u in {u | r ≤ torusDist u 0}, ‖D.kernel u‖ₑ := fun y hy => by
          have hmp := measurePreserving_sub_right (volume : Measure (TorusHH n)) y
          calc ∫⁻ x, ‖ContinuousLinearMap.adjoint (D.kernel (x - y)) (f x)‖ₑ
              ≤ ENNReal.ofReal Mf * ∫⁻ x,
                  {u | r ≤ torusDist u 0}.indicator (fun u => ‖D.kernel u‖ₑ) (x - y) :=
                (lintegral_mono_ae (by
                  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hxM
                  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hxM
                  by_cases hx0 : f x = 0
                  · simp [hx0]
                  · have hxy_ge : r ≤ torusDist (x - y) 0 := by
                      simpa [torusDist] using hdist_r x (subset_closure hx0) y hy
                    rw [Set.indicator_of_mem hxy_ge, ← ofReal_norm, ← ofReal_norm,
                      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
                    refine ENNReal.ofReal_le_ofReal ?_
                    calc ‖ContinuousLinearMap.adjoint (D.kernel (x - y)) (f x)‖
                        ≤ ‖ContinuousLinearMap.adjoint (D.kernel (x - y))‖ * ‖f x‖ :=
                          ContinuousLinearMap.le_opNorm
                            (ContinuousLinearMap.adjoint (D.kernel (x - y))) (f x)
                      _ = ‖D.kernel (x - y)‖ * ‖f x‖ := by
                          rw [ContinuousLinearMap.adjoint.norm_map]
                      _ ≤ Mf * ‖D.kernel (x - y)‖ := by
                          rw [mul_comm]
                          exact mul_le_mul_of_nonneg_right
                            (by simpa [Mf, toReal_eNorm] using
                              ENNReal.toReal_mono hf.eLpNorm_ne_top hxM) (norm_nonneg _))).trans_eq
                  (lintegral_const_mul'' _ (((D.kernel_meas.eNorm).indicator
                    (measurableSet_torusDist_geHH r)).comp_quasiMeasurePreserving
                    hmp.quasiMeasurePreserving))
            _ = ENNReal.ofReal Mf * ∫⁻ u in {u | r ≤ torusDist u 0}, ‖D.kernel u‖ₑ := by
                rw [hmp.lintegral_comp_emb (MeasurableEquiv.subRight y).measurableEmbedding _,
                  lintegral_indicator (measurableSet_torusDist_geHH r) _]
        calc ∫⁻ y in B, ∫⁻ x, ‖ContinuousLinearMap.adjoint (D.kernel (x - y)) (f x)‖ₑ
            ≤ ∫⁻ _ in B, ENNReal.ofReal Mf * ∫⁻ u in {u | r ≤ torusDist u 0}, ‖D.kernel u‖ₑ :=
              setLIntegral_mono_ae' hB_meas (Eventually.of_forall hslice)
          _ = ENNReal.ofReal Mf * (∫⁻ u in {u | r ≤ torusDist u 0}, ‖D.kernel u‖ₑ) * volume B :=
              by rw [setLIntegral_const]
          _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (D.kernel_loc_int r hr).hasFiniteIntegral) (measure_lt_top volume B)
      have hrhs_int : IntegrableOn rhs B volume := by
        have h : rhs = fun y => ∫ x, ContinuousLinearMap.adjoint (D.kernel (x - y)) (f x) :=
          funext fun y => integral_congr_ae (Eventually.of_forall fun _ => by simp [neg_sub])
        rw [h]; exact hK_prod.integral_prod_right
      have hlhs_int : IntegrableOn lhs B volume :=
        (memLp_one_iff_integrable.mp ((Lp.memLp _).mono_exponent one_le_two)).integrableOn
      have hinner_eq : ∀ (v : H₁) (s : Set (TorusHH n)), MeasurableSet s →
          (volume.restrict B) s < ⊤ →
          ∫ y in s, ⟪lhs y, v⟫_ℂ ∂(volume.restrict B) =
            ∫ y in s, ⟪rhs y, v⟫_ℂ ∂(volume.restrict B) := fun v s hs _ => by
        let t : Set (TorusHH n) := s ∩ B; have ht_meas : MeasurableSet t := hs.inter hB_meas
        let g : TorusHH n → H₁ := t.indicator (fun _ => v)
        have hg_top : MemLp g ∞ volume := (memLp_const v).indicator ht_meas.nullMeasurableSet
        have hg2 : MemLp g 2 volume := hg_top.mono_exponent le_top
        have hsupp_f_sub : closure (Function.support f) ⊆ (closure (Function.support g))ᶜ := by
          intro x hx hxg
          have hx_out : 2 * r < torusDist x z := by
            by_contra hle; exact hcl_sub (not_lt.mp hle) hx
          have hx_in : torusDist x z ≤ r :=
            closure_minimal (fun y hy => torusBall_subset_torusClosedBall
              ((by by_contra hnot; exact hy (Set.indicator_of_notMem hnot _) : y ∈ t)).2)
              (isClosed_torusClosedBall z r) hxg
          linarith
        have hinner_adj := ContinuousLinearMap.adjoint_inner_left D.op (hg2.toLp g) (hf2.toLp f)
        rw [L2.inner_def, L2.inner_def] at hinner_adj
        have hlhs_eq : ∫ y, ⟪lhs y, (hg2.toLp g : TorusHH n → H₁) y⟫_ℂ =
            ∫ y in s, ⟪lhs y, v⟫_ℂ ∂(volume.restrict B) := by
          rw [Measure.restrict_restrict hs, ← integral_indicator ht_meas]
          refine integral_congr_ae ?_; filter_upwards [hg2.coeFn_toLp] with y hy
          rw [hy]; by_cases hyt : y ∈ t <;> simp [g, hyt]
        have hDg_repr : ∀ᵐ x ∂(volume.restrict (closure (Function.support f))),
            D.eval hg2 x = ∫ y in t, D.kernel (x - y) v := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsupp_f_sub
            (D.kernel_repr g hg_top)] with x hx
          dsimp only [HormanderDataHH.eval]; rw [hx, ← integral_indicator ht_meas]
          exact integral_congr_ae (Eventually.of_forall fun y => by
            by_cases hyt : y ∈ t <;> simp [g, hyt])
        have hrhs_eq : ∫ x, ⟪(hf2.toLp f : TorusHH n → H₂) x, D.eval hg2 x⟫_ℂ =
            ∫ y in s, ⟪rhs y, v⟫_ℂ ∂(volume.restrict B) := by
          have hsupp0 : ∀ x, x ∉ closure (Function.support f) → f x = 0 := fun x hx => by
            by_contra hne; exact hx (subset_closure hne)
          have hKt : Integrable (Function.uncurry fun x y : TorusHH n =>
              ContinuousLinearMap.adjoint (D.kernel (x - y)) (f x))
              ((volume : Measure (TorusHH n)).prod (volume.restrict t)) :=
            hK_prod.mono_measure (Measure.prod_mono le_rfl
              (Measure.restrict_mono (show t ⊆ B from Set.inter_subset_right) le_rfl))
          have hKt_in : Integrable (Function.uncurry fun x y : TorusHH n =>
              ⟪f x, D.kernel (x - y) v⟫_ℂ)
              ((volume : Measure (TorusHH n)).prod (volume.restrict t)) := by
            have h := (innerSL ℂ v).integrable_comp hKt
            have hconj := Complex.conjCLE.toContinuousLinearMap.integrable_comp h
            refine hconj.congr (Eventually.of_forall fun p => ?_)
            change (starRingEnd ℂ)
              ⟪v, ContinuousLinearMap.adjoint (D.kernel (p.1 - p.2)) (f p.1)⟫_ℂ = _
            rw [inner_conj_symm, ContinuousLinearMap.adjoint_inner_left]; rfl
          have h12 : ∫ x, ⟪(hf2.toLp f : TorusHH n → H₂) x, D.eval hg2 x⟫_ℂ =
              ∫ x, ∫ y in t, ⟪f x, D.kernel (x - y) v⟫_ℂ := by
            have h1 : ∫ x, ⟪(hf2.toLp f : TorusHH n → H₂) x, D.eval hg2 x⟫_ℂ =
                ∫ x in closure (Function.support f), ⟪f x, D.eval hg2 x⟫_ℂ := by
              rw [← integral_indicator isClosed_closure.measurableSet]
              refine integral_congr_ae ?_; filter_upwards [hf2.coeFn_toLp] with x hx
              rw [hx]; by_cases hxf : x ∈ closure (Function.support f)
              · simp [Set.indicator_of_mem hxf]
              · simp [Set.indicator_of_notMem hxf, hsupp0 x hxf]
            rw [h1, setIntegral_congr_ae (g := fun x => ∫ y in t, ⟪f x, D.kernel (x - y) v⟫_ℂ)
                isClosed_closure.measurableSet
                (by filter_upwards [(ae_restrict_iff' isClosed_closure.measurableSet).mp hDg_repr]
                      with x hx hxf
                    rw [hx hxf]
                    have hxKint : IntegrableOn (fun y => D.kernel (x - y) v) t volume := by
                      have hsub : (fun y => x - y) '' t ⊆
                          {u : TorusHH n | r ≤ torusDist u 0} := by
                        rintro _ ⟨y, hy, rfl⟩; simp only [Set.mem_ofPred_eq]
                        simpa [torusDist] using hdist_r x hxf y hy.2
                      have hmp : MeasurePreserving (fun y : TorusHH n => x - y) volume volume := by
                        rw [show (fun y : TorusHH n => x - y) = (fun w => x + w) ∘ Neg.neg from
                          funext fun y => sub_eq_add_neg x y]
                        exact (measurePreserving_add_left (volume : Measure (TorusHH n)) x).comp
                          (Measure.measurePreserving_neg volume)
                      have hpre : (fun y => x - y) ⁻¹' ((fun y => x - y) '' t) = t := by
                        ext y; simp only [Set.mem_preimage, Set.mem_image]
                        exact ⟨fun ⟨w, hw, hwy⟩ => by
                          rwa [← show w = y by
                            simpa [sub_sub_cancel] using congrArg (fun q => x - q) hwy],
                          fun hy => ⟨y, hy, rfl⟩⟩
                      have hKc := (hmp.integrableOn_comp_preimage
                        (MeasurableEquiv.subLeft x).measurableEmbedding (f := D.kernel)).mpr
                        ((D.kernel_loc_int r hr).mono_set hsub)
                      rw [hpre] at hKc
                      exact ((ContinuousLinearMap.apply ℂ H₂ v).integrable_comp hKc)
                    simpa [innerSL_apply_apply] using
                      ((innerSL ℂ (f x)).integral_comp_comm hxKint).symm),
              ← integral_indicator isClosed_closure.measurableSet]
            exact integral_congr_ae (Eventually.of_forall fun x => by
              by_cases hxf : x ∈ closure (Function.support f) <;> simp [hxf, hsupp0])
          rw [h12, integral_integral_swap hKt_in, Measure.restrict_restrict hs]
          refine setIntegral_congr_ae ht_meas ?_
          filter_upwards [(ae_restrict_iff' ht_meas).mp hKt.prod_left_ae] with y hyint hyt
          have hpull : ⟪rhs y, v⟫_ℂ =
              ∫ x, ⟪ContinuousLinearMap.adjoint (D.kernel (x - y)) (f x), v⟫_ℂ := by
            have h := (innerSL ℂ v).integral_comp_comm (hyint hyt)
            have hcon : ∫ x, ⟪v, ContinuousLinearMap.adjoint (D.kernel (x - y)) (f x)⟫_ℂ =
                ⟪v, rhs y⟫_ℂ := by
              have : rhs y = ∫ x, ContinuousLinearMap.adjoint (D.kernel (x - y)) (f x) :=
                integral_congr_ae (Eventually.of_forall fun _ => by simp [neg_sub])
              rw [this]; exact h
            have hstar := congrArg (starRingEnd ℂ) hcon
            rw [inner_conj_symm, ← integral_conj] at hstar
            exact hstar.symm.trans (integral_congr_ae (Eventually.of_forall fun _ =>
              inner_conj_symm _ _))
          rw [hpull]
          exact integral_congr_ae (Eventually.of_forall fun x => by
            dsimp only; rw [ContinuousLinearMap.adjoint_inner_left])
        rw [← hlhs_eq, ← hrhs_eq]; exact hinner_adj
      have hset_vec : ∀ s : Set (TorusHH n), MeasurableSet s → (volume.restrict B) s < ⊤ →
          ∫ y in s, lhs y ∂(volume.restrict B) = ∫ y in s, rhs y ∂(volume.restrict B) :=
        fun s hs hsf => ext_inner_left ℂ fun v => by
          have hl := (innerSL ℂ v).integral_comp_comm
            (hlhs_int.integrableOn (s := s) (μ := volume.restrict B))
          have hr' := (innerSL ℂ v).integral_comp_comm
            (hrhs_int.integrableOn (s := s) (μ := volume.restrict B))
          change ∫ y in s, ⟪v, lhs y⟫_ℂ ∂(volume.restrict B) =
            ⟪v, ∫ y in s, lhs y ∂(volume.restrict B)⟫_ℂ at hl
          change ∫ y in s, ⟪v, rhs y⟫_ℂ ∂(volume.restrict B) =
            ⟪v, ∫ y in s, rhs y ∂(volume.restrict B)⟫_ℂ at hr'
          have hst := congrArg (starRingEnd ℂ) (hinner_eq v s hs hsf)
          rw [← integral_conj, ← integral_conj] at hst
          have h1 : ∫ y in s, ⟪v, lhs y⟫_ℂ ∂(volume.restrict B) =
              ∫ y in s, ⟪v, rhs y⟫_ℂ ∂(volume.restrict B) := by
            simpa only [inner_conj_symm] using hst
          rw [← hl, ← hr']; exact h1
      exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume.restrict B)
        (fun _ _ _ => hlhs_int.integrableOn) (fun _ _ _ => hrhs_int.integrableOn) hset_vec
    let ℬ : Set (Set (TorusHH n)) :=
      {V | ∃ (z : TorusHH n) (r : ℝ), 0 < r ∧ torusClosedBall z (2 * r) ⊆ U ∧ V = torusBall z r}
    have hℬ_cov : U ⊆ ⋃₀ ℬ := fun x hx => by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
      exact ⟨torusBall x (δ / 3), ⟨x, δ / 3, by positivity, fun y hy =>
        hball (lt_of_le_of_lt ((dist_le_torusDist y x).trans hy) (by linarith)), rfl⟩,
        mem_torusBall_self x (by positivity)⟩
    obtain ⟨𝒞, h𝒞_count, h𝒞_sub, h𝒞_cov⟩ := TopologicalSpace.isOpen_sUnion_countable ℬ
      (by rintro _ ⟨z, r, _, _, rfl⟩; exact isOpen_torusBall z r)
    have hnull_U : volume ({y | lhs y ≠ rhs y} ∩ U) = 0 := by
      have hsub : {y | lhs y ≠ rhs y} ∩ U ⊆ ⋃ V ∈ 𝒞, ({y | lhs y ≠ rhs y} ∩ V) := fun y ⟨h1, h2⟩ =>
        by obtain ⟨V, hVC, hyV⟩ := Set.mem_sUnion.mp ((hℬ_cov.trans h𝒞_cov.symm.subset) h2)
           exact Set.mem_biUnion hVC ⟨h1, hyV⟩
      refine measure_mono_null hsub ((measure_biUnion_null_iff h𝒞_count).mpr fun V hV => ?_)
      obtain ⟨z, r, hr, hcl, rfl⟩ := h𝒞_sub hV
      have hne : volume.restrict (torusBall z r) {y | lhs y ≠ rhs y} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hball_ae z r hr hcl
      rwa [Measure.restrict_apply' (measurableSet_torusBall z r)] at hne
    have hres : volume.restrict U {y | lhs y ≠ rhs y} = 0 := by
      rwa [Measure.restrict_apply' hU_open.measurableSet]
    simpa [Filter.EventuallyEq, ae_iff, lhs, rhs] using hres
  hormander_cond := fun y hy => by
    let S : Set (TorusHH n) := {x | 2 * torusDist y 0 ≤ torusDist x 0}
    let S' : Set (TorusHH n) := {u | 2 * torusDist (-y) 0 ≤ torusDist u 0}
    rw [show ∫ x in S, ‖ContinuousLinearMap.adjoint (D.kernel (-(x - y))) -
          ContinuousLinearMap.adjoint (D.kernel (-x))‖ =
        ∫ u in S', ‖D.kernel (u - (-y)) - D.kernel u‖ from by
      rw [← integral_indicator (measurableSet_torusDist_geHH _),
        ← integral_indicator (measurableSet_torusDist_geHH _),
        show S.indicator (fun x => ‖ContinuousLinearMap.adjoint (D.kernel (-(x - y))) -
            ContinuousLinearMap.adjoint (D.kernel (-x))‖) =
          (S'.indicator (fun u => ‖D.kernel (u - (-y)) - D.kernel u‖)) ∘ Neg.neg from
          funext fun x => by
            have hmem : x ∈ S ↔ -x ∈ S' := by simp [S, S', torusDist]
            by_cases hx : x ∈ S
            · rw [Set.indicator_of_mem hx, Function.comp_apply, Set.indicator_of_mem (hmem.mp hx),
                ← map_sub, ContinuousLinearMap.adjoint.norm_map]; congr 3; abel
            · rw [Set.indicator_of_notMem hx, Function.comp_apply,
                Set.indicator_of_notMem (mt hmem.mpr hx)]]
      exact (Measure.measurePreserving_neg volume).integral_comp
        (MeasurableEquiv.neg _).measurableEmbedding _]
    exact D.hormander_cond (-y) (neg_ne_zero.mpr hy)

/-- **Full Hilbert-to-Hilbert strong-type `(p, p)` for all `1 < p < ∞` by duality
(Theorem 0.4).** -/
theorem czExtendHH_strongType (D : HormanderDataHH n H₁ H₂)
    {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ∞) :
    StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtendHH D) p
      (czStrongConstHH n p * (D.A + D.B)) := by
  by_cases hp₂ : p ≤ 2
  · exact czExtendHH_strongType_le_two D hp₁ hp₂
  have h2lt : (2 : ℝ≥0∞) < p := not_le.mp hp₂
  let q : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 1))
  obtain ⟨hp_r, hq_toReal, hq₁, hq₂, hconj⟩ := conjExp_boundsHH h2lt hp_top
  have hq_nn : 0 ≤ q.toReal := by rw [hq_toReal]; exact div_nonneg (by linarith) (by linarith)
  have hC_eq : czStrongConstHH n p = czStrongConstHH n q := by
    unfold czStrongConstHH; simp [h2lt.ne', not_lt.mpr h2lt.le, hq₂.ne, hq₂, q]
  have hadj : StrongType (volume : Measure (TorusHH n)) volume (czExtendHH D.adjoint) q
      (czStrongConstHH n p * (D.A + D.B)) := by
    have h := czExtendHH_strongType_le_two D.adjoint hq₁ hq₂.le
    dsimp [HormanderDataHH.adjoint] at h; rwa [← hC_eq] at h
  refine ⟨mul_nonneg (czStrongConstHH_pos n hp₁ hp_top).le (add_nonneg D.hA D.hB), fun f hf => ?_⟩
  have hf2 : MemLp f 2 volume := hf.mono_exponent h2lt.le
  let h : TorusHH n → H₂ := D.eval hf2
  rw [eLpNorm_congr_ae (czExtendHH_ae_eq_op D hf2)]
  have htrunc_bound : ∀ m : ℕ, eLpNorm (czTruncVec h m) p volume ≤
      ENNReal.ofReal (czStrongConstHH n p * (D.A + D.B)) * eLpNorm f p volume := fun m => by
    classical
    let hm : TorusHH n → H₂ := czTruncVec h m
    have hhm_top : MemLp hm ∞ volume := czTruncVec_memLp_top (Lp.aestronglyMeasurable _) m
    have hhm_p : MemLp hm p volume := hhm_top.mono_exponent le_top
    let gm : TorusHH n → H₂ := fun x =>
      if hm x = 0 then 0 else (‖hm x‖ ^ (p.toReal - 2)) • hm x
    have hgm_norm : ∀ x, ‖gm x‖ = ‖hm x‖ ^ (p.toReal - 1) := fun x => by
      dsimp [gm]; split_ifs with h0
      · simp [h0, Real.zero_rpow (by linarith : p.toReal - 1 ≠ 0)]
      · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_add_one (norm_pos_iff.mpr h0).ne']; congr 1; ring
    have hgm_meas : AEStronglyMeasurable gm volume := by
      let k := hhm_top.aestronglyMeasurable.mk hm
      have hk := hhm_top.aestronglyMeasurable.stronglyMeasurable_mk
      have hsm : StronglyMeasurable (fun x =>
          if ‖k x‖ = 0 then (0 : H₂) else (‖k x‖ ^ (p.toReal - 2)) • k x) :=
        StronglyMeasurable.ite ((measurableSet_singleton 0).preimage hk.norm.measurable)
          stronglyMeasurable_const
          (((Real.continuous_rpow_const (by linarith : 0 ≤ p.toReal - 2)).comp_stronglyMeasurable
            hk.norm).smul hk)
      exact hsm.aestronglyMeasurable.congr (hhm_top.aestronglyMeasurable.ae_eq_mk.mono fun x hx =>
        by dsimp only [gm, k]; rw [hx]; by_cases h0 : k x = 0 <;> simp [norm_eq_zero])
    have hgm_top : MemLp gm ∞ volume := memLp_top_of_bound hgm_meas ((m : ℝ) ^ (p.toReal - 1))
      (Eventually.of_forall fun x => by
        rw [hgm_norm]
        exact Real.rpow_le_rpow (norm_nonneg _) (czTruncVec_norm_le h m x) (by linarith))
    have hgm2 : MemLp gm 2 volume := hgm_top.mono_exponent le_top
    have hgm_q : MemLp gm q volume := hgm_top.mono_exponent le_top
    have hinner_eq : ⟪D.op (hf2.toLp f), hgm2.toLp gm⟫_ℂ = ((∫ x, ‖hm x‖ ^ p.toReal : ℝ) : ℂ) := by
      change _ = Complex.ofRealCLM (∫ x, ‖hm x‖ ^ p.toReal)
      rw [L2.inner_def, ← Complex.ofRealCLM.integral_comp_comm
        (hhm_p.integrable_norm_rpow (lt_trans zero_lt_one hp₁).ne' hp_top.ne)]
      refine integral_congr_ae ?_; filter_upwards [hgm2.coeFn_toLp] with x hx
      rw [hx]; change ⟪h x, gm x⟫_ℂ = ((‖hm x‖ ^ p.toReal : ℝ) : ℂ); dsimp [gm, hm, czTruncVec]
      by_cases hle : ‖h x‖ ≤ (m : ℝ)
      · simp only [hle, ↓reduceIte]; by_cases h0 : h x = 0
        · simp [h0, Real.zero_rpow (by linarith : p.toReal ≠ 0)]
        · simp only [h0, ↓reduceIte]
          rw [show (‖h x‖ ^ (p.toReal - 2)) • h x =
              ((‖h x‖ ^ (p.toReal - 2) : ℝ) : ℂ) • h x from (Complex.coe_smul _ _).symm,
            inner_smul_right, inner_self_eq_norm_sq_to_K]
          have hreal : ‖h x‖ ^ (p.toReal - 2) * ‖h x‖ ^ (2 : ℕ) = ‖h x‖ ^ p.toReal := by
            rw [← Real.rpow_natCast ‖h x‖ 2, ← Real.rpow_add (norm_pos_iff.mpr h0),
              show p.toReal - 2 + (2 : ℕ) = p.toReal by push_cast; ring]
          simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
          exact congrArg Complex.ofReal hreal
      · simp [hle, Real.zero_rpow (by linarith : p.toReal ≠ 0)]
    have hdual := ContinuousLinearMap.adjoint_inner_right D.op (hf2.toLp f) (hgm2.toLp gm)
    rw [hinner_eq, L2.inner_def] at hdual
    have hTg_meas := czExtendHH_aestronglyMeasurable D.adjoint
      (memLp_one_iff_integrable.mp (hgm_q.mono_exponent hq₁.le))
    have hholder_lint : ∫⁻ x, ‖f x‖ₑ * ‖czExtendHH D.adjoint gm x‖ₑ ≤
        eLpNorm f p volume * eLpNorm (czExtendHH D.adjoint gm) q volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
        hf.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (lt_trans zero_lt_one hq₁).ne' (hq₂.trans_le le_top).ne hTg_meas]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf.aestronglyMeasurable.eNorm
        hTg_meas.eNorm
    have hint_prod : Integrable (fun x => ‖f x‖ * ‖czExtendHH D.adjoint gm x‖) volume :=
      ⟨hf.aestronglyMeasurable.norm.mul hTg_meas.norm, by
        rw [hasFiniteIntegral_iff_eNorm, show ∫⁻ x, ‖‖f x‖ * ‖czExtendHH D.adjoint gm x‖‖ₑ =
            ∫⁻ x, ‖f x‖ₑ * ‖czExtendHH D.adjoint gm x‖ₑ from lintegral_congr fun _ => by
              rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
                ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]]
        exact hholder_lint.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top
          (hadj.memLp hgm_q).eLpNorm_lt_top)⟩
    have hnorm_inner : ∫ x, ‖hm x‖ ^ p.toReal ≤ ∫ x, ‖f x‖ * ‖czExtendHH D.adjoint gm x‖ := by
      have hrew : ∫ x, ⟪(hf2.toLp f : TorusHH n → H₁) x,
            (ContinuousLinearMap.adjoint D.op (hgm2.toLp gm) : TorusHH n → H₁) x⟫_ℂ =
          ∫ x, ⟪f x, czExtendHH D.adjoint gm x⟫_ℂ :=
        integral_congr_ae (by
          filter_upwards [hf2.coeFn_toLp, czExtendHH_ae_eq_op D.adjoint hgm2] with x hx1 hx2
          change czExtendHH D.adjoint gm x =
            (ContinuousLinearMap.adjoint D.op (hgm2.toLp gm) : TorusHH n → H₁) x at hx2
          rw [hx1, ← hx2])
      rw [show ∫ x, ‖hm x‖ ^ p.toReal = ‖((∫ x, ‖hm x‖ ^ p.toReal : ℝ) : ℂ)‖ from by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)], ← hdual, hrew]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_prod
          (Eventually.of_forall fun _ => norm_inner_le_norm _ _))
    have hholder : ENNReal.ofReal (∫ x, ‖hm x‖ ^ p.toReal) ≤
        eLpNorm f p volume * eLpNorm (czExtendHH D.adjoint gm) q volume := by
      refine (ENNReal.ofReal_le_ofReal hnorm_inner).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_prod
        (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact (lintegral_congr fun _ => by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]).trans_le hholder_lint
    have hhm_pow : ENNReal.ofReal (∫ x, ‖hm x‖ ^ p.toReal) = eLpNorm hm p volume ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
        hhm_p.aestronglyMeasurable, ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith),
        ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal
          (hhm_p.integrable_norm_rpow (lt_trans zero_lt_one hp₁).ne' hp_top.ne)
          (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun _ => by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    have hgm_pow : eLpNorm gm q volume = eLpNorm hm p volume ^ (p.toReal - 1) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hq₁).ne'
        (hq₂.trans_le le_top).ne hgm_meas, eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (lt_trans zero_lt_one hp₁).ne' hp_top.ne hhm_p.aestronglyMeasurable, ← ENNReal.rpow_mul,
        show 1 / q.toReal = 1 / p.toReal * (p.toReal - 1) by rw [hq_toReal]; field_simp]
      congr 1; exact lintegral_congr fun _ => by
        rw [← ofReal_norm, ← ofReal_norm, hgm_norm,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_nn,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
          ← Real.rpow_mul (norm_nonneg _),
          show (p.toReal - 1) * q.toReal = p.toReal by
            have : p.toReal - 1 ≠ 0 := by linarith
            rw [hq_toReal]; field_simp]
    have hkey : eLpNorm hm p volume ^ p.toReal ≤
        (ENNReal.ofReal (czStrongConstHH n p * (D.A + D.B)) * eLpNorm f p volume) *
          eLpNorm hm p volume ^ (p.toReal - 1) := by
      rw [← hhm_pow]
      refine (hholder.trans (mul_le_mul' le_rfl (hadj.2 gm hgm_q))).trans_eq ?_
      rw [hgm_pow]; ring
    by_cases hhm0 : eLpNorm hm p volume = 0
    · rw [hhm0]; exact bot_le
    rw [show eLpNorm hm p volume ^ p.toReal =
      eLpNorm hm p volume * eLpNorm hm p volume ^ (p.toReal - 1) from by
        conv_lhs => rw [show p.toReal = 1 + (p.toReal - 1) by ring]
        rw [ENNReal.rpow_add 1 (p.toReal - 1) hhm0 hhm_p.eLpNorm_ne_top, ENNReal.rpow_one]] at hkey
    exact (ENNReal.mul_le_mul_iff_left
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hhm0) hhm_p.eLpNorm_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hhm_p.eLpNorm_ne_top)).mp hkey
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
    (Lp.aestronglyMeasurable _)]
  have hsup : (fun x => ‖h x‖ₑ ^ p.toReal) = fun x => ⨆ m : ℕ, ‖czTruncVec h m x‖ₑ ^ p.toReal := by
    ext x; refine le_antisymm ?_ (iSup_le fun m => by
      gcongr; rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (czTruncVec_norm_le_self h m x))
    obtain ⟨m, hm⟩ := exists_nat_ge ‖h x‖
    exact (show ‖h x‖ₑ ^ p.toReal = ‖czTruncVec h m x‖ₑ ^ p.toReal by
      simp [czTruncVec, hm]).trans_le
      (le_iSup (fun k => ‖czTruncVec h k x‖ₑ ^ p.toReal) m)
  rw [hsup, lintegral_iSup' (fun m =>
      (czTruncVec_aestronglyMeasurable (Lp.aestronglyMeasurable _) m).eNorm.pow_const p.toReal)
      (Eventually.of_forall fun x a b hab => by
        dsimp only [czTruncVec]; gcongr
        split_ifs with ha hb
        · exact le_rfl
        · exact (hb (ha.trans (Nat.cast_le.mpr hab))).elim
        · simp
        · exact le_rfl)]
  have hpow_le : (⨆ m : ℕ, ∫⁻ x, ‖czTruncVec h m x‖ₑ ^ p.toReal) ≤
      (ENNReal.ofReal (czStrongConstHH n p * (D.A + D.B)) * eLpNorm f p volume) ^ p.toReal :=
    iSup_le fun m => by
      have h1 := htrunc_bound m
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
        (czTruncVec_aestronglyMeasurable (Lp.aestronglyMeasurable _) m)] at h1
      have h2 := ENNReal.rpow_le_rpow h1 (by linarith : 0 ≤ p.toReal)
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one] at h2
  exact (ENNReal.rpow_le_rpow hpow_le (by positivity)).trans_eq (by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one])

end HormanderHHOps

/-! ### Part 3: Combined `H₁ → H₂` Calderón–Zygmund theorem -/

/-- **Full Hilbert-to-Hilbert Calderón–Zygmund Theorem on `𝕋ⁿ` (Theorem 0.4, `H₁ → H₂`).** -/
theorem thm_calderon_zygmund_hilbert (n : ℕ) (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] :
    (∀ (f : UnitAddTorus (Fin n) → H₁) (lam : ℝ),
      Integrable f volume → ∫ y, ‖f y‖ < lam →
      let cubes := {Q : DyadicCube n // IsCZCube (czNormFn f) lam Q}
      Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) ∧
      (∀ x, f x = czGoodVec f lam x + ∑' Q : cubes, czBadVec f Q.1 x) ∧
      (∀ᵐ x, ‖czGoodVec f lam x‖ ≤ (2 : ℝ) ^ n * lam) ∧
      (∫ x, ‖czGoodVec f lam x‖ ≤ ∫ x, ‖f x‖) ∧
      (∀ Q : cubes, Function.support (czBadVec f Q.1) ⊆ Q.1.toSet ∧
        ∫ x in Q.1.toSet, czBadVec f Q.1 x = 0 ∧
        ∫ x, ‖czBadVec f Q.1 x‖ ≤ (2 : ℝ) ^ (n + 1) * lam * volume.real Q.1.toSet) ∧
      (∑' Q : cubes, volume Q.1.toSet ≤ ENNReal.ofReal (lam⁻¹ * ∫ y, ‖f y‖))) ∧
    (∀ D : HormanderDataHH n H₁ H₂,
      0 < czWeakConstHH n ∧
      (∀ (f : UnitAddTorus (Fin n) → H₁) (hf : MemLp f 2 volume),
        czExtendHH D f =ᵐ[volume] D.eval hf) ∧
      WeakType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtendHH D) 1
        (czWeakConstHH n * (D.A + D.B)) ∧
      (∀ (S : (UnitAddTorus (Fin n) → H₁) → (UnitAddTorus (Fin n) → H₂)),
        (∀ (g : UnitAddTorus (Fin n) → H₁) (hg : MemLp g 2 volume), S g =ᵐ[volume] D.eval hg) →
        (∀ (f : UnitAddTorus (Fin n) → H₁), Integrable f volume →
          ∀ (g : ℕ → UnitAddTorus (Fin n) → H₁), (∀ k, MemLp (g k) 2 volume) →
          Filter.Tendsto (fun k => ∫ x, ‖f x - g k x‖) Filter.atTop (𝓝 0) →
          ∀ ε : ℝ, 0 < ε →
            Filter.Tendsto (fun k => distFunc volume (fun x => S f x - S (g k) x) ε)
              Filter.atTop (𝓝 0)) →
        ∀ f : UnitAddTorus (Fin n) → H₁, Integrable f volume → S f =ᵐ[volume] czExtendHH D f) ∧
      (∀ p : ℝ≥0∞, 1 < p → p < ∞ →
        0 < czStrongConstHH n p ∧
        StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtendHH D) p
          (czStrongConstHH n p * (D.A + D.B)))) :=
  ⟨fun _ _ hf hlam => calderon_zygmund_decomposition_vec hf hlam,
   fun D => ⟨czWeakConstHH_pos n, fun _ hf => czExtendHH_ae_eq_op D hf, czExtendHH_weakType_one D,
     fun S hS2 hSc _ hf => czExtendHH_unique D S hS2 hSc hf,
     fun _ hp₁ hp_top => ⟨czStrongConstHH_pos n hp₁ hp_top,
       czExtendHH_strongType D hp₁ hp_top⟩⟩⟩

end BotgeAnalysis3Lean.Core
