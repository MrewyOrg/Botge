/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Semiclassical.CompositionKernel

/-!
# Calderón–Vaillancourt Theorem for Semiclassical Weyl Quantization

Establishes strong Cotlar–Stein convergence on coherent states to extend Weyl quantization to
all bounded smooth symbols `a ∈ C_b^{4n+2}(ℝⁿ × ℝⁿ)`, proves the `ℏ`-uniform `L²(ℝⁿ)` operator
norm bound for `0 < ℏ ≤ 1`, and verifies agreement on `L¹`, unitality, linearity, and adjoint
symmetry.

* `summable_locWeylOp_coherent`: absolute norm summability on coherent states.
* `weylOp1Bounded`, `norm_weylOp1Bounded_le`, `inner_weylOp1Bounded_coherent`.
* `weylOp1Bounded_one`, `weylOp1Bounded_sub`, `weylOp1Bounded_eq_weylOp1`, `weylOp1Bounded_adjoint`.
* `weylOpHBounded`, `norm_weylOpHBounded_le_uniform`, `thm_calderon_vaillancourt`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter Complex Real ContinuousLinearMap
open BotgeQuantum2Lean.PhaseSpace

namespace BotgeQuantum2Lean.Semiclassical

local instance instIsAddHaarMeasurePhaseCV (n : ℕ) :
    (volume : Measure (Rn n × Rn n)).IsAddHaarMeasure := by
  change (Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))).IsAddHaarMeasure
  infer_instance

/-! ### Strong convergence, bounded extension, and `ℏ`-uniform Calderón–Vaillancourt -/

section BoundedExtension

/-- Strong summability of `k ↦ locWeylOp n a ha k (W(b) g₀)` on every coherent state. -/
theorem summable_locWeylOp_coherent {n : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n (cvOrder n) a) (b : Rn n × Rn n) :
    Summable (fun k : (Fin n → ℤ) × (Fin n → ℤ) =>
      ‖locWeylOp n a ha k (schrodingerOp b (gaussGround (Rn n)))‖) := by
  -- Use L2 norm squared via compKernel on coherent state!
  set N := cvOrder n
  have hN_pos : 0 < N := by dsimp only [N, cvOrder]; omega
  set G_wt := gaussWeight n
  have hG_bd : IsBoundedSymbol n N G_wt := gaussWeight_isBoundedSymbol n N
  have hnorm_sq : ∀ k : (Fin n → ℤ) × (Fin n → ℤ),
      ‖locWeylOp n a ha k (schrodingerOp b (gaussGround (Rn n)))‖ ^ 2 ≤
        Real.pi⁻¹ ^ (2 * n) * ∫ z : Rn n × Rn n, ‖locSymbol n a k z‖ *
          ‖∫ w : Rn n × Rn n,
            Complex.exp (-2 * Complex.I * (sympForm (z - b) w : ℂ)) *
              ((star ∘ locSymbol n a k) (z + w) * G_wt w)‖ := fun k => by
    have hinner : ‖locWeylOp n a ha k (schrodingerOp b (gaussGround (Rn n)))‖ ^ 2 =
        ‖⟪schrodingerOp b (gaussGround (Rn n)),
          ((locWeylOp n a ha k).adjoint ∘L locWeylOp n a ha k)
            (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ‖ := by
      rw [ContinuousLinearMap.comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        norm_pow]
      simp
    rw [hinner, show (locWeylOp n a ha k).adjoint =
        weylOp1 n (star ∘ locSymbol n a k) (integrable_star_cv (locSymbol_integrable ha k)) from
      weylOp1_adjoint n _ _]
    change ‖⟪schrodingerOp b (gaussGround (Rn n)),
      (weylOp1 n (star ∘ locSymbol n a k) (integrable_star_cv (locSymbol_integrable ha k)) ∘L
        weylOp1 n (locSymbol n a k) (locSymbol_integrable ha k))
        (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ‖ ≤ _
    rw [weylOp1_comp_eq_kernel (locSymbol_isBoundedSymbol ha k).star_comp.1.continuous
        (locSymbol_isBoundedSymbol ha k).1.continuous
        (HasCompactSupport.of_support_subset_isCompact (isCompact_phaseCube n (latticePoint k) 1)
          fun z hz => by by_contra hn; exact hz (by simp [locSymbol_eq_zero_of_notMem_cube hn]))
        (locSymbol_hasCompactSupport a k) _ _ _]
    have hK_int : Integrable (fun w => compKernel n (star ∘ locSymbol n a k) (locSymbol n a k) w •
        schrodingerOp ((2 : ℝ) • w) (schrodingerOp b (gaussGround (Rn n)))) volume := by
      have hK_cont : Continuous (compKernel n (star ∘ locSymbol n a k) (locSymbol n a k)) := by
        have hloc := locSymbol_isBoundedSymbol ha k
        refine continuous_of_dominated
          (bound := fun z => symbolNorm N (star ∘ locSymbol n a k) * ‖locSymbol n a k z‖)
          (fun w => ((Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (sympForm_continuous_left n w)))).mul
            ((hloc.star_comp.1.continuous.comp (continuous_id.add continuous_const)).mul
              hloc.1.continuous)).aestronglyMeasurable)
          (fun w => Eventually.of_forall fun z => by
            rw [norm_mul, norm_mul, Complex.norm_exp,
              show (-2 * Complex.I * (sympForm z w : ℂ)).re = 0 by
                rw [show -2 * Complex.I * (sympForm z w : ℂ) =
                  ((-2 * sympForm z w : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp,
              Real.exp_zero, one_mul]
            exact mul_le_mul_of_nonneg_right
              ((norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := star ∘ locSymbol n a k)
                  (x := z + w)).symm ▸
                (norm_iteratedFDeriv_le_symbolOrderNorm hloc.star_comp (Nat.zero_le N)
                  (z + w)).trans
                  (Finset.single_le_sum (fun m _ => symbolOrderNorm_nonneg m _)
                    (Finset.mem_range.mpr (Nat.zero_lt_succ N))))
              (norm_nonneg _))
          ((locSymbol_integrable ha k).norm.const_mul _)
          (Eventually.of_forall fun z =>
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (by
                unfold sympForm
                exact (continuous_const.inner continuous_snd).sub
                  (continuous_const.inner continuous_fst))))).mul
            ((hloc.star_comp.1.continuous.comp (continuous_const.add continuous_id)).mul
              continuous_const))
      have hK_cs : HasCompactSupport (compKernel n (star ∘ locSymbol n a k) (locSymbol n a k)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_phaseCube n 0 2)
          fun w hw => by
            by_contra hn
            apply hw; unfold compKernel
            have hz0 : ∀ z, (star ∘ locSymbol n a k) (z + w) * locSymbol n a k z = 0 := fun z => by
              by_cases hcz : z ∈ phaseCube n (latticePoint k) 1
              · have hnot : z + w ∉ phaseCube n (latticePoint k) 1 := fun hzw => by
                  apply hn; intro l
                  have h1 := hzw l; have h2 := hcz l
                  have : phaseToSum n (w - 0) l =
                      phaseToSum n (z + w - latticePoint k) l -
                        phaseToSum n (z - latticePoint k) l := by
                    cases l <;> simp [phaseToSum]
                  rw [this]
                  linarith [abs_sub (phaseToSum n (z + w - latticePoint k) l)
                    (phaseToSum n (z - latticePoint k) l)]
                simp [locSymbol_eq_zero_of_notMem_cube hnot]
              · simp [locSymbol_eq_zero_of_notMem_cube hcz]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
            change _ * ((star ∘ locSymbol n a k) (z + w) * locSymbol n a k z) = 0
            rw [hz0 z, mul_zero]
      exact (hK_cont.integrable_of_hasCompactSupport hK_cs).norm.mul_const
        ‖schrodingerOp b (gaussGround (Rn n))‖ |>.mono'
        (hK_cont.smul ((schrodingerOp_strongCont _).comp
          (continuous_const_smul 2))).aestronglyMeasurable
        (Eventually.of_forall fun w => by rw [norm_smul, schrodingerOp_norm])
    have hcomm : ⟪schrodingerOp b (gaussGround (Rn n)),
        ∫ w, compKernel n (star ∘ locSymbol n a k) (locSymbol n a k) w •
          schrodingerOp ((2 : ℝ) • w) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ =
        ∫ w, compKernel n (star ∘ locSymbol n a k) (locSymbol n a k) w *
          ⟪schrodingerOp b (gaussGround (Rn n)),
            schrodingerOp ((2 : ℝ) • w) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ := by
      have h := (innerSL ℂ (schrodingerOp b (gaussGround (Rn n)))).integral_comp_comm hK_int
      change (innerSL ℂ (schrodingerOp b (gaussGround (Rn n)))) _ = _
      rw [← h]; refine integral_congr_ae (Eventually.of_forall fun w => ?_); simp
    rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hcomm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hphase_id : ∀ z w : Rn n × Rn n,
        Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) *
          ⟪schrodingerOp b (gaussGround (Rn n)),
            schrodingerOp ((2 : ℝ) • w) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ =
        Complex.exp (-2 * Complex.I * (sympForm (z - b) w : ℂ)) * G_wt w := fun z w => by
      rw [inner_coherent_schrodingerOp, sympForm_self, Complex.ofReal_zero, mul_zero, sub_zero,
        ← mul_assoc, ← Complex.exp_add]
      congr 1
      · congr 1
        rw [show b + b = (2 : ℝ) • b by rw [two_smul], sympForm_smul_left, sympForm_smul_right,
          sympForm_sub_left]
        push_cast; ring
      · dsimp only [G_wt, gaussWeight]
        congr 1
        simp only [Prod.smul_fst, Prod.smul_snd, add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
        push_cast; ring
    have hprod_int : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        Complex.exp (-2 * Complex.I * (sympForm p.2 p.1 : ℂ)) *
          ((star ∘ locSymbol n a k) (p.2 + p.1) * locSymbol n a k p.2) *
          ⟪schrodingerOp b (gaussGround (Rn n)),
            schrodingerOp ((2 : ℝ) • p.1) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ)
        (volume.prod volume) := by
      have hloc := locSymbol_isBoundedSymbol ha k
      have hdom : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
          ‖(star ∘ locSymbol n a k) (p.2 + p.1)‖ * ‖locSymbol n a k p.2‖) (volume.prod volume) := by
        have hswap_dom : Integrable (fun q : (Rn n × Rn n) × (Rn n × Rn n) =>
            ‖locSymbol n a k q.1‖ * ‖(star ∘ locSymbol n a k) (q.1 + q.2)‖)
            (volume.prod volume) := by
          refine (integrable_prod_iff
            (((hloc.1.continuous.comp continuous_fst).norm.mul
              (hloc.star_comp.1.continuous.comp (continuous_fst.add continuous_snd)).norm)
              |>.aestronglyMeasurable)).mpr ⟨?_, ?_⟩
          · exact Eventually.of_forall fun z =>
              ((integrable_star_cv (locSymbol_integrable ha k)).norm.comp_add_left z).const_mul
                ‖locSymbol n a k z‖
          · have hconst : ∀ z, ∫ w, ‖locSymbol n a k z‖ *
                ‖(star ∘ locSymbol n a k) (z + w)‖ =
                ‖locSymbol n a k z‖ * ∫ u, ‖(star ∘ locSymbol n a k) u‖ := fun z => by
              rw [integral_const_mul,
                integral_add_left_eq_self (μ := volume)
                  (fun u => ‖(star ∘ locSymbol n a k) u‖) z]
            exact ((locSymbol_integrable ha k).norm.mul_const _).congr
              (Eventually.of_forall fun z => by
                dsimp only; rw [← hconst z]
                refine integral_congr_ae (Eventually.of_forall fun w => ?_)
                dsimp only [Pi.mul_apply, Function.comp_apply, Pi.add_apply]
                rw [norm_mul, norm_norm, norm_norm])
        exact hswap_dom.swap.congr (Eventually.of_forall fun p => by
          dsimp only [Function.comp_apply, Prod.swap]; ring)
      refine hdom.mono' (by
        have hc : Continuous (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
            Complex.exp (-2 * Complex.I * (sympForm p.2 p.1 : ℂ)) *
              ((star ∘ locSymbol n a k) (p.2 + p.1) * locSymbol n a k p.2) *
              ⟪schrodingerOp b (gaussGround (Rn n)),
                schrodingerOp ((2 : ℝ) • p.1) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ) := by
          refine ((Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp ?_))).mul
            ((hloc.star_comp.1.continuous.comp (continuous_snd.add continuous_fst)).mul
              (hloc.1.continuous.comp continuous_snd))).mul
            (continuous_const.inner ((schrodingerOp_strongCont _).comp
              ((continuous_const_smul 2).comp continuous_fst)))
          unfold sympForm
          exact ((continuous_fst.comp continuous_snd).inner
              (continuous_snd.comp continuous_fst)).sub
            ((continuous_snd.comp continuous_snd).inner (continuous_fst.comp continuous_fst))
        exact hc.aestronglyMeasurable)
        (Eventually.of_forall fun p => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp,
            show (-2 * Complex.I * (sympForm p.2 p.1 : ℂ)).re = 0 by
              rw [show -2 * Complex.I * (sympForm p.2 p.1 : ℂ) =
                ((-2 * sympForm p.2 p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp,
            Real.exp_zero, one_mul]
          calc ‖(star ∘ locSymbol n a k) (p.2 + p.1)‖ * ‖locSymbol n a k p.2‖ *
                ‖⟪schrodingerOp b (gaussGround (Rn n)),
                  schrodingerOp ((2 : ℝ) • p.1) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ‖
              ≤ ‖(star ∘ locSymbol n a k) (p.2 + p.1)‖ * ‖locSymbol n a k p.2‖ * 1 := by
                gcongr
                calc _ ≤ ‖schrodingerOp b (gaussGround (Rn n))‖ *
                        ‖schrodingerOp ((2 : ℝ) • p.1) (schrodingerOp b (gaussGround (Rn n)))‖ :=
                      norm_inner_le_norm _ _
                  _ = 1 := by
                      rw [schrodingerOp_norm, schrodingerOp_norm, schrodingerOp_norm,
                        norm_gaussGround, mul_one]
            _ = _ := mul_one _)
    have hswap : ∫ w, compKernel n (star ∘ locSymbol n a k) (locSymbol n a k) w *
          ⟪schrodingerOp b (gaussGround (Rn n)),
            schrodingerOp ((2 : ℝ) • w) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ =
        ∫ z, locSymbol n a k z *
          ∫ w, Complex.exp (-2 * Complex.I * (sympForm (z - b) w : ℂ)) *
            ((star ∘ locSymbol n a k) (z + w) * G_wt w) := by
      have hpull : ∀ w, compKernel n (star ∘ locSymbol n a k) (locSymbol n a k) w *
            ⟪schrodingerOp b (gaussGround (Rn n)),
              schrodingerOp ((2 : ℝ) • w) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ =
          ∫ z, Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) *
            ((star ∘ locSymbol n a k) (z + w) * locSymbol n a k z) *
            ⟪schrodingerOp b (gaussGround (Rn n)),
              schrodingerOp ((2 : ℝ) • w) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ :=
        fun w => (integral_mul_const _ _).symm
      simp_rw [hpull]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [show Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) *
          ((star ∘ locSymbol n a k) (z + w) * locSymbol n a k z) *
          ⟪schrodingerOp b (gaussGround (Rn n)),
            schrodingerOp ((2 : ℝ) • w) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ =
        locSymbol n a k z * ((star ∘ locSymbol n a k) (z + w) *
          (Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) *
            ⟪schrodingerOp b (gaussGround (Rn n)),
              schrodingerOp ((2 : ℝ) • w) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ)) by ring,
        hphase_id z w]
      ring
    rw [hswap]
    exact (norm_integral_le_integral_norm _).trans_eq (by
      congr 1 with z; rw [norm_mul])
  set Cw : ℝ := (2 : ℝ) ^ (2 * n) * (N + 1 : ℝ) * (2 : ℝ) ^ N *
    symbolNorm N G_wt * ((N + 1 : ℝ) * (2 : ℝ) ^ N *
      symbolNorm N (fun z => (phasePartition n z : ℂ)) * symbolNorm N a)
  have hCw_nn : 0 ≤ Cw := by
    dsimp only [Cw]
    positivity [symbolNorm_nonneg N G_wt,
      symbolNorm_nonneg N (fun z => (phasePartition n z : ℂ)), symbolNorm_nonneg N a]
  set R₀ : ℝ := 2 * ‖b‖ + 4
  have hdec_coh : ∀ k : (Fin n → ℤ) × (Fin n → ℤ), R₀ ≤ boxNorm k →
      ‖locWeylOp n a ha k (schrodingerOp b (gaussGround (Rn n)))‖ ≤
        Real.sqrt (Real.pi⁻¹ ^ (2 * n) * (2 : ℝ) ^ (2 * n) *
          symbolNorm N (locSymbol n a k) * (4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n) * Cw) *
          (1 + boxNorm k) ^ (-(2 * n + 1 : ℝ)) := fun k hk => by
    have hloc := locSymbol_isBoundedSymbol ha k
    have hloc_le : symbolNorm N (locSymbol n a k) ≤
        (N + 1 : ℝ) * (2 : ℝ) ^ N *
          symbolNorm N (fun z => (phasePartition n z : ℂ)) * symbolNorm N a := by
      have hχ : symbolNorm N (fun z => (phasePartition n (z - latticePoint k) : ℂ)) =
          symbolNorm N (fun z => (phasePartition n z : ℂ)) := by
        simpa [sub_eq_add_neg] using
          symbolNorm_translate (phasePartition_isBoundedSymbol n N) (-latticePoint k)
      have hχk : IsBoundedSymbol n N (fun z => (phasePartition n (z - latticePoint k) : ℂ)) := by
        simpa [sub_eq_add_neg] using
          (phasePartition_isBoundedSymbol n N).translate (-latticePoint k)
      have h := symbolNorm_mul_le hχk ha; rw [hχ] at h; exact h
    have hinner_bd : ∀ z ∈ phaseCube n (latticePoint k) 1,
        ‖∫ w : Rn n × Rn n,
          Complex.exp (-2 * Complex.I * (sympForm (z - b) w : ℂ)) *
            ((star ∘ locSymbol n a k) (z + w) * G_wt w)‖ ≤
        (4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n) * Cw * (1 + boxNorm k) ^ (-(N : ℝ)) := fun z hz => by
      have hne_sum : (Finset.univ : Finset (Fin n ⊕ Fin n)).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have : boxNorm k = 0 := by unfold boxNorm; simp [he]
        have : 0 ≤ ‖b‖ := norm_nonneg b; linarith
      obtain ⟨l, _, hl_max⟩ := Finset.exists_mem_eq_sup' hne_sum
        (fun l => (Sum.elim k.1 k.2 l).natAbs)
      have hbox_eq : boxNorm k = ((Sum.elim k.1 k.2 l).natAbs : ℝ) := by
        unfold boxNorm
        rw [← Finset.sup'_eq_sup hne_sum] at *
        exact congrArg (fun m : ℕ => (m : ℝ)) hl_max
      have hlat_abs : |phaseToSum n (latticePoint k) l| = boxNorm k := by
        rw [hbox_eq]
        cases l with
        | inl r =>
            change |(k.1 r : ℝ)| = ((k.1 r).natAbs : ℝ)
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        | inr r =>
            change |(k.2 r : ℝ)| = ((k.2 r).natAbs : ℝ)
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hzb_lb : (1 + boxNorm k) / 2 ≤ |sympForm (phaseBasis n (swapBasis l)) (z - b)| := by
        rw [abs_sympForm_swapBasis]
        have hb_le : |phaseToSum n b l| ≤ ‖b‖ := by
          cases l with
          | inl r =>
              exact (PiLp.norm_apply_le b.1 r).trans (le_max_left _ _)
          | inr r =>
              exact (PiLp.norm_apply_le b.2 r).trans (le_max_right _ _)
        have hz_le : |phaseToSum n (z - latticePoint k) l| ≤ 1 := hz l
        have htri : |phaseToSum n (latticePoint k) l| - |phaseToSum n (z - b) l| ≤
            |phaseToSum n (z - latticePoint k) l| + |phaseToSum n b l| := by
          have : phaseToSum n (latticePoint k) l - phaseToSum n (z - b) l =
              phaseToSum n b l - phaseToSum n (z - latticePoint k) l := by
            cases l <;> simp [phaseToSum] <;> ring
          have h1 := abs_sub_abs_le_abs_sub (phaseToSum n (latticePoint k) l)
            (phaseToSum n (z - b) l)
          rw [this] at h1
          exact h1.trans ((abs_sub _ _).trans_eq (add_comm _ _))
        linarith
      have hω_ne : sympForm (phaseBasis n (swapBasis l)) (z - b) ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at hzb_lb; linarith [boxNorm_nonneg k]
      let F : Rn n × Rn n → ℂ := fun w => (star ∘ locSymbol n a k) (z + w) * G_wt w
      have hF_bd : IsBoundedSymbol n N F := by
        have ht : IsBoundedSymbol n N (fun w => (star ∘ locSymbol n a k) (z + w)) := by
          simpa [add_comm] using hloc.star_comp.translate z
        exact ht.mul hG_bd
      have hF_supp : ∀ w, w ∉ phaseCube n (latticePoint k - z) 1 → F w = 0 := fun w hw => by
        have hnot : z + w ∉ phaseCube n (latticePoint k) 1 := fun hzw => by
          apply hw; intro j
          have := hzw j
          have hc : phaseToSum n (w - (latticePoint k - z)) j =
              phaseToSum n (z + w - latticePoint k) j := by
            cases j <;> simp [phaseToSum] <;> ring
          rwa [hc]
        simp [F, locSymbol_eq_zero_of_notMem_cube hnot]
      have hF_cs : HasCompactSupport F :=
        HasCompactSupport.of_support_subset_isCompact
          (isCompact_phaseCube n (latticePoint k - z) 1)
          fun w hw => by by_contra hn; exact hw (hF_supp w hn)
      have hF_norm : symbolNorm N F ≤ Cw := by
        have ht : IsBoundedSymbol n N (fun w => (star ∘ locSymbol n a k) (z + w)) := by
          simpa [add_comm] using hloc.star_comp.translate z
        have h1 := symbolNorm_mul_le ht hG_bd
        have htr_eq : symbolNorm N (fun w => (star ∘ locSymbol n a k) (z + w)) =
            symbolNorm N (star ∘ locSymbol n a k) := by
          rw [show (fun w => (star ∘ locSymbol n a k) (z + w)) =
              fun w => (star ∘ locSymbol n a k) (w + z) by ext w; rw [add_comm],
            symbolNorm_translate hloc.star_comp z]
        have htr_eq' : symbolNorm N (fun z_1 => (starRingEnd ℂ) (locSymbol n a k (z + z_1))) =
            symbolNorm N (star ∘ locSymbol n a k) := htr_eq
        rw [htr_eq] at h1
        have h2 := (symbolNorm_star_comp_le hloc).trans hloc_le
        dsimp only [Cw]
        have h3 : (N + 1 : ℝ) * (2 : ℝ) ^ N * symbolNorm N (star ∘ locSymbol n a k) *
            symbolNorm N G_wt ≤
            (N + 1 : ℝ) * (2 : ℝ) ^ N *
              ((N + 1 : ℝ) * (2 : ℝ) ^ N *
                symbolNorm N (fun u => (phasePartition n u : ℂ)) * symbolNorm N a) *
              symbolNorm N G_wt :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
            (symbolNorm_nonneg N G_wt)
        calc symbolNorm N F
            ≤ (N + 1 : ℝ) * (2 : ℝ) ^ N * symbolNorm N (star ∘ locSymbol n a k) *
                symbolNorm N G_wt := h1
          _ ≤ (N + 1 : ℝ) * (2 : ℝ) ^ N *
                ((N + 1 : ℝ) * (2 : ℝ) ^ N *
                  symbolNorm N (fun u => (phasePartition n u : ℂ)) * symbolNorm N a) *
                symbolNorm N G_wt := h3
          _ ≤ (2 : ℝ) ^ (2 * n) * (N + 1 : ℝ) * (2 : ℝ) ^ N * symbolNorm N G_wt *
                (((N + 1 : ℝ) * (2 : ℝ) ^ N *
                  symbolNorm N (fun u => (phasePartition n u : ℂ)) * symbolNorm N a)) := by
              have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := one_le_pow₀ (by norm_num)
              have hnn : 0 ≤ (N + 1 : ℝ) * (2 : ℝ) ^ N * symbolNorm N G_wt *
                  ((N + 1 : ℝ) * (2 : ℝ) ^ N *
                    symbolNorm N (fun u => (phasePartition n u : ℂ)) * symbolNorm N a) := by
                positivity [symbolNorm_nonneg N G_wt,
                  symbolNorm_nonneg N (fun u => (phasePartition n u : ℂ)),
                  symbolNorm_nonneg N a]
              nlinarith
      have hswap_eq : ∫ w, Complex.exp (-2 * Complex.I * (sympForm (z - b) w : ℂ)) * F w =
          ∫ w, Complex.exp (-2 * Complex.I * (sympForm w (-(z - b)) : ℂ)) * F w := by
        congr 1 with w; congr 2; rw [sympForm_neg_right, sympForm_skew]
      have hω_ne' : sympForm (phaseBasis n (swapBasis l)) (-(z - b)) ≠ 0 := by
        rw [sympForm_neg_right]; exact neg_ne_zero.mpr hω_ne
      rw [hswap_eq, integral_exp_symp_mul_eq_iterDirDeriv n (swapBasis l) hω_ne' hF_bd.1 hF_cs,
        norm_mul, norm_pow, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, sympForm_neg_right, abs_neg]
      have hfac : (2 * |sympForm (phaseBasis n (swapBasis l)) (z - b)|)⁻¹ ^ N ≤
          (4 : ℝ) ^ N * (1 + boxNorm k) ^ (-(N : ℝ)) := by
        have hinv : (2 * |sympForm (phaseBasis n (swapBasis l)) (z - b)|)⁻¹ ≤
            4 * (1 + boxNorm k)⁻¹ := by
          have hp : 0 < 1 + boxNorm k := by positivity [boxNorm_nonneg k]
          calc (2 * |sympForm (phaseBasis n (swapBasis l)) (z - b)|)⁻¹
              ≤ (1 + boxNorm k)⁻¹ := inv_anti₀ hp (by linarith)
            _ ≤ 4 * (1 + boxNorm k)⁻¹ := by nlinarith [inv_nonneg.mpr hp.le]
        calc _ ≤ (4 * (1 + boxNorm k)⁻¹) ^ N := pow_le_pow_left₀ (by positivity) hinv N
          _ = (4 : ℝ) ^ N * (1 + boxNorm k) ^ (-(N : ℝ)) := by
              rw [mul_pow, inv_pow,
                Real.rpow_neg (by linarith [boxNorm_nonneg k]), Real.rpow_natCast]
      have hd_int : Integrable (fun w => ‖iterDirDeriv (phaseBasis n (swapBasis l)) N F w‖)
          volume :=
        (contDiff_iterDirDeriv (phaseBasis n (swapBasis l)) hF_bd.1 le_rfl).continuous.norm
          |>.integrable_of_hasCompactSupport
          (hasCompactSupport_iterDirDeriv (phaseBasis n (swapBasis l)) hF_cs N).norm
      have hd_supp : ∀ w, w ∉ phaseCube n (latticePoint k - z) 1 →
          iterDirDeriv (phaseBasis n (swapBasis l)) N F w = 0 := fun w hw => by
        have hnot : w ∉ tsupport F := fun hm =>
          hw (closure_minimal (fun u hu => by by_contra hn; exact hu (hF_supp u hn))
            (isCompact_phaseCube n (latticePoint k - z) 1).isClosed hm)
        have h0 : F =ᶠ[𝓝 w] (0 : Rn n × Rn n → ℂ) := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hz_all : ∀ m, iterDirDeriv (phaseBasis n (swapBasis l)) m F =ᶠ[𝓝 w]
            (0 : Rn n × Rn n → ℂ) := fun m => by
          induction m with
          | zero => exact h0
          | succ m ihm =>
              have hfe : fderiv ℝ (iterDirDeriv (phaseBasis n (swapBasis l)) m F) =ᶠ[𝓝 w]
                  fderiv ℝ (0 : Rn n × Rn n → ℂ) := ihm.fderiv
              filter_upwards [hfe] with y hy
              rw [iterDirDeriv_succ, hy, fderiv_zero]; simp
        exact (hz_all N).eq_of_nhds
      have hvol := integral_le_volume_phaseCube (n := n) (c := latticePoint k - z) (R := 1)
        zero_le_one hCw_nn (fun w hw => by simp [hd_supp w hw])
        (fun w => by
          have h1 := norm_iterDirDeriv_le (phaseBasis n (swapBasis l)) hF_bd.1 le_rfl w
          rw [norm_phaseBasis, one_pow, mul_one] at h1
          have h2 := norm_iteratedFDeriv_le_symbolOrderNorm hF_bd le_rfl w
          have h3 : symbolOrderNorm N F ≤ symbolNorm N F :=
            Finset.single_le_sum (fun m _ => symbolOrderNorm_nonneg m _)
              (Finset.mem_range.mpr (Nat.lt_succ_self N))
          linarith)
        hd_int
      calc _ ≤ (2 * |sympForm (phaseBasis n (swapBasis l)) (z - b)|)⁻¹ ^ N *
              ∫ w, ‖iterDirDeriv (phaseBasis n (swapBasis l)) N F w‖ := by
            gcongr
            calc ‖∫ w, _‖ ≤ ∫ w, ‖_‖ := norm_integral_le_integral_norm _
              _ = _ := by
                  congr 1 with w; rw [norm_mul, Complex.norm_exp,
                    show (-2 * Complex.I * (sympForm w (-(z - b)) : ℂ)).re = 0 by
                      rw [show -2 * Complex.I * (sympForm w (-(z - b)) : ℂ) =
                        ((-2 * sympForm w (-(z - b)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
                      simp,
                    Real.exp_zero, one_mul]
        _ ≤ ((4 : ℝ) ^ N * (1 + boxNorm k) ^ (-(N : ℝ))) * ((2 : ℝ) ^ (2 * n) * Cw) :=
            mul_le_mul hfac (by simpa using hvol) (integral_nonneg fun _ => norm_nonneg _)
              (by positivity [boxNorm_nonneg k])
        _ = (4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n) * Cw * (1 + boxNorm k) ^ (-(N : ℝ)) := by ring
    have hz_int : Integrable (fun z => ‖locSymbol n a k z‖ *
        ‖∫ w, Complex.exp (-2 * Complex.I * (sympForm (z - b) w : ℂ)) *
          ((star ∘ locSymbol n a k) (z + w) * G_wt w)‖) volume := by
      exact ((locSymbol_integrable ha k).norm.mul_const _).mono'
        (by
          have : Continuous fun z => ∫ w, Complex.exp (-2 * Complex.I * (sympForm (z - b) w : ℂ)) *
              ((star ∘ locSymbol n a k) (z + w) * G_wt w) :=
            continuous_of_dominated
              (bound := fun w => symbolNorm N (locSymbol n a k) * ‖G_wt w‖)
              (fun z => (by
                have hc : Continuous fun w : Rn n × Rn n =>
                    Complex.exp (-2 * Complex.I * (sympForm (z - b) w : ℂ)) *
                      ((star ∘ locSymbol n a k) (z + w) * G_wt w) :=
                  (Complex.continuous_exp.comp (continuous_const.mul
                    (Complex.continuous_ofReal.comp (by
                      unfold sympForm
                      exact (continuous_const.inner continuous_snd).sub
                        (continuous_const.inner continuous_fst))))).mul
                    ((hloc.star_comp.1.continuous.comp (continuous_const.add continuous_id)).mul
                      hG_bd.1.continuous)
                exact hc.aestronglyMeasurable))
              (fun z => Eventually.of_forall fun w => by
                rw [norm_mul, norm_mul, Complex.norm_exp,
                  show (-2 * Complex.I * (sympForm (z - b) w : ℂ)).re = 0 by
                    rw [show -2 * Complex.I * (sympForm (z - b) w : ℂ) =
                      ((-2 * sympForm (z - b) w : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp,
                  Real.exp_zero, one_mul]
                have hstar_le : ‖(star ∘ locSymbol n a k) (z + w)‖ ≤
                    symbolNorm N (locSymbol n a k) := by
                  have h1 : ‖(star ∘ locSymbol n a k) (z + w)‖ ≤
                      symbolOrderNorm 0 (star ∘ locSymbol n a k) := by
                    simpa [norm_iteratedFDeriv_zero] using
                      norm_iteratedFDeriv_le_symbolOrderNorm hloc.star_comp (Nat.zero_le N) (z + w)
                  exact h1.trans
                    ((Finset.single_le_sum (fun m _ => symbolOrderNorm_nonneg m _)
                      (Finset.mem_range.mpr (Nat.zero_lt_succ N))).trans
                      (symbolNorm_star_comp_le hloc))
                exact mul_le_mul_of_nonneg_right hstar_le (norm_nonneg _))
              (by
                have hg : Integrable (fun w : Rn n × Rn n =>
                    Real.exp (-(‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))) volume := by
                  have h1 : Integrable (fun x : Rn n => Real.exp (-‖x‖ ^ 2)) volume :=
                    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
                      (V := Rn n) (b := (1 : ℂ)) one_pos 0 0).norm.congr
                      (Eventually.of_forall fun x => by
                        dsimp only; rw [Complex.norm_exp]; congr 1
                        have : (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Rn n), x⟫_ℝ : ℂ)) =
                            ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
                        rw [this, Complex.ofReal_re])
                  exact (h1.mul_prod h1).congr (Eventually.of_forall fun w => by
                    dsimp only; rw [← Real.exp_add]; congr 1; ring)
                exact (hg.const_mul _).congr (Eventually.of_forall fun w => by
                  dsimp only [G_wt, gaussWeight]; rw [Complex.norm_exp]; congr 2))
              (Eventually.of_forall fun w => by
                refine (Complex.continuous_exp.comp (continuous_const.mul
                  (Complex.continuous_ofReal.comp ?_))).mul
                  ((hloc.star_comp.1.continuous.comp (continuous_id.add continuous_const)).mul
                    continuous_const)
                unfold sympForm
                exact ((continuous_fst.comp (continuous_id.sub continuous_const)).inner
                  continuous_const).sub
                  ((continuous_snd.comp (continuous_id.sub continuous_const)).inner
                    continuous_const))
          exact ((locSymbol_integrable ha k).norm.aestronglyMeasurable).mul
            this.norm.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [norm_mul, norm_norm, norm_norm]
          by_cases hzc : z ∈ phaseCube n (latticePoint k) 1
          · exact mul_le_mul_of_nonneg_left (hinner_bd z hzc) (norm_nonneg _)
          · simp [locSymbol_eq_zero_of_notMem_cube hzc])
    have hvol_z := integral_le_volume_phaseCube (n := n) (c := latticePoint k) (R := 1)
      (C := symbolNorm N (locSymbol n a k) *
        ((4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n) * Cw * (1 + boxNorm k) ^ (-(N : ℝ))))
      zero_le_one
      (by positivity [symbolNorm_nonneg N (locSymbol n a k), boxNorm_nonneg k])
      (fun z hz => by simp [locSymbol_eq_zero_of_notMem_cube hz])
      (fun z => by
        by_cases hzc : z ∈ phaseCube n (latticePoint k) 1
        · have h0 : ‖locSymbol n a k z‖ ≤ symbolNorm N (locSymbol n a k) :=
            (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := locSymbol n a k) (x := z)).symm ▸
              (norm_iteratedFDeriv_le_symbolOrderNorm hloc (Nat.zero_le N) z).trans
                (Finset.single_le_sum (fun m _ => symbolOrderNorm_nonneg m _)
                  (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
          exact mul_le_mul h0 (hinner_bd z hzc) (norm_nonneg _) (symbolNorm_nonneg _ _)
        · rw [locSymbol_eq_zero_of_notMem_cube hzc, norm_zero, zero_mul]
          positivity [symbolNorm_nonneg N (locSymbol n a k), boxNorm_nonneg k])
      hz_int
    have hsq := (hnorm_sq k).trans
      (mul_le_mul_of_nonneg_left (by simpa using hvol_z) (by positivity))
    have hsr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _)] at hsr
    refine hsr.trans_eq ?_
    rw [show Real.pi⁻¹ ^ (2 * n) * ((2 : ℝ) ^ (2 * n) *
          (symbolNorm N (locSymbol n a k) *
            ((4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n) * Cw * ((1 + boxNorm k) ^ N)⁻¹))) =
        (Real.pi⁻¹ ^ (2 * n) * (2 : ℝ) ^ (2 * n) * symbolNorm N (locSymbol n a k) *
          (4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n) * Cw) *
        ((1 + boxNorm k) ^ (-(2 * n + 1 : ℝ))) ^ 2 by
      rw [← Real.rpow_natCast ((1 + boxNorm k) ^ _),
        ← Real.rpow_mul (by linarith [boxNorm_nonneg k])]
      have : -(2 * n + 1 : ℝ) * (2 : ℕ) = -(N : ℝ) := by dsimp only [N, cvOrder]; push_cast; ring
      rw [this, Real.rpow_neg (by linarith [boxNorm_nonneg k]), Real.rpow_natCast]; ring,
      Real.sqrt_mul (by positivity [symbolNorm_nonneg N (locSymbol n a k)]),
      Real.sqrt_sq (Real.rpow_nonneg (by linarith [boxNorm_nonneg k]) _)]
  set K_coh : ℝ := Real.sqrt (Real.pi⁻¹ ^ (2 * n) * (2 : ℝ) ^ (2 * n) *
    ((N + 1 : ℝ) * (2 : ℝ) ^ N *
      symbolNorm N (fun z => (phasePartition n z : ℂ)) * symbolNorm N a) *
    (4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n) * Cw)
  have hfin : ({k : (Fin n → ℤ) × (Fin n → ℤ) | boxNorm k < R₀} : Set _).Finite := by
    let B : Finset ℤ := Finset.Icc (-⌈R₀⌉₊ : ℤ) (⌈R₀⌉₊ : ℤ)
    let Bbox : Finset ((Fin n → ℤ) × (Fin n → ℤ)) :=
      Fintype.piFinset (fun _ : Fin n => B) ×ˢ Fintype.piFinset (fun _ : Fin n => B)
    have hsub : {k : (Fin n → ℤ) × (Fin n → ℤ) | boxNorm k < R₀} ⊆ (Bbox : Set _) :=
      fun k hk => by
        simp only [Bbox, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset,
          B, Finset.mem_Icc]
        have hle_ceil : ∀ l : Fin n ⊕ Fin n, (Sum.elim k.1 k.2 l).natAbs ≤ ⌈R₀⌉₊ := fun l => by
          have h1 := (natAbs_le_boxNorm k l).trans_lt hk
          have h2 := h1.le.trans (Nat.le_ceil R₀)
          exact_mod_cast h2
        constructor <;> intro j
        · have := hle_ceil (Sum.inl j); dsimp only [Sum.elim_inl] at this; omega
        · have := hle_ceil (Sum.inr j); dsimp only [Sum.elim_inr] at this; omega
    exact Bbox.finite_toSet.subset hsub
  let domFin : (Fin n → ℤ) × (Fin n → ℤ) → ℝ :=
    fun k => if boxNorm k < R₀ then ‖locWeylOp n a ha k (schrodingerOp b (gaussGround (Rn n)))‖
      else 0
  have hdom_sum : Summable (fun k => K_coh * (1 + boxNorm k) ^ (-(2 * n + 1 : ℝ)) + domFin k) :=
    ((summable_inv_one_add_boxNorm n).mul_left K_coh).add
      (summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk => by
        have hge : ¬boxNorm k < R₀ := by simpa [Set.Finite.mem_toFinset] using hk
        simp only [domFin, hge, ↓reduceIte])
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom_sum
  by_cases hk : R₀ ≤ boxNorm k
  · have hlt : ¬boxNorm k < R₀ := not_lt.mpr hk
    have hdom_k : domFin k = 0 := by simp only [domFin, hlt, ↓reduceIte]
    rw [hdom_k, add_zero]
    have hloc_le : symbolNorm N (locSymbol n a k) ≤
        (N + 1 : ℝ) * (2 : ℝ) ^ N *
          symbolNorm N (fun z => (phasePartition n z : ℂ)) * symbolNorm N a := by
      have hχ : symbolNorm N (fun z => (phasePartition n (z - latticePoint k) : ℂ)) =
          symbolNorm N (fun z => (phasePartition n z : ℂ)) := by
        simpa [sub_eq_add_neg] using
          symbolNorm_translate (phasePartition_isBoundedSymbol n N) (-latticePoint k)
      have hχk : IsBoundedSymbol n N (fun z => (phasePartition n (z - latticePoint k) : ℂ)) := by
        simpa [sub_eq_add_neg] using
          (phasePartition_isBoundedSymbol n N).translate (-latticePoint k)
      have h := symbolNorm_mul_le hχk ha; rw [hχ] at h; exact h
    have hsqrt_le : Real.sqrt (Real.pi⁻¹ ^ (2 * n) * (2 : ℝ) ^ (2 * n) *
          symbolNorm N (locSymbol n a k) * (4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n) * Cw) ≤ K_coh := by
      dsimp only [K_coh]
      refine Real.sqrt_le_sqrt ?_
      have hfac1 : 0 ≤ Real.pi⁻¹ ^ (2 * n) * (2 : ℝ) ^ (2 * n) := by positivity
      have hfac2 : 0 ≤ (4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hloc_le hfac1
      have h2 := mul_le_mul_of_nonneg_right h1 hfac2
      have h3 := mul_le_mul_of_nonneg_right h2 hCw_nn
      calc Real.pi⁻¹ ^ (2 * n) * (2 : ℝ) ^ (2 * n) * symbolNorm N (locSymbol n a k) *
              (4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n) * Cw
          = Real.pi⁻¹ ^ (2 * n) * (2 : ℝ) ^ (2 * n) * symbolNorm N (locSymbol n a k) *
              ((4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n)) * Cw := by ring
        _ ≤ Real.pi⁻¹ ^ (2 * n) * (2 : ℝ) ^ (2 * n) *
              ((N + 1 : ℝ) * (2 : ℝ) ^ N *
                symbolNorm N (fun z => (phasePartition n z : ℂ)) * symbolNorm N a) *
              ((4 : ℝ) ^ N * (2 : ℝ) ^ (2 * n)) * Cw := h3
        _ = _ := by ring
    exact (hdec_coh k hk).trans (mul_le_mul_of_nonneg_right hsqrt_le
      (Real.rpow_nonneg (by linarith [boxNorm_nonneg k]) _))
  · push Not at hk
    have hdom_k : domFin k = ‖locWeylOp n a ha k (schrodingerOp b (gaussGround (Rn n)))‖ := by
      simp only [domFin, hk, ↓reduceIte]
    have hnn : 0 ≤ K_coh * (1 + boxNorm k) ^ (-(2 * n + 1 : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith [boxNorm_nonneg k]) _)
    exact le_add_of_nonneg_of_le hnn hdom_k.symm.le

private lemma tendsto_latticeBox_atTop (n : ℕ) :
    Tendsto (latticeBox n) atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun F => ?_
  let R : ℕ := F.sup fun k =>
    (Finset.univ : Finset (Fin n ⊕ Fin n)).sup fun l => (Sum.elim k.1 k.2 l).natAbs
  refine Filter.eventually_atTop.mpr ⟨R, fun m hm k hk => ?_⟩
  have hle : ∀ l : Fin n ⊕ Fin n, (Sum.elim k.1 k.2 l).natAbs ≤ m := fun l =>
    ((Finset.le_sup (f := fun l => (Sum.elim k.1 k.2 l).natAbs) (Finset.mem_univ l)).trans
      (Finset.le_sup (f := fun k =>
        (Finset.univ : Finset (Fin n ⊕ Fin n)).sup fun l => (Sum.elim k.1 k.2 l).natAbs) hk)).trans
      hm
  simp only [latticeBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := hle (Sum.inl j); dsimp only [Sum.elim_inl] at this; omega
  · have := hle (Sum.inr j); dsimp only [Sum.elim_inr] at this; omega

theorem exists_weylOp1Bounded (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) :
    ∃ L : L2 (Rn n) →L[ℂ] L2 (Rn n),
      ‖L‖ ≤ cvConst n * symbolNorm (cvOrder n) a ∧
      ∀ ψ : L2 (Rn n),
        Tendsto (fun R : ℕ => ∑ k ∈ latticeBox n R, locWeylOp n a ha k ψ) atTop (𝓝 (L ψ)) := by
  let S : ℕ → (L2 (Rn n) →L[ℂ] L2 (Rn n)) := fun R => ∑ k ∈ latticeBox n R, locWeylOp n a ha k
  let D : Submodule ℂ (L2 (Rn n)) :=
    Submodule.span ℂ (Set.range fun b : Rn n × Rn n => schrodingerOp b (gaussGround (Rn n)))
  have hD : D.topologicalClosure = ⊤ := by
    have h := dense_span_schrodingerWeyl_gaussGround (V := Rn n)
    change (Submodule.span ℂ (Set.range fun b : Rn n × Rn n =>
      (schrodingerWeyl (Rn n)).op b (gaussGround (Rn n)))).topologicalClosure = ⊤ at h
    simpa [D, schrodingerWeyl_op] using h
  have hconv : ∀ ψ ∈ D, ∃ y : L2 (Rn n), Tendsto (fun R : ℕ => S R ψ) atTop (𝓝 y) := by
    intro ψ hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨b, rfl⟩
      have hsum : Summable (fun k => locWeylOp n a ha k (schrodingerOp b (gaussGround (Rn n)))) :=
        Summable.of_norm (summable_locWeylOp_coherent ha b)
      refine ⟨∑' k, locWeylOp n a ha k (schrodingerOp b (gaussGround (Rn n))), ?_⟩
      have ht := hsum.hasSum.comp (tendsto_latticeBox_atTop n)
      simpa [S, Function.comp_def, sum_apply] using ht
    · exact ⟨0, by simp [S]⟩
    · rintro x y _ _ ⟨yx, hx⟩ ⟨yy, hy⟩
      refine ⟨yx + yy, ?_⟩
      simpa [S, map_add] using hx.add hy
    · rintro c x _ ⟨yx, hx⟩
      refine ⟨c • yx, ?_⟩
      simpa [S, map_smul] using hx.const_smul c
  have h := cotlar_stein_strong S (mul_nonneg (cvConst_nonneg n) (symbolNorm_nonneg _ _))
    (fun R => norm_sum_locWeylOp_le ha (latticeBox n R)) D hD hconv
  simpa [S, sum_apply] using h

/-- Bounded Weyl quantization operator `Op_1^w(a) : L²(ℝⁿ) →L[ℂ] L²(ℝⁿ)` for
`a ∈ C_b^{4n+2}(ℝⁿ × ℝⁿ)`, defined by strong Cotlar–Stein summation. -/
def weylOp1Bounded (n : ℕ) (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n) a) :
    L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  (exists_weylOp1Bounded n a ha).choose

theorem norm_weylOp1Bounded_le (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) :
    ‖weylOp1Bounded n a ha‖ ≤ cvConst n * symbolNorm (cvOrder n) a := by
  exact (exists_weylOp1Bounded n a ha).choose_spec.1

theorem tendsto_weylOp1Bounded (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) (ψ : L2 (Rn n)) :
    Tendsto (fun R : ℕ => ∑ k ∈ latticeBox n R, locWeylOp n a ha k ψ)
      atTop (𝓝 (weylOp1Bounded n a ha ψ)) := by
  exact (exists_weylOp1Bounded n a ha).choose_spec.2 ψ

/-- Exact Wigner pairing of `weylOp1Bounded` on any two coherent states. -/
theorem inner_weylOp1Bounded_coherent (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) (b₁ b₂ : Rn n × Rn n) :
    ⟪schrodingerOp b₂ (gaussGround (Rn n)),
      weylOp1Bounded n a ha (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ =
      ∫ z : Rn n × Rn n, a z *
        wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
          (schrodingerOp b₂ (gaussGround (Rn n))) z := by
  have ht := (continuous_const.inner continuous_id :
      Continuous fun ψ : L2 (Rn n) => ⟪schrodingerOp b₂ (gaussGround (Rn n)), ψ⟫_ℂ)
    |>.continuousAt.tendsto.comp
    (tendsto_weylOp1Bounded n a ha (schrodingerOp b₁ (gaussGround (Rn n))))
  have hsum_eq : ∀ R : ℕ,
      ⟪schrodingerOp b₂ (gaussGround (Rn n)),
        ∑ k ∈ latticeBox n R, locWeylOp n a ha k (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ =
      ∫ z, ((∑ k ∈ latticeBox n R, phasePartition n (z - latticePoint k) : ℝ) : ℂ) *
        (a z * wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
          (schrodingerOp b₂ (gaussGround (Rn n))) z) := fun R => by
    rw [inner_sum]
    simp_rw [locWeylOp, inner_weylOp1_eq_integral_wigner]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp_rw [locSymbol, mul_assoc]
      rw [← Finset.sum_mul, Complex.ofReal_sum]
    · intro k _
      have hw_bd := wignerTransform_norm_le (schrodingerOp b₁ (gaussGround (Rn n)))
        (schrodingerOp b₂ (gaussGround (Rn n)))
      refine ((locSymbol_integrable ha k).norm.mul_const
        (Real.pi⁻¹ ^ n * ‖schrodingerOp b₁ (gaussGround (Rn n))‖ *
          ‖schrodingerOp b₂ (gaussGround (Rn n))‖)).mono'
        ((locSymbol_integrable ha k).aestronglyMeasurable.mul
          (continuous_wignerTransform _ _).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [norm_mul]
          have h1 := hw_bd z; rw [finrank_euclideanSpace_fin] at h1
          exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have hlim_rhs : Tendsto (fun R : ℕ =>
      ∫ z, ((∑ k ∈ latticeBox n R, phasePartition n (z - latticePoint k) : ℝ) : ℂ) *
        (a z * wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
          (schrodingerOp b₂ (gaussGround (Rn n))) z)) atTop
      (𝓝 (∫ z, a z * wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
        (schrodingerOp b₂ (gaussGround (Rn n))) z)) := by
    have ha_bd0 : ∀ z, ‖a z‖ ≤ symbolOrderNorm 0 a := fun z => by
      simpa [norm_iteratedFDeriv_zero] using
        norm_iteratedFDeriv_le_symbolOrderNorm ha (Nat.zero_le _) z
    have hdom : Integrable (fun z => symbolOrderNorm 0 a *
        ‖wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
          (schrodingerOp b₂ (gaussGround (Rn n))) z‖) volume :=
      (wignerTransform_coherent_integrable n b₁ b₂).norm.const_mul _
    refine tendsto_integral_of_dominated_convergence _ (fun R => ?_) hdom (fun R => ?_) ?_
    · refine ((Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
          (phasePartition_contDiff n).continuous.comp (continuous_id.sub continuous_const))).mul
        (ha.1.continuous.mul (continuous_wignerTransform _ _))).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      have hsum_le : ∑ k ∈ latticeBox n R, phasePartition n (z - latticePoint k) ≤ 1 := by
        set M := max R (⌈‖z‖⌉₊ + 2)
        have hsub : latticeBox n R ⊆ latticeBox n M := fun k hk => by
          simp only [latticeBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
          constructor <;> intro j <;> have h1 := hk.1 j <;> have h2 := hk.2 j <;> omega
        calc ∑ k ∈ latticeBox n R, phasePartition n (z - latticePoint k)
            ≤ ∑ k ∈ latticeBox n M, phasePartition n (z - latticePoint k) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => phasePartition_nonneg n _
          _ = 1 := sum_phasePartition_eq_one z fun k hk => by
              simp only [latticeBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
              have hM : (⌈‖z‖⌉₊ + 2 : ℝ) ≤ (M : ℝ) := by
                exact_mod_cast le_max_right R (⌈‖z‖⌉₊ + 2)
              have hz_le : ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
              have hbd_c : ∀ l : Fin n ⊕ Fin n,
                  -(M : ℤ) ≤ Sum.elim k.1 k.2 l ∧ Sum.elim k.1 k.2 l ≤ (M : ℤ) := fun l => by
                have hl := hk l
                have hfl : |phaseToSum n z l| ≤ ‖z‖ := by
                  cases l with
                  | inl r => exact (PiLp.norm_apply_le z.1 r).trans (le_max_left _ _)
                  | inr r => exact (PiLp.norm_apply_le z.2 r).trans (le_max_right _ _)
                have hlo_r : -(M : ℝ) ≤ (⌊phaseToSum n z l⌋ - 1 : ℝ) := by
                  linarith [Int.sub_one_lt_floor (phaseToSum n z l), (abs_le.mp hfl).1]
                have hhi_r : (⌊phaseToSum n z l⌋ + 1 : ℝ) ≤ (M : ℝ) := by
                  linarith [Int.floor_le (phaseToSum n z l), (abs_le.mp hfl).2]
                have hlo_z : -(M : ℤ) ≤ ⌊phaseToSum n z l⌋ - 1 := by exact_mod_cast hlo_r
                have hhi_z : ⌊phaseToSum n z l⌋ + 1 ≤ (M : ℤ) := by exact_mod_cast hhi_r
                exact ⟨hlo_z.trans hl.1, hl.2.trans hhi_z⟩
              exact ⟨fun j => hbd_c (Sum.inl j), fun j => hbd_c (Sum.inr j)⟩
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => phasePartition_nonneg n _)]
      calc _ ≤ 1 * (symbolOrderNorm 0 a * ‖wignerTransform _ _ z‖) :=
            mul_le_mul hsum_le (mul_le_mul_of_nonneg_right (ha_bd0 z) (norm_nonneg _))
              (by positivity) zero_le_one
        _ = _ := one_mul _
    · refine Eventually.of_forall fun z => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (⌈‖z‖⌉₊ + 2)] with R hR
      rw [sum_phasePartition_eq_one z fun k hk => by
        simp only [latticeBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
        have hM : (⌈‖z‖⌉₊ + 2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        have hz_le : ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
        have hbd_c : ∀ l : Fin n ⊕ Fin n,
            -(R : ℤ) ≤ Sum.elim k.1 k.2 l ∧ Sum.elim k.1 k.2 l ≤ (R : ℤ) := fun l => by
          have hl := hk l
          have hfl : |phaseToSum n z l| ≤ ‖z‖ := by
            cases l with
            | inl r => exact (PiLp.norm_apply_le z.1 r).trans (le_max_left _ _)
            | inr r => exact (PiLp.norm_apply_le z.2 r).trans (le_max_right _ _)
          have hlo_r : -(R : ℝ) ≤ (⌊phaseToSum n z l⌋ - 1 : ℝ) := by
            linarith [Int.sub_one_lt_floor (phaseToSum n z l), (abs_le.mp hfl).1]
          have hhi_r : (⌊phaseToSum n z l⌋ + 1 : ℝ) ≤ (R : ℝ) := by
            linarith [Int.floor_le (phaseToSum n z l), (abs_le.mp hfl).2]
          have hlo_z : -(R : ℤ) ≤ ⌊phaseToSum n z l⌋ - 1 := by exact_mod_cast hlo_r
          have hhi_z : ⌊phaseToSum n z l⌋ + 1 ≤ (R : ℤ) := by exact_mod_cast hhi_r
          exact ⟨hlo_z.trans hl.1, hl.2.trans hhi_z⟩
        exact ⟨fun j => hbd_c (Sum.inl j), fun j => hbd_c (Sum.inr j)⟩]
      simp
  exact tendsto_nhds_unique ht (by simpa only [Function.comp_def, hsum_eq] using hlim_rhs)

theorem weylOp1Bounded_one (n : ℕ) :
    weylOp1Bounded n (fun _ => 1) (IsBoundedSymbol.const n (cvOrder n) 1) = 1 := by
  refine ext_of_inner_coherent _ _ fun b₁ b₂ => ?_
  rw [inner_weylOp1Bounded_coherent, one_apply_eq_self]
  simp_rw [one_mul, wignerTransform_coherent]
  set c : Rn n × Rn n := (1 / 2 : ℝ) • (b₁ + b₂)
  have htr := integral_add_right_eq_self (μ := (volume : Measure (Rn n × Rn n)))
    (fun z : Rn n × Rn n =>
      ((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
        Complex.exp (Complex.I / 2 * (sympForm b₁ b₂ : ℂ) +
          Complex.I * (sympForm z (b₁ - b₂) : ℂ)) *
        Complex.exp (-((‖z.1 - c.1‖ ^ 2 + ‖z.2 - c.2‖ ^ 2 : ℝ) : ℂ))) c
  simp only [c, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at htr
  rw [← htr]
  have hrew : ∀ u : Rn n × Rn n,
      ((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
        Complex.exp (Complex.I / 2 * (sympForm b₁ b₂ : ℂ) +
          Complex.I * (sympForm (u + c) (b₁ - b₂) : ℂ)) *
        Complex.exp (-((‖(u + c).1 - c.1‖ ^ 2 + ‖(u + c).2 - c.2‖ ^ 2 : ℝ) : ℂ)) =
      (((Real.pi⁻¹ ^ n : ℝ) : ℂ) * Complex.exp (-(Complex.I / 2) * (sympForm b₁ b₂ : ℂ))) *
      (Complex.exp (-(1 : ℂ) * (‖u.1‖ ^ 2 : ℂ) + Complex.I * (⟪b₁.2 - b₂.2, u.1⟫_ℝ : ℂ)) *
       Complex.exp (-(1 : ℂ) * (‖u.2‖ ^ 2 : ℂ) +
         Complex.I * (⟪-(b₁.1 - b₂.1), u.2⟫_ℝ : ℂ))) := fun u => by
    have hsf : sympForm (u + c) (b₁ - b₂) = sympForm u (b₁ - b₂) - sympForm b₁ b₂ := by
      rw [sympForm_add_left]; congr 1
      dsimp only [c]
      rw [sympForm_smul_left, sympForm_add_left, sympForm_sub_right b₁ b₁ b₂,
        sympForm_sub_right b₂ b₁ b₂, sympForm_self, sympForm_self, sympForm_skew b₂ b₁]; ring
    have hlin : sympForm u (b₁ - b₂) = ⟪b₁.2 - b₂.2, u.1⟫_ℝ + ⟪-(b₁.1 - b₂.1), u.2⟫_ℝ := by
      unfold sympForm
      simp only [Prod.fst_sub, Prod.snd_sub, inner_neg_left]
      rw [real_inner_comm u.1, real_inner_comm u.2]; ring
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, mul_assoc, ← Complex.exp_add]
    congr 2; rw [hsf, hlin]; push_cast; ring
  simp only [c, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hrew
  rw [integral_congr_ae (Eventually.of_forall hrew)]
  rw [integral_const_mul]
  change _ * ∫ u : Rn n × Rn n,
    Complex.exp (-(1 : ℂ) * (‖u.1‖ ^ 2 : ℂ) + Complex.I * (⟪b₁.2 - b₂.2, u.1⟫_ℝ : ℂ)) *
    Complex.exp (-(1 : ℂ) * (‖u.2‖ ^ 2 : ℂ) + Complex.I * (⟪-(b₁.1 - b₂.1), u.2⟫_ℝ : ℂ))
    ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod_mul
    (f := fun x : Rn n =>
      Complex.exp (-(1 : ℂ) * (‖x‖ ^ 2 : ℂ) + Complex.I * (⟪b₁.2 - b₂.2, x⟫_ℝ : ℂ)))
    (g := fun y : Rn n =>
      Complex.exp (-(1 : ℂ) * (‖y‖ ^ 2 : ℂ) + Complex.I * (⟪-(b₁.1 - b₂.1), y⟫_ℝ : ℂ)))]
  have hG : ∀ d : Rn n,
      ∫ v : Rn n, Complex.exp (-(1 : ℂ) * (‖v‖ ^ 2 : ℂ) + Complex.I * (⟪d, v⟫_ℝ : ℂ)) =
        (Real.pi : ℂ) ^ ((n : ℂ) / 2) * Complex.exp (-((‖d‖ ^ 2 : ℝ) : ℂ) / 4) := fun d => by
    have hmp := (PiLp.volume_preserving_toLp (Fin n)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (fun v : Rn n => Complex.exp (-(1 : ℂ) * (‖v‖ ^ 2 : ℂ) + Complex.I * (⟪d, v⟫_ℝ : ℂ)))
    simp only [MeasurableEquiv.coe_toLp] at hmp
    rw [← hmp]
    have hc : (fun x : Fin n → ℝ =>
        Complex.exp (-(1 : ℂ) * (‖WithLp.toLp 2 x‖ ^ 2 : ℂ) +
          Complex.I * (⟪d, WithLp.toLp 2 x⟫_ℝ : ℂ))) =
        fun x => Complex.exp (-(1 : ℂ) * ∑ j : Fin n, (x j : ℂ) ^ 2 +
          ∑ j : Fin n, (Complex.I * (d.ofLp j : ℂ)) * (x j : ℂ)) := by
      ext x; congr 1
      have hn : (‖WithLp.toLp 2 x‖ ^ 2 : ℂ) = ∑ j : Fin n, (x j : ℂ) ^ 2 := by
        exact_mod_cast (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)).trans
          (by simp [Real.norm_eq_abs, sq_abs])
      have hi : (⟪d, WithLp.toLp 2 x⟫_ℝ : ℂ) = ∑ j : Fin n, (d.ofLp j : ℂ) * (x j : ℂ) := by
        rw [PiLp.inner_apply]; push_cast
        exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      rw [hn, hi, Finset.mul_sum, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hc, GaussianFourier.integral_cexp_neg_mul_sum_add (b := (1 : ℂ)) one_pos,
      div_one, Fintype.card_fin]
    congr 2
    have hn : ((‖d‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin n, (d.ofLp j : ℂ) ^ 2 := by
      exact_mod_cast (EuclideanSpace.norm_sq_eq d).trans (by simp [Real.norm_eq_abs, sq_abs])
    rw [show (4 * (1 : ℂ)) = 4 by ring, hn, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, Complex.I_sq]; ring
  rw [hG (b₁.2 - b₂.2), hG (-(b₁.1 - b₂.1)), norm_neg,
    show ⟪schrodingerOp b₂ (gaussGround (Rn n)), schrodingerOp b₁ (gaussGround (Rn n))⟫_ℂ =
      ⟪schrodingerOp b₂ (gaussGround (Rn n)),
        schrodingerOp 0 (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ by
      have h0 := (schrodingerWeyl (Rn n)).op_zero; rw [schrodingerWeyl_op] at h0; rw [h0]; rfl,
    inner_coherent_schrodingerOp, sympForm_zero_right, Complex.ofReal_zero, mul_zero, zero_sub]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add]
  have hpi : ((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
      ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ ((n : ℂ) / 2)) = 1 := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast Real.pi_pos.ne'),
      show (n : ℂ) / 2 + (n : ℂ) / 2 = (n : ℂ) by ring, Complex.cpow_natCast,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ Real.pi_pos.ne',
      one_pow, Complex.ofReal_one]
  rw [mul_mul_mul_comm ((Real.pi : ℂ) ^ ((n : ℂ) / 2)), ← Complex.exp_add]
  calc ((Real.pi⁻¹ ^ n : ℝ) : ℂ) * Complex.exp (-(Complex.I / 2) * (sympForm b₁ b₂ : ℂ)) *
        ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) *
          Complex.exp (-((‖b₁.2 - b₂.2‖ ^ 2 : ℝ) : ℂ) / 4 +
            -((‖b₁.1 - b₂.1‖ ^ 2 : ℝ) : ℂ) / 4))
      = (((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
          ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ ((n : ℂ) / 2))) *
        (Complex.exp (-(Complex.I / 2) * (sympForm b₁ b₂ : ℂ)) *
          Complex.exp (-((‖b₁.2 - b₂.2‖ ^ 2 : ℝ) : ℂ) / 4 +
            -((‖b₁.1 - b₂.1‖ ^ 2 : ℝ) : ℂ) / 4)) := by ring
    _ = Complex.exp (-(Complex.I / 2 * (sympForm b₁ b₂ : ℂ))) *
        Complex.exp (-((‖b₁.1 - b₂.1‖ ^ 2 + ‖b₁.2 - b₂.2‖ ^ 2 : ℝ) : ℂ) / 4) := by
        rw [hpi, one_mul]; congr 1
        · congr 1; ring
        · congr 1; push_cast; ring

theorem weylOp1Bounded_sub (n : ℕ) (a b : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) (hb : IsBoundedSymbol n (cvOrder n) b) :
    weylOp1Bounded n (a - b) (ha.sub hb) = weylOp1Bounded n a ha - weylOp1Bounded n b hb := by
  refine ext_of_inner_coherent _ _ fun b₁ b₂ => ?_
  rw [inner_weylOp1Bounded_coherent, sub_apply, inner_sub_right,
    inner_weylOp1Bounded_coherent, inner_weylOp1Bounded_coherent]
  have hi : ∀ {c : Rn n × Rn n → ℂ}, IsBoundedSymbol n (cvOrder n) c →
      Integrable (fun z => c z * wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
        (schrodingerOp b₂ (gaussGround (Rn n))) z) volume := fun hc =>
    ((wignerTransform_coherent_integrable n b₁ b₂).norm.const_mul (symbolOrderNorm 0 _)).mono'
      (hc.1.continuous.mul (continuous_wignerTransform _ _)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [norm_iteratedFDeriv_zero] using
            norm_iteratedFDeriv_le_symbolOrderNorm hc (Nat.zero_le _) z)
          (norm_nonneg _))
  simp_rw [Pi.sub_apply, sub_mul]
  exact integral_sub (hi ha) (hi hb)

theorem weylOp1Bounded_eq_weylOp1 (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) (hint : Integrable a volume) :
    weylOp1Bounded n a ha = weylOp1 n a hint := by
  refine ext_of_inner_coherent _ _ fun b₁ b₂ => ?_
  rw [inner_weylOp1Bounded_coherent, inner_weylOp1_eq_integral_wigner]

theorem weylOp1Bounded_adjoint (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) :
    (weylOp1Bounded n a ha).adjoint = weylOp1Bounded n (star ∘ a) ha.star_comp := by
  refine ext_of_inner_coherent _ _ fun b₁ b₂ => ?_
  rw [adjoint_inner_right,
    ← inner_conj_symm (weylOp1Bounded n a ha (schrodingerOp b₂ (gaussGround (Rn n)))),
    inner_weylOp1Bounded_coherent, inner_weylOp1Bounded_coherent, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [Function.comp_apply]
  rw [← Complex.star_def, star_mul, wignerTransform_star, mul_comm]

/-- Semiclassical bounded Weyl quantization `Op_ℏ^w(a)` for `ℏ > 0` and
`a ∈ C_b^{4n+2}(ℝⁿ × ℝⁿ)`. -/
def weylOpHBounded (n : ℕ) (h : ℝ) (hh : 0 < h) (a : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  let U := semiclassicalScale n h hh
  U.toLinearIsometry.toContinuousLinearMap ∘L
    weylOp1Bounded n (fun z => a (Real.sqrt h • z)) (ha.scale (Real.sqrt h)) ∘L
    U.symm.toLinearIsometry.toContinuousLinearMap

/-- **Calderón–Vaillancourt `ℏ`-uniform bound** for all `0 < ℏ ≤ 1`:
`‖Op_ℏ^w(a)‖ ≤ C_{CV}(n) ‖a‖_{C_b^{4n+2}}`. -/
theorem norm_weylOpHBounded_le_uniform (n : ℕ) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n) a) :
    ‖weylOpHBounded n h hh a ha‖ ≤ cvConst n * symbolNorm (cvOrder n) a := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hsh1 : Real.sqrt h ≤ 1 := by
    calc Real.sqrt h ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hh1
      _ = 1 := Real.sqrt_one
  refine opNorm_le_bound _ (mul_nonneg (cvConst_nonneg n) (symbolNorm_nonneg _ _)) fun ψ => ?_
  change ‖semiclassicalScale n h hh
    (weylOp1Bounded n _ _ ((semiclassicalScale n h hh).symm ψ))‖ ≤ _
  rw [(semiclassicalScale n h hh).norm_map]
  have hbd := norm_weylOp1Bounded_le n (fun z => a (Real.sqrt h • z)) (ha.scale (Real.sqrt h))
  have hsn : symbolNorm (cvOrder n) (fun z => a (Real.sqrt h • z)) ≤ symbolNorm (cvOrder n) a := by
    unfold symbolNorm
    refine Finset.sum_le_sum fun m hm => ?_
    rw [symbolOrderNorm_scale ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hsh.ne',
      abs_of_pos hsh]
    calc Real.sqrt h ^ m * symbolOrderNorm m a
        ≤ 1 * symbolOrderNorm m a :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hsh.le hsh1) (symbolOrderNorm_nonneg m a)
      _ = symbolOrderNorm m a := one_mul _
  calc _ ≤ (cvConst n * symbolNorm (cvOrder n) (fun z => a (Real.sqrt h • z))) *
          ‖(semiclassicalScale n h hh).symm ψ‖ :=
        (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
    _ = cvConst n * symbolNorm (cvOrder n) (fun z => a (Real.sqrt h • z)) * ‖ψ‖ := by
        rw [(semiclassicalScale n h hh).symm.norm_map]
    _ ≤ cvConst n * symbolNorm (cvOrder n) a * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsn (cvConst_nonneg n)) (norm_nonneg ψ)

theorem weylOpHBounded_sub (n : ℕ) (h : ℝ) (hh : 0 < h) (a b : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) (hb : IsBoundedSymbol n (cvOrder n) b) :
    weylOpHBounded n h hh (a - b) (ha.sub hb) =
      weylOpHBounded n h hh a ha - weylOpHBounded n h hh b hb := by
  ext ψ : 1
  change semiclassicalScale n h hh
      (weylOp1Bounded n _ _ ((semiclassicalScale n h hh).symm ψ)) =
    semiclassicalScale n h hh (weylOp1Bounded n _ _ ((semiclassicalScale n h hh).symm ψ)) -
    semiclassicalScale n h hh (weylOp1Bounded n _ _ ((semiclassicalScale n h hh).symm ψ))
  have heq : weylOp1Bounded n (fun z => (a - b) (Real.sqrt h • z)) ((ha.sub hb).scale _) =
      weylOp1Bounded n (fun z => a (Real.sqrt h • z)) (ha.scale _) -
      weylOp1Bounded n (fun z => b (Real.sqrt h • z)) (hb.scale _) :=
    weylOp1Bounded_sub n _ _ (ha.scale _) (hb.scale _)
  rw [heq, sub_apply, map_sub]

theorem weylOpHBounded_one (n : ℕ) (h : ℝ) (hh : 0 < h) :
    weylOpHBounded n h hh (fun _ => 1) (IsBoundedSymbol.const n (cvOrder n) 1) = 1 := by
  ext ψ : 1
  change semiclassicalScale n h hh
    (weylOp1Bounded n (fun _ => 1) (IsBoundedSymbol.const n (cvOrder n) 1)
      ((semiclassicalScale n h hh).symm ψ)) = ψ
  rw [weylOp1Bounded_one, one_apply_eq_self,
    (semiclassicalScale n h hh).apply_symm_apply]

theorem weylOpHBounded_eq_weylOpH (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n) a) (hint : Integrable a volume) :
    weylOpHBounded n h hh a ha = weylOpH n h hh a hint := by
  unfold weylOpHBounded weylOpH
  rw [weylOp1Bounded_eq_weylOp1 n _ _ (hint.comp_smul (Real.sqrt_pos.mpr hh).ne')]

theorem weylOpHBounded_adjoint (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n) a) :
    (weylOpHBounded n h hh a ha).adjoint = weylOpHBounded n h hh (star ∘ a) ha.star_comp := by
  ext ψ : 1; refine ext_inner_left ℂ fun φ => ?_
  rw [adjoint_inner_right]
  change ⟪semiclassicalScale n h hh (weylOp1Bounded n _ _ ((semiclassicalScale n h hh).symm φ)),
      ψ⟫_ℂ =
    ⟪φ, semiclassicalScale n h hh (weylOp1Bounded n _ _ ((semiclassicalScale n h hh).symm ψ))⟫_ℂ
  rw [← (semiclassicalScale n h hh).symm.inner_map_map,
    (semiclassicalScale n h hh).symm_apply_apply,
    ← (semiclassicalScale n h hh).symm.inner_map_map φ,
    (semiclassicalScale n h hh).symm_apply_apply,
    ← adjoint_inner_right, weylOp1Bounded_adjoint]
  rfl

/-- **Theorem 3.2 (`thm:q2-calderon-vaillancourt`)**:
Semiclassical `ℏ`-uniform Calderón–Vaillancourt `L²` operator-norm bound for bounded `C^{4n+2}`
symbols, agreement with Bochner-integral quantization on `L¹`, unitality, and adjoint symmetry. -/
theorem thm_calderon_vaillancourt (n : ℕ) :
    0 ≤ cvConst n ∧
    (∀ (h : ℝ) (hh : 0 < h), h ≤ 1 →
      ∀ (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n) a),
        ‖weylOpHBounded n h hh a ha‖ ≤ cvConst n * symbolNorm (cvOrder n) a) ∧
    (∀ (h : ℝ) (hh : 0 < h),
      weylOpHBounded n h hh (fun _ => 1) (IsBoundedSymbol.const n (cvOrder n) 1) = 1) ∧
    (∀ (h : ℝ) (hh : 0 < h) (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n) a)
        (hint : Integrable a volume),
      weylOpHBounded n h hh a ha = weylOpH n h hh a hint) ∧
    (∀ (h : ℝ) (hh : 0 < h) (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n) a),
      (weylOpHBounded n h hh a ha).adjoint = weylOpHBounded n h hh (star ∘ a) ha.star_comp) :=
  ⟨cvConst_nonneg n,
   fun _ hh hh1 a ha => norm_weylOpHBounded_le_uniform n hh hh1 a ha,
   fun h hh => weylOpHBounded_one n h hh,
   fun h hh a ha hint => weylOpHBounded_eq_weylOpH n h hh a ha hint,
   fun h hh a ha => weylOpHBounded_adjoint n h hh a ha⟩

end BoundedExtension

end BotgeQuantum2Lean.Semiclassical
