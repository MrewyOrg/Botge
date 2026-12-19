/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3PoissonInstanton

/-!
# Torus (`g = 1`) Theta Decomposition, Poisson Dual, and Small-`t` Limit

Splits the genus-1 torus portion of Pillar 5 from `SU3PoissonInstanton` to keep every module
comfortably below the 1,500-line ceiling:
1. One-dimensional wall theta series `a2ThetaWall` and its exact 1D Poisson dual
   `a2ThetaWall_poisson`.
2. Torus theta decomposition `su3Torus_theta_decomp` removing the three Weyl reflection walls.
3. Exact torus Poisson dual `su3Torus_poisson_dual` and small-`t` limit
   `t · Z_{T²}^{(0)}(t) → 2√3 π / 3`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter Topology

/-! ### Part 5: Torus (`g = 1`) Theta Decomposition, Poisson Dual, and Small-`t` Limit -/

/-- One-dimensional wall theta series `Θ₁(t; m) = ∑_{a ∈ ℤ} exp(-(t/6) a² + i (2π m / 3) a)`. -/
noncomputable def a2ThetaWall (m : ℕ) (t : ℝ) : ℂ :=
  ∑' a : ℤ, Complex.exp (-((t : ℂ) / 6) * (a : ℂ) ^ 2 +
    Complex.I * (((m : ℝ) * (2 * Real.pi / 3) * (a : ℝ) : ℝ) : ℂ))

private theorem summable_a2ThetaWall (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun a : ℤ => Complex.exp (-((t : ℂ) / 6) * (a : ℂ) ^ 2 +
      Complex.I * (((m : ℝ) * (2 * Real.pi / 3) * (a : ℝ) : ℝ) : ℂ))) := by
  have hs := summable_a2ThetaTerm ht ((m : ℝ) * (2 * Real.pi / 3)) ((m : ℝ) * (2 * Real.pi / 3))
  exact (hs.comp_injective (show Function.Injective (fun a : ℤ => (a, (0 : ℤ))) from
    fun _ _ h => congrArg Prod.fst h)).congr
    fun a => by dsimp [Function.comp_def]; unfold a2ThetaTerm; congr 1; push_cast; ring

/-- Exact 1D Poisson dual of the wall theta series `a2ThetaWall`. -/
theorem a2ThetaWall_poisson (m : ℕ) {t : ℝ} (ht : 0 < t) :
    a2ThetaWall m t =
      ((Real.sqrt (6 * Real.pi / t) : ℝ) : ℂ) *
        ∑' k : ℤ, Complex.exp (-(6 * Real.pi ^ 2 * ((k : ℝ) + (m : ℝ) / 3) ^ 2 / t : ℝ)) := by
  let ap : ℂ := ((t / (6 * Real.pi) : ℝ) : ℂ)
  let bp : ℂ := Complex.I * ((m : ℝ) * (2 * Real.pi / 3) : ℝ) / (2 * (Real.pi : ℂ))
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hap : 0 < ap.re := by dsimp [ap]; positivity
  have hps := Complex.tsum_exp_neg_quadratic hap bp
  unfold a2ThetaWall
  have hLHS : ∀ a : ℤ, Complex.exp (-((t : ℂ) / 6) * (a : ℂ) ^ 2 +
        Complex.I * (((m : ℝ) * (2 * Real.pi / 3) * (a : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-Real.pi * ap * (a : ℂ) ^ 2 + 2 * Real.pi * bp * (a : ℂ)) := fun a => by
    congr 1; dsimp [ap, bp]; push_cast; field_simp [hpiC]
  have hRHS : ∀ k : ℤ, Complex.exp (-Real.pi / ap * ((-k : ℤ) + Complex.I * bp) ^ 2) =
      Complex.exp (-(6 * Real.pi ^ 2 * ((k : ℝ) + (m : ℝ) / 3) ^ 2 / t : ℝ)) := fun k => by
    congr 1; dsimp [ap, bp]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * hI
    push_cast; field_simp [htC, hpiC]; ring_nf; simp only [hI, hI4]; ring
  have hinv : (1 / ap ^ (1 / 2 : ℂ)) = ((Real.sqrt (6 * Real.pi / t) : ℝ) : ℂ) := by
    have hpos : 0 ≤ t / (6 * Real.pi) := by positivity
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [show ap = ((t / (6 * Real.pi) : ℝ) : ℂ) from rfl, h12, ← Complex.ofReal_cpow hpos,
      ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]
  simp_rw [hLHS, hps, hinv]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun k => hRHS k

/-- Exact torus (`g = 1`) theta decomposition removing the three Weyl reflection walls. -/
theorem su3Torus_theta_decomp (m : ℕ) {t : ℝ} (ht : 0 < t) :
    su3GenusZ 1 m t =
      (1 / 6 : ℂ) * Complex.exp ((t : ℂ) / 2) *
        (a2Theta t ((m : ℝ) * (2 * Real.pi / 3)) ((m : ℝ) * (2 * Real.pi / 3)) -
          3 * a2ThetaWall m t + 2) := by
  set φ : ℝ := (m : ℝ) * (2 * Real.pi / 3)
  have hsum := summable_a2ThetaTerm ht φ φ
  have hwall_eq : ∑' ab : ℤ × ℤ,
      (if ab.1 = 0 ∨ ab.2 = 0 ∨ ab.1 + ab.2 = 0 then a2ThetaTerm t φ φ ab else 0) =
      3 * a2ThetaWall m t - 2 := by
    have hs1 : Summable (fun ab : ℤ × ℤ => if ab.1 = 0 then a2ThetaTerm t φ φ ab else 0) :=
      Summable.of_norm_bounded (summable_a2Theta_poly ht 0 0) fun ab => by
        split_ifs <;>
          simp only [norm_a2ThetaTerm, norm_zero, pow_zero, mul_one, neg_mul, one_mul] <;>
          first | exact le_rfl | positivity
    have hs2 : Summable (fun ab : ℤ × ℤ => if ab.2 = 0 then a2ThetaTerm t φ φ ab else 0) :=
      Summable.of_norm_bounded (summable_a2Theta_poly ht 0 0) fun ab => by
        split_ifs <;>
          simp only [norm_a2ThetaTerm, norm_zero, pow_zero, mul_one, neg_mul, one_mul] <;>
          first | exact le_rfl | positivity
    have hs3 : Summable (fun ab : ℤ × ℤ => if ab.1 + ab.2 = 0 then a2ThetaTerm t φ φ ab else 0) :=
      Summable.of_norm_bounded (summable_a2Theta_poly ht 0 0) fun ab => by
        split_ifs <;>
          simp only [norm_a2ThetaTerm, norm_zero, pow_zero, mul_one, neg_mul, one_mul] <;>
          first | exact le_rfl | positivity
    have hs0 : Summable (fun ab : ℤ × ℤ => if ab = (0, 0) then a2ThetaTerm t φ φ ab else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) fun ab h => by simp at h; simp [h]
    have hpt : ∀ ab : ℤ × ℤ,
        (if ab.1 = 0 ∨ ab.2 = 0 ∨ ab.1 + ab.2 = 0 then a2ThetaTerm t φ φ ab else 0) =
          (if ab.1 = 0 then a2ThetaTerm t φ φ ab else 0) +
          (if ab.2 = 0 then a2ThetaTerm t φ φ ab else 0) +
          (if ab.1 + ab.2 = 0 then a2ThetaTerm t φ φ ab else 0) -
          2 * (if ab = (0, 0) then a2ThetaTerm t φ φ ab else 0) := fun ⟨a, b⟩ => by
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a + b = 0
      · subst ha hb; simp; ring
      · omega
      · subst ha; simp [hb]
      · subst ha; simp [hb]
      · subst hb; simp [ha]
      · subst hb; simp [ha]
      · simp [ha, hb, hab]
      · simp [ha, hb, hab]
    simp_rw [hpt]
    rw [((hs1.add hs2).add hs3).tsum_sub (hs0.mul_left 2), (hs1.add hs2).tsum_add hs3,
      hs1.tsum_add hs2, tsum_mul_left, tsum_ite_eq (0, 0) (fun ab => a2ThetaTerm t φ φ ab)]
    have h0val : a2ThetaTerm t φ φ (0, 0) = 1 := by unfold a2ThetaTerm; simp
    have hw2 : ∑' ab : ℤ × ℤ, (if ab.2 = 0 then a2ThetaTerm t φ φ ab else 0) =
        a2ThetaWall m t := by
      have := (hs2.tsum_prod' fun a => hs2.comp_injective
        (show Function.Injective (fun b : ℤ => (a, b)) from fun _ _ h => congrArg Prod.snd h))
      rw [this]; unfold a2ThetaWall; refine tsum_congr fun a => ?_
      rw [tsum_ite_eq 0 (fun b => a2ThetaTerm t φ φ (a, b))]
      unfold a2ThetaTerm; congr 1; dsimp [φ]; push_cast; ring
    have hw1 : ∑' ab : ℤ × ℤ, (if ab.1 = 0 then a2ThetaTerm t φ φ ab else 0) =
        a2ThetaWall m t := by
      rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
      have hcomm := (hs1.comp_injective (Equiv.prodComm ℤ ℤ).injective).tsum_prod' fun b =>
        (hs1.comp_injective (Equiv.prodComm ℤ ℤ).injective).comp_injective
          (show Function.Injective (fun a : ℤ => (b, a)) from fun _ _ h => congrArg Prod.snd h)
      dsimp only [Function.comp_def] at hcomm
      rw [hcomm]; unfold a2ThetaWall
      rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun b => ?_
      simp only [Equiv.neg_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
      rw [tsum_ite_eq 0 (fun a => a2ThetaTerm t φ φ (a, -b))]
      unfold a2ThetaTerm
      have hdiv : Complex.exp (-((t : ℂ) / 6) * (((0 ^ 2 + 0 * (-b) + (-b) ^ 2 : ℤ) : ℝ) : ℂ) +
            Complex.I * (((0 : ℝ) * φ + ((-b : ℤ) : ℝ) * (φ + φ) : ℝ) : ℂ)) /
          Complex.exp (-((t : ℂ) / 6) * ((b : ℤ) : ℂ) ^ 2 +
            Complex.I * (((m : ℝ) * (2 * Real.pi / 3) * ((b : ℤ) : ℝ) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_sub]
        have harg : (-((t : ℂ) / 6) * (((0 ^ 2 + 0 * (-b) + (-b) ^ 2 : ℤ) : ℝ) : ℂ) +
            Complex.I * (((0 : ℝ) * φ + ((-b : ℤ) : ℝ) * (φ + φ) : ℝ) : ℂ)) -
            (-((t : ℂ) / 6) * ((b : ℤ) : ℂ) ^ 2 +
              Complex.I * (((m : ℝ) * (2 * Real.pi / 3) * ((b : ℤ) : ℝ) : ℝ) : ℂ)) =
            ((-m * b : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [φ]; push_cast; ring
        rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      simp only [Int.cast_zero]
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hdiv
    have hw3 : ∑' ab : ℤ × ℤ, (if ab.1 + ab.2 = 0 then a2ThetaTerm t φ φ ab else 0) =
        a2ThetaWall m t := by
      have := (hs3.tsum_prod' fun a => hs3.comp_injective
        (show Function.Injective (fun b : ℤ => (a, b)) from fun _ _ h => congrArg Prod.snd h))
      rw [this]; unfold a2ThetaWall; rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun a => ?_
      simp only [Equiv.neg_apply]
      have hi : (∑' b : ℤ, if -a + b = 0 then a2ThetaTerm t φ φ (-a, b) else 0) =
          a2ThetaTerm t φ φ (-a, a) := by
        convert tsum_ite_eq a (fun b => a2ThetaTerm t φ φ (-a, b)) using 2
        ext b; simp [show -a + b = 0 ↔ b = a by omega]
      rw [hi]; unfold a2ThetaTerm; congr 1; dsimp [φ]; push_cast; ring
    rw [hw1, hw2, hw3, h0val]; ring
  have hbulk : ∑' ab : ℤ × ℤ,
      (if ab.1 = 0 ∨ ab.2 = 0 ∨ ab.1 + ab.2 = 0 then (0 : ℂ) else a2ThetaTerm t φ φ ab) =
      6 * Complex.exp (-(t : ℂ) / 2) * su3GenusZ 1 m t := by
    have hsb : Summable (fun ab : ℤ × ℤ =>
        if ab.1 = 0 ∨ ab.2 = 0 ∨ ab.1 + ab.2 = 0 then (0 : ℂ) else a2ThetaTerm t φ φ ab) :=
      Summable.of_norm_bounded (summable_a2Theta_poly ht 0 0) fun ab => by
        split_ifs <;>
          simp only [norm_a2ThetaTerm, norm_zero, pow_zero, mul_one, neg_mul, one_mul] <;>
          first | exact le_rfl | positivity
    rw [tsum_int_pair_eq_six_chambers hsb fun ab h => by simp [h]]
    rw [su3GenusZ_eq_tsum 1 m ht, ← tsum_mul_left]
    refine tsum_congr fun ⟨p, q⟩ => ?_
    have hterm : ∀ i : Fin 6,
        (if (su3ChamberEmb (i, (p, q))).1 = 0 ∨ (su3ChamberEmb (i, (p, q))).2 = 0 ∨
            (su3ChamberEmb (i, (p, q))).1 + (su3ChamberEmb (i, (p, q))).2 = 0 then (0 : ℂ)
          else a2ThetaTerm t φ φ (su3ChamberEmb (i, (p, q)))) =
        Complex.exp (-(t : ℂ) / 2) *
          (su3Zeta ^ (m * irrepTriality p q) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir p q : ℂ))) := fun i => by
      have hnz : ¬((su3ChamberEmb (i, (p, q))).1 = 0 ∨ (su3ChamberEmb (i, (p, q))).2 = 0 ∨
          (su3ChamberEmb (i, (p, q))).1 + (su3ChamberEmb (i, (p, q))).2 = 0) := by
        fin_cases i <;> simp only [su3ChamberEmb] <;> omega
      simp only [hnz, ↓reduceIte]
      rw [a2ThetaTerm_chamber_eq, exp_center_phase m,
        su3ChamberEmb_triality_mod, ← pow_mul, mul_comm (irrepTriality p q) m]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast
    rw [zpow_zero]; ring
  have htot : a2Theta t φ φ =
      6 * Complex.exp (-(t : ℂ) / 2) * su3GenusZ 1 m t + (3 * a2ThetaWall m t - 2) := by
    rw [← hbulk, ← hwall_eq]
    have hsw : Summable (fun ab : ℤ × ℤ =>
        if ab.1 = 0 ∨ ab.2 = 0 ∨ ab.1 + ab.2 = 0 then a2ThetaTerm t φ φ ab else 0) :=
      Summable.of_norm_bounded (summable_a2Theta_poly ht 0 0) fun ab => by
        split_ifs <;>
          simp only [norm_a2ThetaTerm, norm_zero, pow_zero, mul_one, neg_mul, one_mul] <;>
          first | exact le_rfl | positivity
    have hsb : Summable (fun ab : ℤ × ℤ =>
        if ab.1 = 0 ∨ ab.2 = 0 ∨ ab.1 + ab.2 = 0 then (0 : ℂ) else a2ThetaTerm t φ φ ab) :=
      Summable.of_norm_bounded (summable_a2Theta_poly ht 0 0) fun ab => by
        split_ifs <;>
          simp only [norm_a2ThetaTerm, norm_zero, pow_zero, mul_one, neg_mul, one_mul] <;>
          first | exact le_rfl | positivity
    rw [← hsb.tsum_add hsw]; unfold a2Theta
    exact tsum_congr fun ab => by split_ifs <;> ring
  have hec : Complex.exp ((t : ℂ) / 2) * Complex.exp (-(t : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add]; simp [show (t : ℂ) / 2 + -(t : ℂ) / 2 = 0 by ring]
  linear_combination ((1 / 6 : ℂ) * Complex.exp ((t : ℂ) / 2)) * (-htot) - su3GenusZ 1 m t * hec

/-- Exact Poisson dual of the torus (`g = 1`) partition function `su3GenusZ 1 m t`. -/
theorem su3Torus_poisson_dual (m : ℕ) {t : ℝ} (ht : 0 < t) :
    su3GenusZ 1 m t =
      (1 / 6 : ℂ) * Complex.exp ((t : ℂ) / 2) *
        (((4 * Real.sqrt 3 * Real.pi / t : ℝ) : ℂ) *
            ∑' k : ℤ × ℤ, a2DualTerm t ((m : ℝ) * (2 * Real.pi / 3))
              ((m : ℝ) * (2 * Real.pi / 3)) k -
          3 * ((Real.sqrt (6 * Real.pi / t) : ℝ) : ℂ) *
            ∑' k : ℤ, Complex.exp (-(6 * Real.pi ^ 2 * ((k : ℝ) + (m : ℝ) / 3) ^ 2 / t : ℝ)) +
          2) := by
  rw [su3Torus_theta_decomp m ht, a2Theta_poisson ht, a2ThetaWall_poisson m ht]; ring

private theorem summable_int_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun m : ℕ => Real.exp (-c * (m : ℝ) ^ 2)) := by
    have hgeom : Summable (fun m : ℕ => (Real.exp (-c)) ^ m) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun m => ?_
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      rcases m with _ | m'
      · norm_num
      · push_cast; nlinarith
    nlinarith
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hnat.congr fun m => by simp, hnat.congr fun m => by simp⟩

/-- Small-`t` asymptotic on the untwisted torus: `t · Z_{T²}^{(0)}(t) → 2√3 π / 3`. -/
theorem tendsto_su3Torus_untwisted_small_t :
    Tendsto (fun t : ℝ => t * (su3GenusZ 1 0 t).re) (𝓝[>] 0)
      (nhds (2 * Real.sqrt 3 * Real.pi / 3)) := by
  have h1d_tail : Tendsto (fun t : ℝ =>
      Real.sqrt t * ∑' k : ℤ, if k = 0 then (0 : ℝ) else
        Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t))) (𝓝[>] 0) (nhds 0) := by
    have hdom : Summable (fun k : ℤ => Real.exp (-(6 * Real.pi ^ 2) * (k : ℝ) ^ 2)) :=
      summable_int_exp_neg_sq (by positivity : 0 < 6 * Real.pi ^ 2)
    have hlim : Tendsto (fun t : ℝ => ∑' k : ℤ,
        if k = 0 then (0 : ℝ) else Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t)))
        (𝓝[>] 0) (nhds 0) := by
      have ht0 : Tendsto (fun t : ℝ => ∑' k : ℤ,
          if k = 0 then (0 : ℝ) else Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t)))
          (𝓝[>] 0) (nhds (∑' _k : ℤ, (0 : ℝ))) := by
        refine tendsto_tsum_of_dominated_convergence hdom (fun k => ?_) ?_
        · split_ifs with hk
          · exact tendsto_const_nhds
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
              have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
              have hsq : (1 : ℤ) ≤ k ^ 2 := by
                have : (1 : ℤ) ≤ |k| ^ 2 := by nlinarith
                rwa [sq_abs] at this
              exact_mod_cast hsq
            exact Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp
              (Filter.Tendsto.const_mul_atTop
                (by positivity : 0 < 6 * Real.pi ^ 2 * (k : ℝ) ^ 2)
                tendsto_inv_nhdsGT_zero)).congr fun t => by dsimp only [Function.comp_def]; ring)
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ⟨ht, ht1⟩ k
          split_ifs
          · simp only [norm_zero]; positivity
          · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            apply Real.exp_le_exp.mpr
            rw [neg_mul, neg_le_neg_iff]
            rw [le_div_iff₀ ht]
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left ht1.le (by positivity : 0 ≤ 6 * Real.pi ^ 2 * (k : ℝ) ^ 2)
      simpa using ht0
    have hsrt : Tendsto Real.sqrt (𝓝[>] 0) (nhds 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hsrt.mul hlim
  have h2d_tail := tendsto_a2Dual_tail_zero 0 0 0 {(0, 0)} 1
    (fun _ hk => a2NormSq_nonzero_ge_one hk)
    one_pos (fun _ _ => 1) 1 one_pos.le (fun _ _ => by simp)
  have h2d_zero : Tendsto (fun t : ℝ => ∑' k : ℤ × ℤ,
      if k ∈ ({(0, 0)} : Finset (ℤ × ℤ)) then (0 : ℝ) else
        Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t))
      (𝓝[>] 0) (nhds 0) := by
    have he : Tendsto (fun t : ℝ => Real.exp (-(1 / 2 * t⁻¹))) (𝓝[>] 0) (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_inv_nhdsGT_zero))
    have hm := he.mul h2d_tail
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [one_mul, zero_add, ← mul_assoc, ← Real.exp_add,
      show -(1 / 2 * t⁻¹) + 1 / (2 * t) = 0 by ring, Real.exp_zero]
  have hmain : Tendsto (fun t : ℝ =>
      (1 / 6 : ℝ) * Real.exp (t / 2) *
        (4 * Real.sqrt 3 * Real.pi * (1 + ∑' k : ℤ × ℤ,
            if k ∈ ({(0, 0)} : Finset (ℤ × ℤ)) then (0 : ℝ) else
              Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t)) -
          3 * Real.sqrt (6 * Real.pi) * (Real.sqrt t +
            Real.sqrt t * ∑' k : ℤ, if k = 0 then (0 : ℝ) else
              Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t))) +
          2 * t))
      (𝓝[>] 0) (nhds (2 * Real.sqrt 3 * Real.pi / 3)) := by
    have hc1 : Tendsto (fun t : ℝ => (1 / 6 : ℝ) * Real.exp (t / 2)) (𝓝[>] 0) (nhds (1 / 6)) := by
      have : Continuous (fun t : ℝ => (1 / 6 : ℝ) * Real.exp (t / 2)) := by fun_prop
      simpa using (this.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hst : Tendsto Real.sqrt (𝓝[>] 0) (nhds 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hid : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (nhds 0) := by
      have : Continuous (fun t : ℝ => 2 * t) := by fun_prop
      simpa using (this.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hc := hc1.mul (((((tendsto_const_nhds (x := (1 : ℝ))).add h2d_zero).const_mul
      (4 * Real.sqrt 3 * Real.pi)).sub ((hst.add h1d_tail).const_mul
        (3 * Real.sqrt (6 * Real.pi)))).add hid)
    simpa only [add_zero, sub_zero, mul_zero, mul_one,
      show (1 / 6 : ℝ) * (4 * Real.sqrt 3 * Real.pi) = 2 * Real.sqrt 3 * Real.pi / 3 by ring]
      using hc
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hpd := congrArg Complex.re (su3Torus_poisson_dual 0 ht0)
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero] at hpd
  have hs2d : Summable (fun k : ℤ × ℤ =>
      Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t)) :=
    (summable_a2Dual_poly ht0 (by norm_num : (0 : ℝ) ≤ 0) 0 0).of_nonneg_of_le
      (fun _ => (Real.exp_pos _).le) (fun k => by
        have hn := norm_a2DualTerm_le ht0 (φ₁ := 0) (φ₂ := 0) (M := 0) (by simp) (by simp) k
        unfold a2DualTerm at hn
        rw [← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re] at hn
        simpa only [neg_div, zero_add, pow_zero, one_mul, sub_zero] using hn)
  have hs1d : Summable (fun k : ℤ => Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t))) :=
    (summable_int_exp_neg_sq (by positivity : 0 < 6 * Real.pi ^ 2 / t)).congr fun k => by
      congr 1; ring
  have hsp2 : ∑' k : ℤ × ℤ, Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t) =
      1 + ∑' k : ℤ × ℤ, if k ∈ ({(0, 0)} : Finset (ℤ × ℤ)) then (0 : ℝ) else
        Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t) := by
    have h0 : Summable (fun k : ℤ × ℤ => if k = (0, 0) then
        Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t) else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by simp at hk; simp [hk]
    have ht' : Summable (fun k : ℤ × ℤ => if k ∈ ({(0, 0)} : Finset (ℤ × ℤ)) then (0 : ℝ) else
        Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t)) :=
      (hs2d.sub h0).congr fun k => by simp only [Finset.mem_singleton]; split_ifs <;> ring
    have hv : ∑' k : ℤ × ℤ, (if k = (0, 0) then
        Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t) else 0) = 1 := by
      rw [tsum_ite_eq (0, 0)]; unfold a2NormSq; simp
    rw [← hv, ← h0.tsum_add ht']
    exact tsum_congr fun k => by simp only [Finset.mem_singleton]; split_ifs <;> ring
  have hsp1 : ∑' k : ℤ, Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t)) =
      1 + ∑' k : ℤ, if k = 0 then (0 : ℝ) else
        Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t)) := by
    have h0 : Summable (fun k : ℤ => if k = 0 then
        Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t)) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk => by simp at hk; simp [hk]
    have ht' : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else
        Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t))) :=
      (hs1d.sub h0).congr fun k => by split_ifs <;> ring
    have hv : ∑' k : ℤ, (if k = 0 then Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t)) else 0) =
        1 := by rw [tsum_ite_eq 0]; simp
    rw [← hv, ← h0.tsum_add ht']
    exact tsum_congr fun k => by split_ifs <;> ring
  have h2eq : (∑' k : ℤ × ℤ, a2DualTerm t 0 0 k) =
      ((∑' k : ℤ × ℤ, Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t) : ℝ) : ℂ) :=
    by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun k => ?_
      unfold a2DualTerm; simp only [zero_add, Complex.ofReal_exp]
      push_cast; congr 1; ring
  have h1eq : (∑' k : ℤ, Complex.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t : ℝ))) =
      ((∑' k : ℤ, Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun k => ?_
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [h2eq, h1eq] at hpd
  have hre : (su3GenusZ 1 0 t).re =
      (1 / 6 : ℝ) * Real.exp (t / 2) *
        ((4 * Real.sqrt 3 * Real.pi / t) *
            ∑' k : ℤ × ℤ, Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t) -
          3 * Real.sqrt (6 * Real.pi / t) *
            ∑' k : ℤ, Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t)) + 2) := by
    rw [hpd, show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num,
      show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, hsp2, hsp1]
  have hsqrt_div : t * Real.sqrt (6 * Real.pi / t) = Real.sqrt (6 * Real.pi) * Real.sqrt t := by
    rw [Real.sqrt_div (by positivity)]
    calc t * (Real.sqrt (6 * Real.pi) / Real.sqrt t)
        = (Real.sqrt t * Real.sqrt t) * (Real.sqrt (6 * Real.pi) / Real.sqrt t) := by
          rw [Real.mul_self_sqrt ht0.le]
      _ = Real.sqrt (6 * Real.pi) * Real.sqrt t := by field_simp [(Real.sqrt_pos.mpr ht0).ne']
  set S2 := 1 + ∑' k : ℤ × ℤ, if k ∈ ({(0, 0)} : Finset (ℤ × ℤ)) then (0 : ℝ) else
    Real.exp (-a2NormSq (2 * Real.pi * k.1) (2 * Real.pi * k.2) / t)
  set S1 := 1 + ∑' k : ℤ, if k = 0 then (0 : ℝ) else
    Real.exp (-(6 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t))
  symm
  calc t * ((1 / 6 : ℝ) * Real.exp (t / 2) *
          (4 * Real.sqrt 3 * Real.pi / t * S2 - 3 * Real.sqrt (6 * Real.pi / t) * S1 + 2))
      = (1 / 6 : ℝ) * Real.exp (t / 2) *
          (4 * Real.sqrt 3 * Real.pi * S2 - 3 * (t * Real.sqrt (6 * Real.pi / t)) * S1 + 2 * t) :=
        by field_simp [ht0.ne']
    _ = (1 / 6 : ℝ) * Real.exp (t / 2) *
          (4 * Real.sqrt 3 * Real.pi * S2 - 3 * Real.sqrt (6 * Real.pi) * (Real.sqrt t * S1) +
            2 * t) := by rw [hsqrt_div]; ring
    _ = _ := by dsimp [S1, S2]; ring

end
end BotgeAnalysisLean
