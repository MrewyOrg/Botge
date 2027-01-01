/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.GardingInequality
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Complex Lax–Milgram, Coercive Elliptic Solvability, and Capstone Theorem 5.2

Completes **Theorem 5.2** (`thm:book-garding-coercivity`) of Analysis Book Three (valid for ALL
spatial regularities `r > 0`):

* `complex_lax_milgram`: complex Lax–Milgram isomorphism via `InnerProductSpace.toDual` and
  `ContractingWith.exists_fixedPoint`.
* `coercive_elliptic_solvability`: shifted isomorphism `T_A + λ I : (H^m)^N ≃L[ℂ] (H^{-m})^N`
  for `λ ≥ λ₀` plus `H^t` lifting for all `t ≥ m`.
* `thm_garding_coercivity`: capstone **Theorem 5.2**.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers


/-- **Complex Lax–Milgram theorem** via Riesz representation (`InnerProductSpace.toDual ℂ H`)
and Banach fixed point (`ContractingWith.exists_fixedPoint`). -/
theorem complex_lax_milgram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : H →ₛₗ[starRingEnd ℂ] H →ₗ[ℂ] ℂ)
    {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    (hbd : ∀ u v : H, ‖B u v‖ ≤ M * ‖u‖ * ‖v‖)
    (hco : ∀ u : H, α * ‖u‖ ^ 2 ≤ (B u u).re) :
    ∃ T : H ≃L[ℂ] H,
      (∀ u v : H, B u v = inner ℂ u (T v)) ∧
      (∀ f : H, ‖T.symm f‖ ≤ α⁻¹ * ‖f‖) := by
  let dual := InnerProductSpace.toDual ℂ H
  let A : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun v => dual.symm (LinearMap.mkContinuous
        { toFun := fun u => star (B u v)
          map_add' := fun u₁ u₂ => by simp [map_add]
          map_smul' := fun c u => by simp [map_smulₛₗ, star_mul, mul_comm] }
        (M * ‖v‖) fun u => by
          change ‖star (B u v)‖ ≤ M * ‖v‖ * ‖u‖
          rw [norm_star]; linarith [hbd u v])
      map_add' := fun v₁ v₂ => ext_inner_right ℂ fun u => by
        rw [inner_add_left,
          show inner ℂ _ u = _ from congrArg (fun L => L u) (dual.apply_symm_apply _),
          show inner ℂ _ u = _ from congrArg (fun L => L u) (dual.apply_symm_apply _),
          show inner ℂ _ u = _ from congrArg (fun L => L u) (dual.apply_symm_apply _)]
        simp [map_add]
      map_smul' := fun c v => ext_inner_right ℂ fun u => by
        rw [RingHom.id_apply, inner_smul_left,
          show inner ℂ _ u = _ from congrArg (fun L => L u) (dual.apply_symm_apply _),
          show inner ℂ _ u = _ from congrArg (fun L => L u) (dual.apply_symm_apply _)]
        simp [map_smul, star_mul, mul_comm] }
    M fun v => by
      change ‖dual.symm _‖ ≤ M * ‖v‖
      rw [dual.symm.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg v)) fun u => by
        change ‖star (B u v)‖ ≤ M * ‖v‖ * ‖u‖
        rw [norm_star]; linarith [hbd u v]
  have hA_inner : ∀ u v : H, B u v = inner ℂ u (A v) := fun u v => by
    have h := congrArg (fun L => L u) (dual.apply_symm_apply (LinearMap.mkContinuous
      { toFun := fun w => star (B w v)
        map_add' := fun u₁ u₂ => by simp [map_add]
        map_smul' := fun c u => by simp [map_smulₛₗ, star_mul, mul_comm] }
      (M * ‖v‖) fun w => by
        change ‖star (B w v)‖ ≤ M * ‖v‖ * ‖w‖
        rw [norm_star]; linarith [hbd w v]))
    have h' : inner ℂ (A v) u = star (B u v) := h
    rw [← inner_conj_symm u (A v), h']; simp
  set t : ℝ := α / (M ^ 2 + 1)
  have ht : 0 < t := div_pos hα (by positivity)
  set q2 : ℝ := max 0 (1 - 2 * t * α + t ^ 2 * M ^ 2)
  have hq2_lt1 : q2 < 1 := by
    refine max_lt zero_lt_one ?_
    have hpos : 0 < M ^ 2 + 1 := by positivity
    have hdiff : 2 * t * α - t ^ 2 * M ^ 2 = α ^ 2 * (M ^ 2 + 2) / (M ^ 2 + 1) ^ 2 := by
      dsimp only [t]; field_simp [hpos.ne']; ring
    have hd_pos : 0 < 2 * t * α - t ^ 2 * M ^ 2 := by rw [hdiff]; positivity
    linarith
  set q : ℝ≥0 := ⟨Real.sqrt q2, Real.sqrt_nonneg q2⟩
  have hq_lt1 : q < 1 := by
    change Real.sqrt q2 < 1; rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hsurj : Function.Surjective A := fun f => by
    let g : H → H := fun u => u - (t : ℂ) • (A u - f)
    have hcontr : ContractingWith q g := ⟨hq_lt1, LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm, dist_eq_norm]
      set w : H := u - v
      have hgw : g u - g v = w - (t : ℂ) • A w := by
        dsimp only [g, w]; rw [map_sub]; module
      rw [hgw]
      have hsq : ‖w - (t : ℂ) • A w‖ ^ 2 ≤ q2 * ‖w‖ ^ 2 := by
        have hnsq : ‖w - (t : ℂ) • A w‖ ^ 2 =
            ‖w‖ ^ 2 - 2 * t * (inner ℂ w (A w)).re + t ^ 2 * ‖A w‖ ^ 2 := by
          have hi : ∀ z : H, (inner ℂ z z).re = ‖z‖ ^ 2 := fun z => by
            rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
              ← Complex.ofReal_pow, Complex.ofReal_re]
          have hstep : ∀ a b : H, inner ℂ (a - b) (a - b) =
              inner ℂ a a - inner ℂ a b - inner ℂ b a + inner ℂ b b := fun a b => by
            rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
          rw [← hi (w - (t : ℂ) • A w), hstep w ((t : ℂ) • A w),
            Complex.add_re, Complex.sub_re, Complex.sub_re, hi w, hi ((t : ℂ) • A w),
            inner_smul_right, inner_smul_left, Complex.conj_ofReal,
            Complex.re_ofReal_mul, Complex.re_ofReal_mul,
            show (inner ℂ (A w) w).re = (inner ℂ w (A w)).re by
              rw [← inner_conj_symm w (A w), Complex.conj_re],
            norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_pow]
          ring
        rw [hnsq]
        have hAw : ‖A w‖ ≤ M * ‖w‖ := by
          by_cases hw : ‖A w‖ = 0
          · rw [hw]; positivity
          · have h1 := hbd (A w) w
            rw [hA_inner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
              ← Complex.ofReal_pow, Complex.norm_real,
              Real.norm_of_nonneg (sq_nonneg _)] at h1
            have h2 : ‖A w‖ ^ 2 ≤ M * ‖A w‖ * ‖w‖ := h1
            nlinarith [lt_of_le_of_ne (norm_nonneg (A w)) (Ne.symm hw)]
        have hAw2 : ‖A w‖ ^ 2 ≤ M ^ 2 * ‖w‖ ^ 2 := by
          calc ‖A w‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAw 2
            _ = M ^ 2 * ‖w‖ ^ 2 := mul_pow M ‖w‖ 2
        have hco_w : α * ‖w‖ ^ 2 ≤ (inner ℂ w (A w)).re := by rw [← hA_inner]; exact hco w
        have h1 : 1 - 2 * t * α + t ^ 2 * M ^ 2 ≤ q2 := le_max_right 0 _
        nlinarith [sq_nonneg ‖w‖, ht, hAw2]
      calc ‖w - (t : ℂ) • A w‖ = Real.sqrt (‖w - (t : ℂ) • A w‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (q2 * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (q : ℝ) * ‖w‖ := by
            rw [Real.sqrt_mul (le_max_left 0 _), Real.sqrt_sq (norm_nonneg _)]; rfl⟩
    obtain ⟨u, hfix, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨u, ?_⟩
    have h0 : (t : ℂ) • (A u - f) = 0 := sub_eq_self.mp hfix
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hne)
  have hlower : ∀ u : H, α * ‖u‖ ≤ ‖A u‖ := fun u => by
    by_cases hu : ‖u‖ = 0
    · rw [hu, mul_zero]; exact norm_nonneg _
    · have h1 : α * ‖u‖ ^ 2 ≤ ‖u‖ * ‖A u‖ :=
        (hco u).trans (by
          rw [hA_inner]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm u _))
      nlinarith [lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)]
  have hinj : Function.Injective A := fun u v h => by
    have h0 : ‖A (u - v)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
    have := hlower (u - v); rw [h0] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  let eLin : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩
  let invCLM : H →L[ℂ] H := LinearMap.mkContinuous eLin.symm.toLinearMap α⁻¹ fun f => by
    have h := hlower (eLin.symm f)
    have hEq : A (eLin.symm f) = f := eLin.apply_symm_apply f
    rw [hEq] at h
    calc ‖eLin.symm f‖ = α⁻¹ * (α * ‖eLin.symm f‖) := by field_simp [hα.ne']
      _ ≤ α⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hα.le)
  exact ⟨{ toLinearEquiv := eLin
           continuous_toFun := A.continuous
           continuous_invFun := invCLM.continuous },
    hA_inner, fun f => by
      have h := hlower (eLin.symm f)
      have hEq : A (eLin.symm f) = f := eLin.apply_symm_apply f
      rw [hEq] at h
      calc ‖eLin.symm f‖ = α⁻¹ * (α * ‖eLin.symm f‖) := by field_simp [hα.ne']
        _ ≤ α⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hα.le)⟩

/-! ### 4. Coercive elliptic solvability, `H^t` lifting, and capstone Theorem 5.2 -/

/-- **Coercive elliptic solvability and Sobolev lifting**: for `m > 0`, `r > 0`, and a coercive
Hermitian matrix symbol `A ∈ Γ^{2m}_r(𝕋ⁿ; ℂ^{N × N})`, there exists `λ₀ ≥ 0` such that for every
`λ ≥ λ₀`, `T_A + λ I : (H^m)^N ≃L[ℂ] (H^{-m})^N` is a continuous linear isomorphism, and for every
`t ≥ m`, `f ∈ (H^{t - 2m})^N` implies the unique solution lies in `(H^t)^N`. -/
theorem coercive_elliptic_solvability {n N : ℕ} {m r c R₀ : ℝ} (hm : 0 < m) (hr : 0 < r)
    {A : MatrixSymbol n N (2 * m) r} (hA : IsCoerciveHermitianSymbol hr A c R₀) :
    ∃ lam₀ : ℝ, 0 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∃ L : VecSobolevHL2 n N m ≃L[ℂ] VecSobolevHL2 n N (-m),
        (∀ u : VecSobolevHL2 n N m, ∀ i : Fin N,
          (L u i).toDist =
            matParaOp hr A (fun j => (u j).toDist) i + (lam : ℂ) • (u i).toDist) ∧
        (∀ (t : ℝ) (ht : m ≤ t), ∀ f : VecSobolevHL2 n N (t - 2 * m),
          ∀ i : Fin N,
            sobolevHNorm t
              (L.symm (vecSobolevHL2Embed (by linarith [ht] : -m ≤ t - 2 * m) f) i).toDist < ⊤) :=
  by
  have hm2 : (2 * m) / 2 = m := by ring
  obtain ⟨ε, C₀, hε, hC₀, hg⟩ :=
    paradiff_garding_pairing hr hA (t := 0) (by linarith)
  refine ⟨C₀, hC₀, fun lam hlam => ?_⟩
  have hlam0 : 0 ≤ lam := hC₀.trans hlam
  let emb0 : VecSobolevHL2 n N m →L[ℂ] VecSobolevHL2 n N 0 := vecSobolevHL2Embed hm.le
  let TA : VecSobolevHL2 n N m →L[ℂ] VecSobolevHL2 n N (-m) :=
    (vecSobolevHL2Embed (by linarith : -m ≤ m - 2 * m)).comp (matParaOpSobolevCLM hr m A)
  let B : VecSobolevHL2 n N m →ₛₗ[starRingEnd ℂ] VecSobolevHL2 n N m →ₗ[ℂ] ℂ :=
    { toFun := fun u =>
        { toFun := fun v => vecSobolevPairing m u (TA v) + (lam : ℂ) * inner ℂ (emb0 u) (emb0 v)
          map_add' := fun v₁ v₂ => by
            rw [map_add, vecSobolevPairing_add_right, map_add, inner_add_right]; ring
          map_smul' := fun c v => by
            rw [map_smul, RingHom.id_apply, map_smul, inner_smul_right]
            have hsm : vecSobolevPairing m u (c • TA v) = c * vecSobolevPairing m u (TA v) := by
              unfold vecSobolevPairing; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
              change _ * PeriodicDist.fourierCoeff n (c • (TA v i).toDist) k = _
              rw [map_smul, TempSeq.smul_apply]; ring
            rw [hsm]; ring }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          vecSobolevPairing_add_left, map_add, inner_add_left]; ring
      map_smul' := fun c u => LinearMap.ext fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          map_smul, inner_smul_left]
        have hsm : vecSobolevPairing m (c • u) (TA v) =
            star c * vecSobolevPairing m u (TA v) := by
          unfold vecSobolevPairing; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
          change star (PeriodicDist.fourierCoeff n (c • (u i).toDist) k) * _ = _
          rw [map_smul, TempSeq.smul_apply, star_mul]; ring
        rw [hsm, starRingEnd_apply]; ring }
  have hbd : ∀ u v : VecSobolevHL2 n N m, ‖B u v‖ ≤ (‖TA‖ + lam) * ‖u‖ * ‖v‖ := fun u v => by
    change ‖vecSobolevPairing m u (TA v) + (lam : ℂ) * inner ℂ (emb0 u) (emb0 v)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖vecSobolevPairing m u (TA v)‖ ≤ ‖TA‖ * ‖u‖ * ‖v‖ :=
      (vecSobolevPairing_norm_le m u (TA v)).trans (by
        have := TA.le_opNorm v; nlinarith [norm_nonneg u])
    have hemb_le : ∀ w : VecSobolevHL2 n N m, ‖emb0 w‖ ≤ ‖w‖ := fun w => by
      have hsq : ‖emb0 w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        simp only [norm_vecSobolevHL2_sq]
        refine Finset.sum_le_sum fun i _ => ?_
        have hmono : sobolevHNormSq 0 (w i).toDist ≤ sobolevHNormSq m (w i).toDist := by
          unfold sobolevHNormSq
          exact tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le
              (by have := freqNormSq_nonneg k; nlinarith [sq_nonneg (2 * Real.pi)]) hm.le)
            (sq_nonneg _))
        exact pow_le_pow_left₀ (norm_nonneg _)
          (ENNReal.toReal_mono (w i).mem.ne (ENNReal.rpow_le_rpow hmono (by norm_num))) 2
      nlinarith [norm_nonneg (emb0 w), norm_nonneg w]
    have h2 : ‖(lam : ℂ) * inner ℂ (emb0 u) (emb0 v)‖ ≤ lam * ‖u‖ * ‖v‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0]
      calc lam * ‖inner ℂ (emb0 u) (emb0 v)‖ ≤ lam * (‖emb0 u‖ * ‖emb0 v‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hlam0
        _ ≤ lam * (‖u‖ * ‖v‖) := by gcongr <;> exact hemb_le _
        _ = lam * ‖u‖ * ‖v‖ := by ring
    linarith
  have hco : ∀ u : VecSobolevHL2 n N m, ε * ‖u‖ ^ 2 ≤ (B u u).re := fun u => by
    change ε * ‖u‖ ^ 2 ≤
      (vecSobolevPairing m u (TA u) + (lam : ℂ) * inner ℂ (emb0 u) (emb0 u)).re
    rw [Complex.add_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hg_u := hg (WithLp.toLp 2 (fun i => ⟨(u i).toDist, by rw [hm2]; exact (u i).mem⟩))
    have hpair_eq : vecSobolevPairing m u (TA u) =
        vecSobolevPairing ((2 * m) / 2)
          (WithLp.toLp 2 (fun i => ⟨(u i).toDist, by rw [hm2]; exact (u i).mem⟩))
          (vecSobolevHL2Embed (by linarith : -((2 * m) / 2) ≤ (2 * m) / 2 - 2 * m)
            (matParaOpSobolevCLM hr ((2 * m) / 2) A
              (WithLp.toLp 2 (fun i => ⟨(u i).toDist, by rw [hm2]; exact (u i).mem⟩)))) := by
      unfold vecSobolevPairing
      refine Finset.sum_congr rfl fun i _ => tsum_congr fun k => ?_
      simp only [TA, ContinuousLinearMap.comp_apply, vecSobolevHL2Embed,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        sobolevHEmbed_toDist, matParaOpSobolevCLM_toDist]
    rw [hpair_eq]
    have hn1 : ‖(WithLp.toLp 2 (fun i => ⟨(u i).toDist, by rw [hm2]; exact (u i).mem⟩) :
        VecSobolevHL2 n N ((2 * m) / 2))‖ = ‖u‖ := by
      simp only [PiLp.norm_eq_of_L2]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; exact congrArg (fun x : ℝ => (sobolevHNorm x (u i).toDist).toReal) hm2
    have hn2 : ‖vecSobolevHL2Embed (by linarith : (0 : ℝ) ≤ (2 * m) / 2)
        (WithLp.toLp 2 (fun i => ⟨(u i).toDist, by rw [hm2]; exact (u i).mem⟩))‖ = ‖emb0 u‖ := by
      simp only [PiLp.norm_eq_of_L2]; congr 1
    rw [hn1, hn2] at hg_u
    nlinarith [sq_nonneg ‖emb0 u‖]
  obtain ⟨T, hT_inner, _⟩ := complex_lax_milgram B hε (by linarith [norm_nonneg TA]) hbd hco
  -- Riesz duality isomorphism `R : (H^m)^N ≃L[ℂ] (H^{-m})^N` given by `J^{2m}`.
  let R_iso : VecSobolevHL2 n N m ≃ₗᵢ[ℂ] VecSobolevHL2 n N (-m) :=
    (vecSobolevHLift n N m (2 * m)).trans
      { toFun := fun v => WithLp.toLp 2 fun i => ⟨(v i).toDist, by
          simpa [show m - 2 * m = -m by ring] using (v i).mem⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun v => WithLp.toLp 2 fun i => ⟨(v i).toDist, by
          simpa [show m - 2 * m = -m by ring] using (v i).mem⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        norm_map' := fun v => by
          simp only [PiLp.norm_eq_of_L2]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          exact congrArg (fun x : ℝ => (sobolevHNorm x (v i).toDist).toReal)
            (show m - 2 * m = -m by ring).symm }
  let L : VecSobolevHL2 n N m ≃L[ℂ] VecSobolevHL2 n N (-m) :=
    T.trans R_iso.toContinuousLinearEquiv
  have hL_eq : ∀ u : VecSobolevHL2 n N m, ∀ i : Fin N,
      (L u i).toDist =
        matParaOp hr A (fun j => (u j).toDist) i + (lam : ℂ) • (u i).toDist := fun u i => by
    have hpair_all : ∀ v : VecSobolevHL2 n N m,
        vecSobolevPairing m v (L u) = B v u := fun v => by
      rw [hT_inner v u]
      change vecSobolevPairing m v (R_iso (T u)) = inner ℂ v (T u)
      unfold vecSobolevPairing; rw [inner_vecSobolevHL2_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sobolevH_eq]; refine tsum_congr fun k => ?_
      change star (PeriodicDist.fourierCoeff n (v j).toDist k) *
          PeriodicDist.fourierCoeff n (besselPotential (2 * m) (T u j).toDist) k = _
      rw [fourierCoeff_besselPotential]
      have hw : besselWeight (2 * m) k = sobolevWeight m k := by
        unfold besselWeight sobolevWeight; rw [hm2]
      rw [hw]; ring
    apply (PeriodicDist.distFourierEquiv n).injective; ext k
    let vk : VecSobolevHL2 n N m := WithLp.toLp 2 fun j =>
      if j = i then sobolevHOfSmooth m (SmoothPeriodic.fourierChar k) else 0
    have hev_pair : ∀ f : VecSobolevHL2 n N (-m),
        vecSobolevPairing m vk f = PeriodicDist.fourierCoeff n (f i).toDist k := fun f => by
      unfold vecSobolevPairing
      refine (Finset.sum_eq_single i (fun j _ hne => ?_)
        (fun h => (h (Finset.mem_univ i)).elim)).trans ?_
      · simp [vk, hne, show (0 : SobolevH n m).toDist = 0 from rfl]
      · refine (tsum_eq_single k fun q hne => ?_).trans ?_
        · simp [vk, sobolevHOfSmooth, fourierCoeff_smoothToDist,
            SmoothPeriodic.fourierCoeff_fourierChar, hne.symm]
        · simp [vk, sobolevHOfSmooth, fourierCoeff_smoothToDist,
            SmoothPeriodic.fourierCoeff_fourierChar]
    have hL_fc := (hev_pair (L u)).symm.trans (hpair_all vk)
    have hR_fc : B vk u =
        PeriodicDist.fourierCoeff n (matParaOp hr A (fun j => (u j).toDist) i) k +
        (lam : ℂ) * PeriodicDist.fourierCoeff n (u i).toDist k := by
      change vecSobolevPairing m vk (TA u) + (lam : ℂ) * inner ℂ (emb0 vk) (emb0 u) = _
      rw [hev_pair (TA u), inner_vecSobolevHL2_eq]
      congr 1
      · simp only [TA, ContinuousLinearMap.comp_apply, vecSobolevHL2Embed,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          sobolevHEmbed_toDist, matParaOpSobolevCLM_toDist]
      · congr 1
        refine (Finset.sum_eq_single i (fun j _ hne => ?_)
          (fun h => (h (Finset.mem_univ i)).elim)).trans ?_
        · simp [emb0, vecSobolevHL2Embed, vk, hne]
        · rw [inner_sobolevH_eq]
          refine (tsum_eq_single k fun q hne => ?_).trans ?_
          · simp [emb0, vecSobolevHL2Embed, vk, sobolevHOfSmooth, fourierCoeff_smoothToDist,
              SmoothPeriodic.fourierCoeff_fourierChar, hne.symm]
          · simp [emb0, vecSobolevHL2Embed, vk, sobolevHOfSmooth, fourierCoeff_smoothToDist,
              SmoothPeriodic.fourierCoeff_fourierChar, sobolevWeight_zero]
    change PeriodicDist.fourierCoeff n (L u i).toDist k =
      PeriodicDist.fourierCoeff n
        (matParaOp hr A (fun j => (u j).toDist) i + (lam : ℂ) • (u i).toDist) k
    rw [map_add, TempSeq.add_apply, map_smul, TempSeq.smul_apply]
    exact hL_fc.trans hR_fc
  refine ⟨L, hL_eq, fun t ht f => ?_⟩
  -- Elliptic Sobolev lifting via `isEllipticMatrixSymbol_of_coercive` and parametrix estimates.
  let u : VecSobolevHL2 n N m := L.symm (vecSobolevHL2Embed (by linarith : -m ≤ t - 2 * m) f)
  let A_lam : MatrixSymbol n N (2 * m) r :=
    matSymAdd A (matSymSmul (lam : ℂ)
      (matSymWeakenOrder (by linarith : (0 : ℝ) ≤ 2 * m) (matSymOne n N r)))
  have hEll : IsEllipticMatrixSymbol hr A_lam (c ^ N) R₀ :=
    isEllipticMatrixSymbol_of_coercive hr hA.1 hA.2.1 A_lam fun ξ hξ x v => by
      have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one (hA.2.1.trans hξ)
      have hev : matEvalAt hr (matSymVal A_lam ξ) x =
          matEvalAt hr (matSymVal A ξ) x + (lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        ext i j
        simp only [matEvalAt, matSymVal, A_lam, matSymAdd, matSymSmul, matSymWeakenOrder,
          symAdd, symSmul, symWeakenOrder, matSymOne, map_add, map_smul,
          ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply]
        congr 2; split_ifs
        · exact congrArg (fun g : C(Torus n, ℂ) => g x) (metivierToContinuous_metivierOne hr)
        · simp [symZero]
      have hco_v : c * ‖ξ‖ ^ (2 * m) * ‖v‖ ^ 2 ≤
          (star (WithLp.ofLp v) ⬝ᵥ
            (matEvalAt hr (matSymVal A_lam ξ) x).mulVec (WithLp.ofLp v)).re := by
        rw [hev, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.re_ofReal_mul]
        have hv_re : (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v).re = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hre_i : (star (WithLp.ofLp v i) * WithLp.ofLp v i).re = ‖v i‖ ^ 2 := by
            have hc : star (WithLp.ofLp v i) * WithLp.ofLp v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
            rw [hc, Complex.ofReal_re]
          exact hre_i
        rw [hv_re]; nlinarith [(hA.2.2 ξ hξ x).2 v, hlam0, sq_nonneg ‖v‖]
      let w : EuclideanSpace ℂ (Fin N) :=
        WithLp.toLp 2 (Matrix.mulVec (matEvalAt hr (matSymVal A_lam ξ) x) (WithLp.ofLp v))
      have hcs : (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp w).re ≤ ‖v‖ * ‖w‖ := by
        have hi : inner ℂ v w = star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp w := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [← hi]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm v w)
      by_cases hv : ‖v‖ = 0
      · rw [hv, mul_zero]; exact norm_nonneg w
      · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
        change c * ‖ξ‖ ^ (2 * m) * ‖v‖ ≤ ‖w‖
        nlinarith [hco_v.trans hcs]
  -- `T_{A_lam} u = f + lam * (T_I u - u)`, where `T_I u - u` has compact Fourier support!
  have hTA_lam_mem : ∀ i : Fin N,
      sobolevHNorm (t - 2 * m) (matParaOp hr A_lam (fun j => (u j).toDist) i) < ⊤ := fun i => by
    have hdiff : matParaOp hr A_lam (fun j => (u j).toDist) i =
        (f i).toDist + (lam : ℂ) • (paraOp hr (symOne n r) (u i).toDist - (u i).toDist) := by
      have h1 := congrFun (matParaOp_add hr A (matSymSmul (lam : ℂ)
        (matSymWeakenOrder (by linarith : (0 : ℝ) ≤ 2 * m) (matSymOne n N r)))
        (fun j => (u j).toDist)) i
      have h2 := congrFun (matParaOp_eq_of_val_toDist_eq hr hr
        (matSymWeakenOrder (by linarith : (0 : ℝ) ≤ 2 * m) (matSymOne n N r))
        (matSymOne n N r) (fun _ _ _ => rfl) (fun j => (u j).toDist)) i
      have h3 := matParaOp_one_sub_eq hr (fun j => (u j).toDist) i
      have hLu : matParaOp hr A (fun j => (u j).toDist) i + (lam : ℂ) • (u i).toDist =
          (f i).toDist := by
        rw [← hL_eq u i]
        exact congrArg (fun x => (x i).toDist)
          (L.apply_symm_apply (vecSobolevHL2Embed (by linarith : -m ≤ t - 2 * m) f))
      change matParaOp hr A_lam _ i = _
      rw [show A_lam = _ from rfl, h1, Pi.add_apply, matParaOp_smul, Pi.smul_apply, h2,
        ← hLu, smul_sub]
      rw [show matParaOp hr (matSymOne n N r) (fun j => (u j).toDist) i =
        paraOp hr (symOne n r) (u i).toDist by
          calc _ = (paraOp hr (symOne n r) (u i).toDist - (u i).toDist) + (u i).toDist := by
                rw [← h3]; abel
            _ = _ := by abel]
      abel
    let hsm_ti : SobolevH n m →L[ℂ] SobolevH n (t - 2 * m) :=
      compactFourierSupportScalarCLM (s₁' := m) (R := 16 / 3) (s₂ := t - 2 * m)
        (paraOp hr (symOne n r) - LinearMap.id)
        (by
          obtain ⟨C1, hC10, hC1⟩ := paraOp_sobolevHNorm_le hr m (symOne n r)
          refine ⟨C1 + 1, by linarith, fun w => ?_⟩
          have hC1' : sobolevHNorm m (paraOp hr (symOne n r) w.toDist) ≤
              ENNReal.ofReal C1 * sobolevHNorm m w.toDist := by
            simpa only [sub_zero] using hC1 w
          let h1 : SobolevH n m := ⟨paraOp hr (symOne n r) w.toDist,
            hC1'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top w.mem)⟩
          have htri : sobolevHNorm m (h1 - w).toDist ≤
              sobolevHNorm m h1.toDist + sobolevHNorm m w.toDist := by
            have hle := norm_sub_le h1 w
            rw [← ENNReal.ofReal_toReal (h1 - w).mem.ne, ← ENNReal.ofReal_toReal h1.mem.ne,
              ← ENNReal.ofReal_toReal w.mem.ne,
              ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
            exact ENNReal.ofReal_le_ofReal hle
          refine htri.trans ?_
          calc sobolevHNorm m h1.toDist + sobolevHNorm m w.toDist
              ≤ ENNReal.ofReal C1 * sobolevHNorm m w.toDist +
                  1 * sobolevHNorm m w.toDist :=
                add_le_add hC1' (by rw [one_mul])
            _ = ENNReal.ofReal (C1 + 1) * sobolevHNorm m w.toDist := by
                rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hC10 zero_le_one])
        (fun w ξm hξ => by
          have heq_op : paraOp hr (symOne n r) w - w =
              paraOp hr (besselSymbol n 0 r) w - besselPotential 0 w := by
            rw [besselPotential_zero]
            congr 1
            exact paraOp_eq_of_val_toDist_eq hr hr (symOne n r) (besselSymbol n 0 r) (fun ξ => by
              rw [besselSymbol_val_toDist, Real.rpow_zero, Complex.ofReal_one, one_smul]; rfl) w
          change PeriodicDist.fourierCoeff n (paraOp hr (symOne n r) w - w) ξm = 0
          rw [heq_op]
          exact fourierCoeff_besselSymbol_sub_potential_eq_zero hr w ξm hξ)
    rw [hdiff]
    have hmem_sum := (f i + (lam : ℂ) • hsm_ti (u i)).mem
    change sobolevHNorm (t - 2 * m)
      ((f i).toDist + (lam : ℂ) • (hsm_ti (u i)).toDist) < ⊤ at hmem_sum
    rwa [compactFourierSupportScalarCLM_toDist] at hmem_sum
  -- Finite-step elliptic bootstrap with step `δ = min (2 * m) r > 0`!
  set δ : ℝ := min (2 * m) r
  have hδ : 0 < δ := lt_min (by linarith) hr
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hboot : ∀ k : ℕ, ∀ i : Fin N, sobolevHNorm (min t (m + (k : ℝ) * δ)) (u i).toDist < ⊤ :=
    fun k => by
      induction k with
      | zero =>
        intro i; simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right ht]; exact (u i).mem
      | succ k ih =>
        intro i
        set s_cur : ℝ := min t (m + (k : ℝ) * δ)
        set s_next : ℝ := min t (m + ((k + 1 : ℕ) : ℝ) * δ)
        set s_rhs : ℝ := s_next - 2 * m
        obtain ⟨Cap, hCap0, hCap⟩ :=
          matElliptic_apriori_besov_le hr hEll s_rhs (p := 2) (q := 2) (by norm_num) (by norm_num)
        have hstep_b := hCap (fun j => (u j).toDist) i
        rw [show s_rhs + 2 * m = s_next by dsimp only [s_rhs]; ring] at hstep_b
        have hrhs_le : s_rhs ≤ t - 2 * m := by
          dsimp only [s_rhs, s_next]; linarith [min_le_left t (m + ((k + 1 : ℕ) : ℝ) * δ)]
        have hprev_le : s_next - r ≤ s_cur := by
          have hd : s_next - s_cur ≤ δ := by
            dsimp only [s_next, s_cur]; push_cast
            by_cases h1 : t ≤ m + (k : ℝ) * δ
            · rw [min_eq_left h1, min_eq_left (by linarith)]; linarith
            · push Not at h1
              rw [min_eq_right h1.le]
              linarith [min_le_right t (m + ((k : ℝ) + 1) * δ)]
          linarith [min_le_right (2 * m) r]
        have hfin_f : ∀ j : Fin N,
            besovNorm s_rhs 2 2 (matParaOp hr A_lam (fun l => (u l).toDist) j) < ∞ := fun j => by
          have hmem_s : sobolevHNorm s_rhs (matParaOp hr A_lam (fun l => (u l).toDist) j) < ⊤ :=
            (sobolevHEmbed hrhs_le ⟨_, hTA_lam_mem j⟩).mem
          have hup := (besovNorm_two_two_equiv_sobolevH s_rhs
            (matParaOp hr A_lam (fun l => (u l).toDist) j)).2
          exact hup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_s)
        have hfin_u : ∀ j : Fin N, besovNorm (s_next - r) 2 2 (u j).toDist < ∞ := fun j => by
          have hmem_s : sobolevHNorm (s_next - r) (u j).toDist < ⊤ :=
            (sobolevHEmbed hprev_le ⟨(u j).toDist, ih j⟩).mem
          have hup := (besovNorm_two_two_equiv_sobolevH (s_next - r) (u j).toDist).2
          exact hup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_s)
        have hb_fin : besovNorm s_next 2 2 (u i).toDist < ∞ :=
          hstep_b.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun j _ => hfin_f j,
              ENNReal.sum_lt_top.mpr fun j _ => hfin_u j⟩))
        exact (besovTwoTwoEquivSobolevH n s_next ⟨(u i).toDist, hb_fin⟩).mem
  set K : ℕ := Nat.ceil ((t - m) / δ)
  have hK : t ≤ m + (K : ℝ) * δ := by
    have h1 := Nat.le_ceil ((t - m) / δ)
    have h2 : t - m ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    linarith
  intro i
  change sobolevHNorm t (u i).toDist < ⊤
  simpa [min_eq_left hK] using hboot K i

/-- **Capstone Theorem 5.2** (`thm:book-garding-coercivity`): sharp Gårding inequality,
zero-loss skew-Hermitian energy bound, and shifted coercive elliptic solvability with Sobolev
lifting on `𝕋ⁿ` (valid for all `r > 0`, with `r' ≥ 1` for the skew-Hermitian bound). -/
theorem thm_garding_coercivity {n N : ℕ} {m r c R₀ : ℝ} (hm : 0 < m) (hr : 0 < r)
    {A : MatrixSymbol n N (2 * m) r} (hA : IsCoerciveHermitianSymbol hr A c R₀) :
    (∀ (s t : ℝ),
      let σ₀ : ℝ := max (max s (s + 2 * m)) (max (s + m) t)
      ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ u : VecSobolevHL2 n N σ₀,
        ε * ‖vecSobolevHL2Embed
            (le_trans (le_max_left _ _) (le_max_right _ _) : s + m ≤ σ₀) u‖ ^ 2 -
          C * ‖vecSobolevHL2Embed
            (le_trans (le_max_right _ _) (le_max_right _ _) : t ≤ σ₀) u‖ ^ 2 ≤
        (inner ℂ
          (vecSobolevHL2Embed (le_trans (le_max_left _ _) (le_max_left _ _) : s ≤ σ₀) u)
          (vecSobolevHL2Embed
            (by
              have hle : s + 2 * m ≤ σ₀ :=
                le_trans (le_max_right s (s + 2 * m))
                  (le_max_left (max s (s + 2 * m)) (max (s + m) t))
              linarith : s ≤ σ₀ - 2 * m)
            (matParaOpSobolevCLM hr σ₀ A u))).re) ∧
    (∀ {r' R₁ : ℝ} (hr' : 1 ≤ r') (B : MatrixSymbol n N 1 r'),
      (∀ ξ : EuclideanSpace ℝ (Fin n), R₁ ≤ ‖ξ‖ → ∀ x : Torus n,
        (matEvalAt (by linarith : 0 < r') (matSymVal B ξ) x).conjTranspose =
          -matEvalAt (by linarith : 0 < r') (matSymVal B ξ) x) →
      ∀ s : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecSobolevHL2 n N (max s (s + 1)),
        |(inner ℂ (vecSobolevHL2Embed (le_max_left s (s + 1)) u)
          (vecSobolevHL2Embed (by linarith [le_max_right s (s + 1)] :
              s ≤ max s (s + 1) - 1)
            (matParaOpSobolevCLM (by linarith : 0 < r') (max s (s + 1)) B u))).re| ≤
          C * ‖vecSobolevHL2Embed (le_max_left s (s + 1)) u‖ ^ 2) ∧
    (∃ lam₀ : ℝ, 0 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∃ L : VecSobolevHL2 n N m ≃L[ℂ] VecSobolevHL2 n N (-m),
        (∀ u : VecSobolevHL2 n N m, ∀ i : Fin N,
          (L u i).toDist =
            matParaOp hr A (fun j => (u j).toDist) i + (lam : ℂ) • (u i).toDist) ∧
        (∀ t : ℝ, ∀ ht : m ≤ t, ∀ f : VecSobolevHL2 n N (t - 2 * m), ∀ i : Fin N,
          sobolevHNorm t
            (L.symm (vecSobolevHL2Embed (by linarith [ht] : -m ≤ t - 2 * m) f) i).toDist < ⊤)) :=
  ⟨fun s t => by
    obtain ⟨ε, C, hε, hC, hg⟩ := paradiff_garding_ineq hr hA s t
    have hm2 : (2 * m) / 2 = m := by ring
    refine ⟨ε, C, hε, hC, fun u => ?_⟩
    let σ₀ : ℝ := max (max s (s + 2 * m)) (max (s + m) t)
    let σ₁ : ℝ := max (max s (s + 2 * m)) (max (s + (2 * m) / 2) t)
    have hσ : σ₁ = σ₀ := by dsimp only [σ₀, σ₁]; rw [hm2]
    let u' : VecSobolevHL2 n N σ₁ :=
      WithLp.toLp 2 fun i => ⟨(u i).toDist, by rw [hσ]; exact (u i).mem⟩
    have hgu := hg u'
    have hnorm1 : ‖vecSobolevHL2Embed
        (le_trans (le_max_left _ _) (le_max_right _ _) : s + (2 * m) / 2 ≤ σ₁) u'‖ =
        ‖vecSobolevHL2Embed
          (le_trans (le_max_left _ _) (le_max_right _ _) : s + m ≤ σ₀) u‖ := by
      simp only [PiLp.norm_eq_of_L2]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; exact congrArg (fun x : ℝ => (sobolevHNorm x (u i).toDist).toReal)
        (by linarith : s + (2 * m) / 2 = s + m)
    have h2 : vecSobolevHL2Embed
        (le_trans (le_max_right _ _) (le_max_right _ _) : t ≤ σ₁) u' =
        vecSobolevHL2Embed
          (le_trans (le_max_right _ _) (le_max_right _ _) : t ≤ σ₀) u :=
      PiLp.ext fun i => SobolevH.ext rfl
    have h3 : vecSobolevHL2Embed
        (le_trans (le_max_left _ _) (le_max_left _ _) : s ≤ σ₁) u' =
        vecSobolevHL2Embed
          (le_trans (le_max_left _ _) (le_max_left _ _) : s ≤ σ₀) u :=
      PiLp.ext fun i => SobolevH.ext rfl
    have h4 : vecSobolevHL2Embed
        (by
          have hle : s + 2 * m ≤ max (max s (s + 2 * m)) (max (s + (2 * m) / 2) t) :=
            le_trans (le_max_right s (s + 2 * m)) (le_max_left _ _)
          linarith : s ≤ σ₁ - 2 * m)
        (matParaOpSobolevCLM hr σ₁ A u') =
        vecSobolevHL2Embed
          (by
            have hle : s + 2 * m ≤ max (max s (s + 2 * m)) (max (s + m) t) :=
              le_trans (le_max_right s (s + 2 * m))
                (le_max_left (max s (s + 2 * m)) (max (s + m) t))
            linarith : s ≤ σ₀ - 2 * m)
          (matParaOpSobolevCLM hr σ₀ A u) :=
      PiLp.ext fun i => SobolevH.ext (by
        simp only [vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, sobolevHEmbed_toDist, matParaOpSobolevCLM_toDist]; rfl)
    rw [hnorm1, h2, h3, h4] at hgu
    exact hgu,
   fun hr' _ hskew s => paradiff_skew_adjoint_energy_le hr' hskew s,
   coercive_elliptic_solvability hm hr hA⟩

end BotgeAnalysis3Lean.Frontiers

