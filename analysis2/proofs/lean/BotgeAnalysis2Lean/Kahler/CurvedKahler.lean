/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.CurvedDolbeaultHodge

/-!
# Curved Kähler Hodge theory: Serre duality, Hard Lefschetz, `∂∂̄`-lemma (Theorem 4.4)

Completes Part IV (Option B) on `(𝕋^{2m}, J₀, g)` for any uniformly elliptic `ℤ^{2m}`-periodic
smooth Hermitian Kähler metric `g`:

* `cSmoothBarStarFlat`, conjugate-linear curved Serre duality `curvedSerreAntiEquiv`,
  metric-independent wedge-and-integrate pairing `curvedSerrePairing`
  (`curvedSerrePairing_eq_tsum`), and canonical `ℂ`-linear Serre duality `curvedSerreDualityEquiv`.
* `curvedHarmonicSL2Rep`, curved Hard Lefschetz `curvedHardLefschetzEquiv`, and Lefschetz
  primitive decomposition `curvedPrimitiveDecompEquiv`.
* Explicit curved `∂∂̄`-lemma (`curved_ddbar_lemma`) and pure `(p, q)` corollary
  (`curved_ddbar_lemma_of_formPQ`).
* **Theorem 4.4 (`thm_curved_kahler_hodge`)**: capstone bundle.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part 1: Flat conjugate-linear Hodge star and curved Serre duality -/

/-- Real smooth Hodge star lifted to `AllSobolevForm` along `k + k' = 2 * m`. -/
def smoothHodgeStarPair {m k k' : ℕ} (h : k + k' = 2 * m) :
    AllSobolevForm (2 * m) k →ₗ[ℝ] AllSobolevForm (2 * m) k' where
  toFun ω I :=
    { atLevel := fun s => hodgeSign I.valᶜ • (ω ((complIdx h).symm I)).atLevel s
      compat := fun {s t} hst => by
        rw [map_smul, (ω ((complIdx h).symm I)).compat hst] }
  map_add' ω η := by
    funext I; ext s ξ
    change (hodgeSign I.valᶜ : ℂ) * (((ω _).atLevel s).coeff ξ + ((η _).atLevel s).coeff ξ) =
      (hodgeSign I.valᶜ : ℂ) * ((ω _).atLevel s).coeff ξ +
        (hodgeSign I.valᶜ : ℂ) * ((η _).atLevel s).coeff ξ
    ring
  map_smul' r ω := by
    funext I; ext s ξ
    change (hodgeSign I.valᶜ : ℂ) * ((r : ℂ) * ((ω _).atLevel s).coeff ξ) =
      (r : ℂ) * ((hodgeSign I.valᶜ : ℂ) * ((ω _).atLevel s).coeff ξ)
    ring

theorem allSobolevFormToL2_smoothHodgeStarPair {m k k' : ℕ} (h : k + k' = 2 * m)
    (ω : AllSobolevForm (2 * m) k) :
    allSobolevFormToL2 (smoothHodgeStarPair h ω) =
      flatHodgeStarPair h 0 (allSobolevFormToL2 ω) := by
  apply WithLp.ofLp_injective 2; funext I; ext ξ
  simp [allSobolevFormToL2_coeff, smoothHodgeStarPair, flatHodgeStarPair]

/-- Smooth conjugate-linear flat Hodge star `⋆̄₀ : ComplexSmoothForm m k →ₗ⋆[ℂ] ...`. -/
def cSmoothBarStarFlat {m k : ℕ} (hk : k ≤ 2 * m) :
    ComplexSmoothForm m k →ₗ⋆[ℂ] ComplexSmoothForm m (2 * m - k) where
  toFun ω := Complexify.cconj
    (Complexify.mapLM (smoothHodgeStarPair (Nat.add_sub_of_le hk)) ω)
  map_add' ω η := by
    change Complexify.cconj (Complexify.mapLM _ (ω + η)) =
      Complexify.cconj (Complexify.mapLM _ ω) + Complexify.cconj (Complexify.mapLM _ η)
    rw [map_add, map_add]
  map_smul' z ω := by
    change Complexify.cconj (Complexify.mapLM _ (z • ω)) =
      conj z • Complexify.cconj (Complexify.mapLM _ ω)
    rw [map_smul, Complexify.cconj_smul_complex]

theorem cSmoothBarStarFlat_apply {m k : ℕ} (hk : k ≤ 2 * m) (ω : ComplexSmoothForm m k) :
    cSmoothBarStarFlat hk ω =
      Complexify.cconj (Complexify.mapLM (smoothHodgeStarPair (Nat.add_sub_of_le hk)) ω) :=
  rfl

private theorem hodgeStarPair_repr {n k k' : ℕ} (h : k + k' = n) (α : ExtForm n k)
    (I : FormIdx n k') :
    (extBasis n k').repr (hodgeStarPair h α) I =
      hodgeSign I.valᶜ * (extBasis n k).repr α ((complIdx h).symm I) := by
  have hsum : hodgeStarPair h α =
      ∑ J : FormIdx n k, (extBasis n k).repr α J •
        (hodgeSign J.val • extBasis n k' (complIdx h J)) := by
    conv_lhs => rw [← (extBasis n k).sum_repr α]
    change hodgeStarLM h (∑ J, (extBasis n k).repr α J • extBasis n k J) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun J _ => by rw [map_smul, hodgeStarLM_basis]
  rw [hsum, map_sum, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single ((complIdx h).symm I)]
  · rw [map_smul, map_smul, Equiv.apply_symm_apply, OrthonormalBasis.repr_self]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one]
    have hv : ((complIdx h).symm I).val = I.valᶜ := by
      have := congrArg (fun x : FormIdx n k' => x.val) ((complIdx h).apply_symm_apply I)
      exact (compl_eq_comm.mp (by rw [← this]; rfl)).symm
    rw [hv, mul_comm]
  · intro J _ hJ
    rw [map_smul, map_smul, OrthonormalBasis.repr_self]
    have hne : I ≠ complIdx h J := fun he => hJ ((complIdx h).symm_apply_eq.mpr he).symm
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem cSmoothBarStarFlat_coeff {m k : ℕ} (hk : k ≤ 2 * m) (ω : ComplexSmoothForm m k)
    (ν : Freq (2 * m)) :
    complexSmoothCoeff (cSmoothBarStarFlat hk ω) ν =
      barHodgeStar hk (complexSmoothCoeff ω (-ν)) := by
  rw [cSmoothBarStarFlat_apply, complexSmoothCoeff_cconj, barHodgeStar_apply]
  congr 1
  apply (cExtBasis m (2 * m - k)).repr.injective; ext I
  rw [complexSmoothCoeff, complexSobolevCoeff_repr, complexSmoothCoeff,
    cExtBasis_repr_eq]
  change (hodgeSign I.valᶜ : ℂ) * ((ω.re ((complIdx _).symm I)).atLevel 0).coeff (-ν) +
      Complex.I * ((hodgeSign I.valᶜ : ℂ) * ((ω.im ((complIdx _).symm I)).atLevel 0).coeff (-ν)) =
    ⟨(extBasis (2 * m) (2 * m - k)).repr
        (hodgeStarPair (Nat.add_sub_of_le hk)
          (complexSobolevCoeff (complexSmoothAtLevel 0 ω) (-ν)).re) I,
      (extBasis (2 * m) (2 * m - k)).repr
        (hodgeStarPair (Nat.add_sub_of_le hk)
          (complexSobolevCoeff (complexSmoothAtLevel 0 ω) (-ν)).im) I⟩
  rw [hodgeStarPair_repr, hodgeStarPair_repr]
  have hre_c := congrArg Complex.re (complexSobolevCoeff_repr (complexSmoothAtLevel 0 ω) (-ν)
    ((complIdx (Nat.add_sub_of_le hk)).symm I))
  have him_c := congrArg Complex.im (complexSobolevCoeff_repr (complexSmoothAtLevel 0 ω) (-ν)
    ((complIdx (Nat.add_sub_of_le hk)).symm I))
  rw [cExtBasis_repr_eq] at hre_c him_c
  dsimp only at hre_c him_c
  apply Complex.ext
  · rw [hre_c]; simp [complexSmoothAtLevel]; ring
  · rw [him_c]; simp [complexSmoothAtLevel]; ring

theorem cSmoothBarStarFlat_cSmoothBarStarFlat {m k : ℕ} (hk : k ≤ 2 * m)
    (ω : ComplexSmoothForm m k) :
    liftCExtSmooth (cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
      ).toLinearIsometry.toContinuousLinearMap
      (cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega) (cSmoothBarStarFlat hk ω)) =
    ((-1 : ℂ) ^ (k * (2 * m - k))) • ω := by
  refine complexSmoothCoeff_ext fun ν => ?_
  rw [liftCExtSmooth_coeff, cSmoothBarStarFlat_coeff, cSmoothBarStarFlat_coeff, neg_neg,
    complexSmoothCoeff_smul]
  exact barHodgeStar_barHodgeStar hk (complexSmoothCoeff ω ν)

theorem cSmoothBarStarFlat_metricWeight_mem_harmonic {m k : ℕ} (g : SmoothKahlerMetric m)
    (hk : k ≤ 2 * m) {ω : ComplexSmoothForm m k} (hω : ω ∈ curvedComplexHarmonic g k) :
    cSmoothBarStarFlat hk (cSmoothMetricWeight g k ω) ∈ curvedComplexHarmonic g (2 * m - k) := by
  have ⟨hr, hi⟩ := (mem_curvedComplexHarmonic_iff_re_im g ⟨k, by omega⟩ ω).mp hω
  have hreal : ∀ u : AllSobolevForm (2 * m) k,
      u ∈ curvedSmoothHarmonic g.toSmoothMetric ⟨k, by omega⟩ →
      smoothHodgeStarPair (Nat.add_sub_of_le hk)
        (smoothMatOp (g.metricWeightSmooth k) u) ∈
      curvedSmoothHarmonic g.toSmoothMetric ⟨2 * m - k, by omega⟩ := fun u hu => by
    have hL2 : (⟨allSobolevFormToL2 (smoothHodgeStarPair (Nat.add_sub_of_le hk)
          (smoothMatOp (g.metricWeightSmooth k) u))⟩ :
        CurvedL2Form g.toSmoothMetric.toRoughMetric (2 * m - k)) =
        (curvedHarmonicStar g.toSmoothMetric.toRoughMetric ⟨k, by omega⟩
          (curvedSmoothHarmonicEquivL2 g.toSmoothMetric ⟨k, by omega⟩ ⟨u, hu⟩)).1 := by
      apply CurvedL2Form.ext
      rw [allSobolevFormToL2_smoothHodgeStarPair, allSobolevFormToL2_metricWeight]
      rfl
    have hmem := (curvedHarmonicStar g.toSmoothMetric.toRoughMetric ⟨k, by omega⟩
      (curvedSmoothHarmonicEquivL2 g.toSmoothMetric ⟨k, by omega⟩ ⟨u, hu⟩)).2
    have hsub : (⟨allSobolevFormToL2 (smoothHodgeStarPair (Nat.add_sub_of_le hk)
        (smoothMatOp (g.metricWeightSmooth k) u))⟩ :
        CurvedL2Form g.toSmoothMetric.toRoughMetric (2 * m - k)) ∈
      (curvedSegment g.toSmoothMetric.toRoughMetric ⟨2 * m - k, by omega⟩).harmonic :=
      hL2 ▸ hmem
    obtain ⟨w, hw⟩ := curvedWeakHarmonic_lift g.toSmoothMetric ⟨2 * m - k, by omega⟩ ⟨_, hsub⟩
    have heq : smoothHodgeStarPair (Nat.add_sub_of_le hk)
        (smoothMatOp (g.metricWeightSmooth k) u) = w.1 :=
      allSobolevFormToL2_injective hw.symm
    exact heq ▸ w.2
  have h1 : Complexify.mapLM (smoothHodgeStarPair (Nat.add_sub_of_le hk))
      (cSmoothMetricWeight g k ω) ∈ curvedComplexHarmonic g (2 * m - k) :=
    (mem_curvedComplexHarmonic_iff_re_im g ⟨2 * m - k, by omega⟩ _).mpr
      ⟨hreal ω.re hr, hreal ω.im hi⟩
  change curvedSmoothLaplacian g (2 * m - k) (Complexify.cconj _) = 0
  rw [curvedSmoothLaplacian_cconj, h1, map_zero]

private theorem cSmoothBarStarFlat_metricWeight_invol {m k : ℕ} (g : SmoothKahlerMetric m)
    (hk : k ≤ 2 * m) (ω : ComplexSmoothForm m k) :
    liftCExtSmooth (cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
      ).toLinearIsometry.toContinuousLinearMap
      (cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega)
        (cSmoothMetricWeight g (2 * m - k)
          (cSmoothBarStarFlat hk (cSmoothMetricWeight g k ω)))) =
    ((-1 : ℂ) ^ (k * (2 * m - k))) • ω := by
  have hreal : ∀ u : AllSobolevForm (2 * m) k,
      smoothMatOp (g.metricWeightSmooth (2 * m - k))
        (smoothHodgeStarPair (Nat.add_sub_of_le hk) (smoothMatOp (g.metricWeightSmooth k) u)) =
      smoothHodgeStarPair (Nat.add_sub_of_le hk) u := fun u =>
    allSobolevFormToL2_injective (by
      rw [allSobolevFormToL2_metricWeight, allSobolevFormToL2_smoothHodgeStarPair,
        allSobolevFormToL2_smoothHodgeStarPair, allSobolevFormToL2_metricWeight]
      exact metricOp_hodgeStar_duality g.toSmoothMetric.toRoughMetric hk (allSobolevFormToL2 u))
  have hM : cSmoothMetricWeight g (2 * m - k) (cSmoothBarStarFlat hk (cSmoothMetricWeight g k ω)) =
      cSmoothBarStarFlat hk ω := by
    rw [cSmoothBarStarFlat_apply, cSmoothBarStarFlat_apply]
    apply Complexify.ext
    · exact hreal ω.re
    · change smoothMatOp (g.metricWeightSmooth (2 * m - k))
          (-smoothHodgeStarPair (Nat.add_sub_of_le hk)
            (smoothMatOp (g.metricWeightSmooth k) ω.im)) =
        -smoothHodgeStarPair (Nat.add_sub_of_le hk) ω.im
      rw [map_neg]; exact congrArg (-·) (hreal ω.im)
  rw [hM, cSmoothBarStarFlat_cSmoothBarStarFlat]

private theorem curvedSerre_cast_refl {m a : ℕ} (x : ComplexSmoothForm m a) :
    liftCExtSmooth (cExtFormCast (rfl : a = a)).toLinearIsometry.toContinuousLinearMap x = x :=
  complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]

private theorem curvedSerre_cast_comm {m a b : ℕ} (g : SmoothKahlerMetric m) (he : a = b)
    (hb : b ≤ 2 * m) (ha : a ≤ 2 * m) (x : ComplexSmoothForm m a) :
    cSmoothBarStarFlat hb (cSmoothMetricWeight g b
      (liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap x)) =
    liftCExtSmooth (cExtFormCast (show 2 * m - a = 2 * m - b by omega)
      ).toLinearIsometry.toContinuousLinearMap
      (cSmoothBarStarFlat ha (cSmoothMetricWeight g a x)) := by
  subst he; rw [curvedSerre_cast_refl, curvedSerre_cast_refl]

private theorem curvedSerre_cast_cast {m a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (x : ComplexSmoothForm m a) :
    liftCExtSmooth (cExtFormCast h2).toLinearIsometry.toContinuousLinearMap
      (liftCExtSmooth (cExtFormCast h1).toLinearIsometry.toContinuousLinearMap x) =
    liftCExtSmooth (cExtFormCast (h1.trans h2)).toLinearIsometry.toContinuousLinearMap x := by
  subst h1; subst h2; rw [curvedSerre_cast_refl, curvedSerre_cast_refl]

theorem curvedSerre_left_inv_aux {m p q : ℕ} (g : SmoothKahlerMetric m)
    (hp : p ≤ m) (hq : q ≤ m) (x : ComplexSmoothForm m (p + q)) :
    let hdeg : 2 * m - (p + q) = (m - p) + (m - q) := by omega
    let hdeg' : 2 * m - ((m - p) + (m - q)) = p + q := by omega
    ((-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))) •
      liftCExtSmooth (cExtFormCast hdeg').toLinearIsometry.toContinuousLinearMap
        (cSmoothBarStarFlat (by omega) (cSmoothMetricWeight g ((m - p) + (m - q))
          (liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap
            (cSmoothBarStarFlat (by omega) (cSmoothMetricWeight g (p + q) x))))) = x := by
  intro hdeg hdeg'
  rw [curvedSerre_cast_comm g hdeg (by omega) (by omega), curvedSerre_cast_cast,
    cSmoothBarStarFlat_metricWeight_invol g (by omega) x, smul_smul, ← mul_pow,
    show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul]

theorem curvedSerre_right_inv_aux {m p q : ℕ} (g : SmoothKahlerMetric m)
    (hp : p ≤ m) (hq : q ≤ m) (x : ComplexSmoothForm m ((m - p) + (m - q))) :
    let hdeg : 2 * m - (p + q) = (m - p) + (m - q) := by omega
    let hdeg' : 2 * m - ((m - p) + (m - q)) = p + q := by omega
    liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap
      (cSmoothBarStarFlat (by omega) (cSmoothMetricWeight g (p + q)
        (((-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))) •
          liftCExtSmooth (cExtFormCast hdeg').toLinearIsometry.toContinuousLinearMap
            (cSmoothBarStarFlat (by omega)
              (cSmoothMetricWeight g ((m - p) + (m - q)) x))))) = x := by
  intro hdeg hdeg'
  have hsign : conj ((-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))) =
      (-1 : ℂ) ^ (((m - p) + (m - q)) * (2 * m - ((m - p) + (m - q)))) := by
    rw [map_pow, map_neg, map_one, hdeg, hdeg', mul_comm]
  rw [map_smul, map_smulₛₗ, map_smul, hsign,
    curvedSerre_cast_comm g hdeg' (by omega) (by omega), curvedSerre_cast_cast,
    cSmoothBarStarFlat_metricWeight_invol g (by omega) x, smul_smul, ← mul_pow,
    show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul]

/-- Conjugate-linear curved Serre duality equivalence:
`curvedHarmonicPQ g p q ≃ₗ⋆[ℂ] curvedHarmonicPQ g (m - p) (m - q)`. -/
def curvedSerreAntiEquiv {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    curvedHarmonicPQ g p q ≃ₗ⋆[ℂ] curvedHarmonicPQ g (m - p) (m - q) :=
  have hdeg : 2 * m - (p + q) = (m - p) + (m - q) := by omega
  have hdeg' : 2 * m - ((m - p) + (m - q)) = p + q := by omega
  have hcastH : ∀ {a b : ℕ} (he : a = b) (x : ComplexSmoothForm m a),
      curvedSmoothLaplacian g a x = 0 →
      curvedSmoothLaplacian g b
        (liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap x) = 0 := by
    intro a b he x hx; subst he
    have hs : liftCExtSmooth (cExtFormCast (rfl : a = a)).toLinearIsometry.toContinuousLinearMap x =
        x := complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
    rwa [hs]
  have hmap_pq : ∀ {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) (x : SmoothFormPQ m a b),
      liftCExtSmooth (cExtFormCast (show 2 * m - (a + b) = (m - a) + (m - b) by omega)
        ).toLinearIsometry.toContinuousLinearMap
        (cSmoothBarStarFlat (by omega) (cSmoothMetricWeight g (a + b) x.1)) ∈
      SmoothFormPQ m (m - a) (m - b) := fun ha hb x ν => by
    rw [liftCExtSmooth_coeff, cSmoothBarStarFlat_coeff]
    exact barHodgeStar_mem_formPQ ha hb (cSmoothMetricWeight_mem_formPQ g x.2 (-ν))
  { toFun := fun h =>
      ⟨⟨_, hmap_pq hp hq h.1⟩,
        hcastH hdeg _ (cSmoothBarStarFlat_metricWeight_mem_harmonic g (by omega) h.2)⟩
    invFun := fun h =>
      let sgn : ℂ := (-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))
      let raw := liftCExtSmooth (cExtFormCast hdeg').toLinearIsometry.toContinuousLinearMap
        (cSmoothBarStarFlat (by omega) (cSmoothMetricWeight g ((m - p) + (m - q)) h.1.1))
      ⟨⟨sgn • raw, fun ν => by
          rw [complexSmoothCoeff_smul]
          let z := complexSmoothCoeff
            (cSmoothBarStarFlat (by omega) (cSmoothMetricWeight g ((m - p) + (m - q)) h.1.1)) ν
          have hm : cExtFormCast (show 2 * m - ((m - p) + (m - q)) =
              (m - (m - p)) + (m - (m - q)) by omega) z ∈ FormPQ m (m - (m - p)) (m - (m - q)) := by
            have h0 := hmap_pq (show m - p ≤ m by omega) (show m - q ≤ m by omega) h.1 ν
            rwa [liftCExtSmooth_coeff] at h0
          have hc : cExtFormCast (show (m - (m - p)) + (m - (m - q)) = p + q by omega)
              (cExtFormCast (show 2 * m - ((m - p) + (m - q)) =
                (m - (m - p)) + (m - (m - q)) by omega) z) =
              cExtFormCast hdeg' z := by rw [cExtFormCast_cExtFormCast]
          have hpq_c : ∀ {p₁ p₂ q₁ q₂ : ℕ} (hp' : p₁ = p₂) (hq' : q₁ = q₂)
              {α : CExtForm m (p₁ + q₁)}, α ∈ FormPQ m p₁ q₁ →
              cExtFormCast (by rw [hp', hq']) α ∈ FormPQ m p₂ q₂ := by
            intro _ _ _ _ hp' hq' _ hα; subst hp'; subst hq'; rwa [cExtFormCast_refl]
          refine Submodule.smul_mem _ _ ?_
          have hraw : complexSmoothCoeff raw ν = cExtFormCast hdeg' z := by
            dsimp only [raw]; rw [liftCExtSmooth_coeff]; rfl
          rw [hraw, ← hc]
          exact hpq_c (by omega) (by omega) hm⟩,
        by
          change curvedSmoothLaplacian g (p + q) (sgn • raw) = 0
          rw [map_smul]
          have hr : curvedSmoothLaplacian g (p + q) raw = 0 :=
            hcastH hdeg' _ (cSmoothBarStarFlat_metricWeight_mem_harmonic g (by omega) h.2)
          rw [hr, smul_zero]⟩
    left_inv := fun h => Subtype.ext (Subtype.ext (curvedSerre_left_inv_aux g hp hq h.1.1))
    right_inv := fun h => Subtype.ext (Subtype.ext (curvedSerre_right_inv_aux g hp hq h.1.1))
    map_add' := fun x y => Subtype.ext (Subtype.ext (by
      change liftCExtSmooth _ (cSmoothBarStarFlat _ (cSmoothMetricWeight g _ (x.1.1 + y.1.1))) =
        liftCExtSmooth _ (cSmoothBarStarFlat _ (cSmoothMetricWeight g _ x.1.1)) +
        liftCExtSmooth _ (cSmoothBarStarFlat _ (cSmoothMetricWeight g _ y.1.1))
      rw [map_add, map_add, map_add]))
    map_smul' := fun z h => Subtype.ext (Subtype.ext (by
      change liftCExtSmooth _ (cSmoothBarStarFlat _ (cSmoothMetricWeight g _ (z • h.1.1))) =
        conj z • liftCExtSmooth _ (cSmoothBarStarFlat _ (cSmoothMetricWeight g _ h.1.1))
      rw [map_smul, map_smulₛₗ, map_smul])) }

theorem curvedSerreAntiEquiv_val {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ)
    (hp : p ≤ m) (hq : q ≤ m) (h : curvedHarmonicPQ g p q) :
    (curvedSerreAntiEquiv g p q hp hq h).1.1 =
      liftCExtSmooth
        (cExtFormCast (show 2 * m - (p + q) = (m - p) + (m - q) by omega)
          ).toLinearIsometry.toContinuousLinearMap
        (cSmoothBarStarFlat (show p + q ≤ 2 * m by omega)
          (cSmoothMetricWeight g (p + q) h.1.1)) := rfl

/-- Flat conjugate-linear Hodge-star cast mapping `(m-p, m-q)`-forms to `(p+q)`-forms with the
Serre pairing sign `(-1)^{(p+q)(2m-(p+q))}`. -/
def curvedSerreStar {m : ℕ} (p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    ComplexSmoothForm m ((m - p) + (m - q)) →ₗ⋆[ℂ] ComplexSmoothForm m (p + q) where
  toFun x :=
    ((-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))) •
      liftCExtSmooth
        (cExtFormCast (show 2 * m - ((m - p) + (m - q)) = p + q by omega)
          ).toLinearIsometry.toContinuousLinearMap
        (cSmoothBarStarFlat (show (m - p) + (m - q) ≤ 2 * m by omega) x)
  map_add' x y := by
    rw [map_add, map_add, smul_add]
  map_smul' z x := by
    have hsm : cSmoothBarStarFlat (show (m - p) + (m - q) ≤ 2 * m by omega) (z • x) =
        conj z • cSmoothBarStarFlat (show (m - p) + (m - q) ≤ 2 * m by omega) x :=
      map_smulₛₗ _ z x
    rw [hsm, map_smul, smul_comm]

theorem curvedSerreStar_apply {m : ℕ} (p q : ℕ) (hp : p ≤ m) (hq : q ≤ m)
    (x : ComplexSmoothForm m ((m - p) + (m - q))) :
    curvedSerreStar p q hp hq x =
      ((-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))) •
        liftCExtSmooth
          (cExtFormCast (show 2 * m - ((m - p) + (m - q)) = p + q by omega)
            ).toLinearIsometry.toContinuousLinearMap
          (cSmoothBarStarFlat (show (m - p) + (m - q) ≤ 2 * m by omega) x) := rfl

/-- Metric-independent curved Serre wedge-and-integrate pairing
`ℌ^{p,q}_g × ℌ^{m-p,m-q}_g → ℂ` given by `∫_{𝕋^{2m}} α ∧ β`. -/
def curvedSerrePairing {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    curvedHarmonicPQ g p q →ₗ[ℂ] curvedHarmonicPQ g (m - p) (m - q) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun h₁ h₂ =>
      ⟪complexSmoothToL2 m (p + q) (curvedSerreStar p q hp hq h₂.1.1),
        complexSmoothToL2 m (p + q) h₁.1.1⟫_ℂ)
    (fun h₁ h₁' h₂ => by
      change ⟪complexSmoothToL2 m (p + q) (curvedSerreStar p q hp hq h₂.1.1),
        complexSmoothToL2 m (p + q) (h₁.1.1 + h₁'.1.1)⟫_ℂ = _
      rw [map_add, inner_add_right])
    (fun z h₁ h₂ => by
      change ⟪complexSmoothToL2 m (p + q) (curvedSerreStar p q hp hq h₂.1.1),
        complexSmoothToL2 m (p + q) (z • h₁.1.1)⟫_ℂ = _
      rw [map_smul (complexSmoothToL2 m (p + q)) z h₁.1.1, inner_smul_right]; rfl)
    (fun h₁ h₂ h₂' => by
      change ⟪complexSmoothToL2 m (p + q) (curvedSerreStar p q hp hq (h₂.1.1 + h₂'.1.1)),
        complexSmoothToL2 m (p + q) h₁.1.1⟫_ℂ = _
      rw [map_add, map_add, inner_add_left])
    (fun z h₁ h₂ => by
      change ⟪complexSmoothToL2 m (p + q) (curvedSerreStar p q hp hq (z • h₂.1.1)),
        complexSmoothToL2 m (p + q) h₁.1.1⟫_ℂ = _
      rw [map_smulₛₗ (curvedSerreStar p q hp hq) z h₂.1.1,
        map_smul (complexSmoothToL2 m (p + q)) (conj z) (curvedSerreStar p q hp hq h₂.1.1),
        inner_smul_left, Complex.conj_conj]; rfl)

theorem curvedSerrePairing_apply {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ)
    (hp : p ≤ m) (hq : q ≤ m)
    (h₁ : curvedHarmonicPQ g p q) (h₂ : curvedHarmonicPQ g (m - p) (m - q)) :
    curvedSerrePairing g p q hp hq h₁ h₂ =
      ⟪complexSmoothToL2 m (p + q) (curvedSerreStar p q hp hq h₂.1.1),
        complexSmoothToL2 m (p + q) h₁.1.1⟫_ℂ := rfl

private theorem curvedSerrePairing_pointwise_aux {m k : ℕ} (hk : k ≤ 2 * m)
    (α : CExtForm m k) (β : CExtForm m (2 * m - k)) :
    ⟪((-1 : ℂ) ^ (k * (2 * m - k))) •
        cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
          (barHodgeStar (show 2 * m - k ≤ 2 * m by omega) β),
      α⟫_ℂ =
    (cExtBasis m (2 * m)).repr
      (cExtFormCast (Nat.add_sub_of_le hk) (cWedge m k (2 * m - k) α β)) (topFormIdx m) := by
  set γ : CExtForm m k :=
    ((-1 : ℂ) ^ (k * (2 * m - k))) •
      cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
        (barHodgeStar (show 2 * m - k ≤ 2 * m by omega) β)
  have hγ : barHodgeStar hk γ = β := by
    have hc : ∀ {a b : ℕ} (he : a = b) (hb : b ≤ 2 * m) (ha : a ≤ 2 * m) (x : CExtForm m a),
        barHodgeStar hb (cExtFormCast he x) =
          cExtFormCast (show 2 * m - a = 2 * m - b by omega) (barHodgeStar ha x) := by
      intro _ _ he _ _ _; subst he; rfl
    dsimp only [γ]
    rw [barHodgeStar_apply, map_smul, Complexify.cconj_smul_complex, map_pow, map_neg, map_one,
      ← barHodgeStar_apply, hc (show 2 * m - (2 * m - k) = k by omega) hk (by omega),
      barHodgeStar_barHodgeStar (show 2 * m - k ≤ 2 * m by omega), smul_smul,
      show 2 * m - (2 * m - k) = k by omega, mul_comm (2 * m - k) k, ← mul_pow,
      show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul ℂ]
  have hw := congrArg (fun x => (cExtBasis m (2 * m)).repr x (topFormIdx m))
    (cWedge_barHodgeStar_inner hk α γ)
  rw [hγ] at hw
  rw [hw, map_smul]
  change ⟪γ, α⟫_ℂ =
    (⟪γ, α⟫_ℂ • ((cExtBasis m (2 * m)).repr
      (cExtBasis m (2 * m) (topFormIdx m)))).ofLp (topFormIdx m)
  rw [OrthonormalBasis.repr_self]
  simp

private theorem curvedSerrePairing_pointwise {m k l : ℕ} (hk : k ≤ 2 * m)
    (hl : l = 2 * m - k) (α : CExtForm m k) (β : CExtForm m l) :
    ⟪((-1 : ℂ) ^ (k * (2 * m - k))) •
        cExtFormCast (show 2 * m - l = k by omega)
          (barHodgeStar (show l ≤ 2 * m by omega) β),
      α⟫_ℂ =
    (cExtBasis m (2 * m)).repr
      (cExtFormCast (show k + l = 2 * m by omega) (cWedge m k l α β)) (topFormIdx m) := by
  subst hl
  exact curvedSerrePairing_pointwise_aux hk α β

/-- Explicit Parseval torus-integral formula for `curvedSerrePairing`:
`⟨h₁, h₂⟩ = ∑'_ν topCoeff (h₁̂(ν) ∧ h₂̂(-ν))` (completely independent of the metric `g`). -/
theorem curvedSerrePairing_eq_tsum {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ)
    (hp : p ≤ m) (hq : q ≤ m)
    (h₁ : curvedHarmonicPQ g p q) (h₂ : curvedHarmonicPQ g (m - p) (m - q)) :
    curvedSerrePairing g p q hp hq h₁ h₂ =
      ∑' ν : Freq (2 * m), (cExtBasis m (2 * m)).repr
        (cExtFormCast (show (p + q) + ((m - p) + (m - q)) = 2 * m by omega)
          (cWedge m (p + q) ((m - p) + (m - q))
            (complexSmoothCoeff h₁.1.1 ν) (complexSmoothCoeff h₂.1.1 (-ν)))) (topFormIdx m) := by
  rw [curvedSerrePairing_apply, curvedSerreStar_apply, complexL2_inner_eq_tsum]
  refine tsum_congr fun ν => ?_
  rw [complexSmoothToL2_coeff, complexSmoothToL2_coeff, complexSmoothCoeff_smul,
    liftCExtSmooth_coeff, cSmoothBarStarFlat_coeff]
  exact curvedSerrePairing_pointwise (show p + q ≤ 2 * m by omega)
    (show (m - p) + (m - q) = 2 * m - (p + q) by omega) _ _

theorem curvedSerrePairing_self_barStar {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ)
    (hp : p ≤ m) (hq : q ≤ m) (h : curvedHarmonicPQ g p q) :
    curvedSerrePairing g p q hp hq h (curvedSerreAntiEquiv g p q hp hq h) =
      curvedSmoothInner g (p + q) h.1.1 h.1.1 := by
  have hdeg : 2 * m - (p + q) = (m - p) + (m - q) := by omega
  have hdeg' : 2 * m - ((m - p) + (m - q)) = p + q := by omega
  rw [curvedSerrePairing_apply, curvedSerreStar_apply, curvedSerreAntiEquiv_val]
  have hc : ∀ {a b : ℕ} (he : a = b) (hb : b ≤ 2 * m) (ha : a ≤ 2 * m) (x : ComplexSmoothForm m a),
      cSmoothBarStarFlat hb
        (liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap x) =
      liftCExtSmooth (cExtFormCast (show 2 * m - a = 2 * m - b by omega)
        ).toLinearIsometry.toContinuousLinearMap (cSmoothBarStarFlat ha x) := by
    intro _ _ he _ _ x; subst he
    have hs : ∀ {c : ℕ} (y : ComplexSmoothForm m c),
        liftCExtSmooth (cExtFormCast (rfl : c = c)).toLinearIsometry.toContinuousLinearMap y = y :=
      fun y => complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
    rw [hs, hs]
  rw [hc hdeg (by omega) (by omega)]
  have hcc : liftCExtSmooth (cExtFormCast hdeg').toLinearIsometry.toContinuousLinearMap
      (liftCExtSmooth (cExtFormCast (show 2 * m - (2 * m - (p + q)) =
          2 * m - ((m - p) + (m - q)) by omega)).toLinearIsometry.toContinuousLinearMap
        (cSmoothBarStarFlat (by omega)
          (cSmoothBarStarFlat (by omega) (cSmoothMetricWeight g (p + q) h.1.1)))) =
      liftCExtSmooth (cExtFormCast (show 2 * m - (2 * m - (p + q)) = p + q by omega)
        ).toLinearIsometry.toContinuousLinearMap
        (cSmoothBarStarFlat (by omega)
          (cSmoothBarStarFlat (by omega) (cSmoothMetricWeight g (p + q) h.1.1))) :=
    complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_cExtFormCast]
  rw [hcc, cSmoothBarStarFlat_cSmoothBarStarFlat, smul_smul, ← mul_pow,
    show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul ℂ]
  rfl

theorem curvedSerrePairing_injective {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ)
    (hp : p ≤ m) (hq : q ≤ m) :
    Function.Injective (curvedSerrePairing g p q hp hq) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  have hv := congrArg (fun f => f (curvedSerreAntiEquiv g p q hp hq h)) hh
  rw [curvedSerrePairing_self_barStar] at hv
  exact Subtype.ext (Subtype.ext ((curvedSmoothInner_self_eq_zero_iff g (p + q) h.1.1).mp hv))

/-- Canonical `ℂ`-linear curved Serre duality isomorphism:
`curvedHarmonicPQ g p q ≃ₗ[ℂ] Module.Dual ℂ (curvedHarmonicPQ g (m - p) (m - q))`. -/
def curvedSerreDualityEquiv {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    curvedHarmonicPQ g p q ≃ₗ[ℂ] Module.Dual ℂ (curvedHarmonicPQ g (m - p) (m - q)) :=
  have : FiniteDimensional ℂ (curvedHarmonicPQ g p q) :=
    curvedHarmonicPQ_finiteDimensional g p q
  have : FiniteDimensional ℂ (curvedHarmonicPQ g (m - p) (m - q)) :=
    curvedHarmonicPQ_finiteDimensional g (m - p) (m - q)
  have hfr : Module.finrank ℂ (curvedHarmonicPQ g p q) =
      Module.finrank ℂ (Module.Dual ℂ (curvedHarmonicPQ g (m - p) (m - q))) := by
    rw [Subspace.dual_finrank_eq, finrank_curvedHarmonicPQ, finrank_curvedHarmonicPQ,
      Nat.choose_symm hp, Nat.choose_symm hq]
  have hinj := curvedSerrePairing_injective g p q hp hq
  LinearEquiv.ofBijective (curvedSerrePairing g p q hp hq)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

/-- Curved Serre duality dimension equality: `h^{p,q}_g = h^{m-p, m-q}_g`. -/
theorem curvedSerreDuality_finrank {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ)
    (hp : p ≤ m) (hq : q ≤ m) :
    Module.finrank ℂ (curvedHarmonicPQ g p q) =
      Module.finrank ℂ (curvedHarmonicPQ g (m - p) (m - q)) := by
  rw [finrank_curvedHarmonicPQ, finrank_curvedHarmonicPQ, Nat.choose_symm hp, Nat.choose_symm hq]

/-! ### Part 2: Curved Hard Lefschetz, primitive decomposition, `∂∂̄`-lemma, and Theorem 4.4 -/

/-- `𝔰𝔩₂(ℂ)` representation on curved Kähler complex harmonic forms `curvedComplexHarmonic g`. -/
def curvedHarmonicSL2Rep {m : ℕ} (g : SmoothKahlerMetric m) :
    SL2Rep m (fun k => curvedComplexHarmonic g k) where
  zero_above k hk := curvedComplexHarmonic_subsingleton_of_gt g hk
  L k :=
    { toFun := fun h => ⟨curvedSmoothL g k h.1, by
        change curvedSmoothLaplacian g (k + 2) (curvedSmoothL g k h.1) = 0
        rw [curvedSmoothLaplacian_comm_L, h.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  Λ k :=
    { toFun := fun h => ⟨curvedSmoothLambda g k h.1, by
        change curvedSmoothLaplacian g k (curvedSmoothLambda g k h.1) = 0
        rw [curvedSmoothLaplacian_comm_Lambda, h.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  comm_zero := fun h => Subtype.ext (curvedSmoothLambda_L_zero g h.1)
  comm_one := fun h => Subtype.ext (curvedSmoothLambda_L_one g h.1)
  comm_succ_succ := fun _ h => Subtype.ext (curvedSmoothLambda_L_succ_succ g h.1)

/-- Curved Hard Lefschetz isomorphism `L_g^{m-k} : ℌ^k_g ≃ₗ[ℂ] ℌ^{2m-k}_g` (`k ≤ m`). -/
def curvedHardLefschetzEquiv {m k : ℕ} (g : SmoothKahlerMetric m) (hk : k ≤ m) :
    curvedComplexHarmonic g k ≃ₗ[ℂ] curvedComplexHarmonic g (2 * m - k) :=
  have : ∀ j : ℕ, FiniteDimensional ℂ (curvedComplexHarmonic g j) :=
    fun j => curvedComplexHarmonic_finiteDimensional g j
  (curvedHarmonicSL2Rep g).hardLefschetzEquiv hk

/-- Curved Lefschetz primitive decomposition:
`ℌ^k_g ≃ₗ[ℂ] ∏_{r=k-m}^{⌊k/2⌋} P^{k-2r}_g` (`k ≤ 2m`). -/
def curvedPrimitiveDecompEquiv {m k : ℕ} (g : SmoothKahlerMetric m) (hk : k ≤ 2 * m) :
    (∀ r : Finset.Icc (k - m) (k / 2), (curvedHarmonicSL2Rep g).primitive (k - 2 * r.1)) ≃ₗ[ℂ]
      curvedComplexHarmonic g k :=
  have : ∀ j : ℕ, FiniteDimensional ℂ (curvedComplexHarmonic g j) :=
    fun j => curvedComplexHarmonic_finiteDimensional g j
  (curvedHarmonicSL2Rep g).primitiveDecompEquiv hk

/-- **Curved `∂∂̄`-lemma**: for any smooth `(k + 2)`-form `α` with `∂ α = 0` and `∂̄ α = 0`,
if `α` is `∂`-exact, `∂̄`-exact, or `d`-exact, then `α = ∂ ∂̄ β` for the explicit smooth form
`β = 4 ∂̄*_g ∂*_g G_g² α`. -/
theorem curved_ddbar_lemma {m k : ℕ} (g : SmoothKahlerMetric m)
    (α : ComplexSmoothForm m (k + 2))
    (hdel : smoothDel m (k + 2) α = 0)
    (hdelBar : smoothDelBar m (k + 2) α = 0)
    (hexact : (∃ η, smoothDel m (k + 1) η = α) ∨
              (∃ η, smoothDelBar m (k + 1) η = α) ∨
              (∃ η, cSmoothD m (k + 1) η = α)) :
    let β := (4 : ℂ) • curvedSmoothDelBarStar g k (curvedSmoothDelStar g (k + 1)
      (cSmoothCurvedGreen g (k + 2) (cSmoothCurvedGreen g (k + 2) α)))
    α = smoothDel m (k + 1) (smoothDelBar m k β) := by
  intro β
  have hH0 : cSmoothCurvedHarmProj g (k + 2) α = 0 := by
    refine curvedSmoothInner_eq_zero_of_forall g fun _ => ?_
    set p := cSmoothCurvedHarmProj g (k + 2) α
    have hp_mem : p ∈ curvedComplexHarmonic g (k + 2) := cSmoothCurvedHarmProj_mem g (k + 2) α
    have hself : curvedSmoothInner g (k + 2) p p = 0 := by
      have hp_α : curvedSmoothInner g (k + 2) p α = 0 := by
        rcases hexact with ⟨η, rfl⟩ | ⟨η, rfl⟩ | ⟨η, rfl⟩
        · rw [← curvedSmoothInner_conj_symm, curvedSmoothDelStar_adjoint,
            ((mem_curvedComplexHarmonic_iff_del_succ g p).mp hp_mem).2,
            curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_right, map_zero]
        · rw [← curvedSmoothInner_conj_symm, curvedSmoothDelBarStar_adjoint,
            ((mem_curvedComplexHarmonic_iff_delBar_succ g p).mp hp_mem).2,
            curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_right, map_zero]
        · rw [← curvedSmoothInner_conj_symm, cSmoothCurvedCodiff_adjoint,
            ((mem_curvedComplexHarmonic_iff_d_succ g p).mp hp_mem).2,
            curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_right, map_zero]
      have hdec := cSmoothCurvedHodge_identity g (k + 2) α
      have horth : curvedSmoothInner g (k + 2) p
          (curvedSmoothLaplacian g (k + 2) (cSmoothCurvedGreen g (k + 2) α)) = 0 := by
        rw [← curvedSmoothLaplacian_selfAdjoint, hp_mem, curvedSmoothInner_eq_curvedL2,
          map_zero, inner_zero_left]
      calc curvedSmoothInner g (k + 2) p p
          = curvedSmoothInner g (k + 2) p (p + curvedSmoothLaplacian g (k + 2)
              (cSmoothCurvedGreen g (k + 2) α)) := by
              rw [curvedSmoothInner_add_right, horth, add_zero]
        _ = curvedSmoothInner g (k + 2) p α := by rw [← hdec]
        _ = 0 := hp_α
    rw [(curvedSmoothInner_self_eq_zero_iff g (k + 2) p).mp hself, curvedSmoothInner_eq_curvedL2,
      map_zero, inner_zero_left]
  set Gα := cSmoothCurvedGreen g (k + 2) α
  set G2α := cSmoothCurvedGreen g (k + 2) Gα
  have hdel_Gα : smoothDel m (k + 2) Gα = 0 := by
    rw [cSmoothCurvedGreen_comm_del, hdel, map_zero]
  have hdelBar_G2α : smoothDelBar m (k + 2) G2α = 0 := by
    rw [cSmoothCurvedGreen_comm_delBar, cSmoothCurvedGreen_comm_delBar, hdelBar, map_zero, map_zero]
  have hmid : (2 : ℂ) • smoothDelBar m k (curvedSmoothDelBarStar g k
      (curvedSmoothDelStar g (k + 1) G2α)) = curvedSmoothDelStar g (k + 1) Gα := by
    have hdb0 : smoothDelBar m (k + 1) (curvedSmoothDelStar g (k + 1) G2α) = 0 := by
      have ha := curvedSmooth_delBar_delStar_anti_succ g G2α
      rw [hdelBar_G2α, map_zero, add_zero] at ha; exact ha
    have hlap : (2 : ℂ) • curvedSmoothDelBarLaplacian g (k + 1)
        (curvedSmoothDelStar g (k + 1) G2α) =
        curvedSmoothDelStar g (k + 1) (curvedSmoothLaplacian g (k + 2) G2α) := by
      rw [← curvedSmoothLaplacian_eq_two_delBar, curvedSmoothLaplacian_comm_delStar]
    rw [curvedSmoothDelBarLaplacian_succ, hdb0, map_zero, add_zero,
      cSmoothCurvedLaplacian_green, cSmoothCurvedHarmProj_green, sub_zero] at hlap
    exact hlap
  have htop : (2 : ℂ) • smoothDel m (k + 1) (curvedSmoothDelStar g (k + 1) Gα) = α := by
    have hlap : (2 : ℂ) • curvedSmoothDelLaplacian g (k + 2) Gα =
        curvedSmoothLaplacian g (k + 2) Gα := (curvedSmoothLaplacian_eq_two_del g (k + 2) Gα).symm
    rw [curvedSmoothDelLaplacian_succ, hdel_Gα, map_zero, add_zero,
      cSmoothCurvedLaplacian_green, hH0, sub_zero] at hlap
    exact hlap
  calc α = (2 : ℂ) • smoothDel m (k + 1) (curvedSmoothDelStar g (k + 1) Gα) := htop.symm
    _ = (2 : ℂ) • smoothDel m (k + 1) ((2 : ℂ) • smoothDelBar m k
          (curvedSmoothDelBarStar g k (curvedSmoothDelStar g (k + 1) G2α))) := by rw [← hmid]
    _ = smoothDel m (k + 1) (smoothDelBar m k β) := by
          dsimp only [β, G2α, Gα]; rw [map_smul, map_smul, smul_smul]; norm_num

/-- Pure `(p, q)` corollary of `curved_ddbar_lemma`: `d α = 0` alone suffices. -/
theorem curved_ddbar_lemma_of_formPQ {m p q k : ℕ} (g : SmoothKahlerMetric m)
    (hdeg : p + q = k + 2) (α : ComplexSmoothForm m (p + q)) (hα : α ∈ SmoothFormPQ m p q)
    (hd : cSmoothD m (p + q) α = 0)
    (hexact : (∃ η, smoothDel m (k + 1) η = cast (by rw [hdeg]) α) ∨
              (∃ η, smoothDelBar m (k + 1) η = cast (by rw [hdeg]) α) ∨
              (∃ η, cSmoothD m (k + 1) η = cast (by rw [hdeg]) α)) :
    ∃ β : ComplexSmoothForm m k,
      cast (by rw [hdeg]) α = smoothDel m (k + 1) (smoothDelBar m k β) := by
  have ⟨hdel, hdelBar⟩ :=
    (smoothDel_and_smoothDelBar_eq_zero_iff_cSmoothD_of_formPQ hα).mpr hd
  have hcast_del : smoothDel m (k + 2) (cast (by rw [hdeg]) α) = 0 := by
    have h : ∀ {a b : ℕ} (hab : a = b) (x : ComplexSmoothForm m a),
        smoothDel m a x = 0 → smoothDel m b (cast (by rw [hab]) x) = 0 := by
      intro _ _ hab _ hx; subst hab; exact hx
    exact h hdeg α hdel
  have hcast_delBar : smoothDelBar m (k + 2) (cast (by rw [hdeg]) α) = 0 := by
    have h : ∀ {a b : ℕ} (hab : a = b) (x : ComplexSmoothForm m a),
        smoothDelBar m a x = 0 → smoothDelBar m b (cast (by rw [hab]) x) = 0 := by
      intro _ _ hab _ hx; subst hab; exact hx
    exact h hdeg α hdelBar
  exact ⟨_, curved_ddbar_lemma g (cast (by rw [hdeg]) α) hcast_del hcast_delBar hexact⟩

/-- **Theorem 4.4 (Curved Kähler Hodge Theory on `(𝕋^{2m}, J₀, g)`)**:
for any uniformly elliptic `ℤ^{2m}`-periodic smooth Hermitian Kähler metric `g`, establishes:
1. Exact unique `L²_g`-orthogonal smooth curved Dolbeault Hodge decomposition,
   `SmoothDolbeault m p q ≃ₗ[ℂ] curvedHarmonicPQ g p q`, metric-independent Hodge numbers
   `h^{p,q}_g = m.choose p * m.choose q`, and Hodge symmetry `h^{p,q}_g = h^{q,p}_g`.
2. Curved Serre duality (`curvedHarmonicPQ g p q ≃ₗ⋆[ℂ] curvedHarmonicPQ g (m-p) (m-q)` and
   `curvedHarmonicPQ g p q ≃ₗ[ℂ] Dual ℂ (curvedHarmonicPQ g (m-p) (m-q))`).
3. Hodge `(p, q)`-decomposition of `Complexify (SmoothDeRham (2 * m) k)` and Betti–Hodge sum.
4. Curved Hard Lefschetz isomorphism `L_g^{m-k} : ℌ^k_g ≃ₗ[ℂ] ℌ^{2m-k}_g` (`k ≤ m`) and Lefschetz
   primitive decomposition (`k ≤ 2m`).
5. Curved `∂∂̄`-lemma with explicit smooth primitive `β = 4 ∂̄*_g ∂*_g G_g² α`. -/
theorem thm_curved_kahler_hodge {m : ℕ} (g : SmoothKahlerMetric m) :
    (∀ (p q : ℕ),
      (∀ ω : SmoothFormPQ m p q,
        let h : SmoothFormPQ m p q :=
          ⟨cSmoothCurvedHarmProj g (p + q) ω.1, cSmoothCurvedHarmProj_mem_formPQ g ω.2⟩
        let a : SmoothFormPQ m p q := curvedSmoothDelBarDelBarStarGreen g p q ω
        let b : SmoothFormPQ m p q :=
          ⟨(2 : ℂ) • curvedSmoothDelBarStar g (p + q)
              (smoothDelBar m (p + q) (cSmoothCurvedGreen g (p + q) ω.1)), fun ν => by
            rw [complexSmoothCoeff_smul]
            exact Submodule.smul_mem _ _ (curvedSmoothDelBarStar_mem_formPQ g (fun μ => by
              rw [smoothDelBar_coeff]
              exact Submodule.smul_mem _ _
                (delBarSymbol_mem_formPQ _ (cSmoothCurvedGreen_mem_formPQ g ω.2 μ))) ν)⟩
        ω = h + a + b ∧
        h ∈ curvedHarmonicPQ g p q ∧
        curvedSmoothInner g (p + q) h.1 a.1 = 0 ∧
        curvedSmoothInner g (p + q) h.1 b.1 = 0 ∧
        curvedSmoothInner g (p + q) a.1 b.1 = 0) ∧
      Nonempty (SmoothDolbeault m p q ≃ₗ[ℂ] curvedHarmonicPQ g p q) ∧
      Module.finrank ℂ (curvedHarmonicPQ g p q) = m.choose p * m.choose q ∧
      Nonempty (curvedHarmonicPQ g p q ≃ₗ⋆[ℂ] curvedHarmonicPQ g q p) ∧
      Module.finrank ℂ (curvedHarmonicPQ g p q) =
        Module.finrank ℂ (curvedHarmonicPQ g q p)) ∧
    (∀ (p q : ℕ), p ≤ m → q ≤ m →
      Nonempty (curvedHarmonicPQ g p q ≃ₗ⋆[ℂ] curvedHarmonicPQ g (m - p) (m - q)) ∧
      Nonempty (curvedHarmonicPQ g p q ≃ₗ[ℂ]
        Module.Dual ℂ (curvedHarmonicPQ g (m - p) (m - q))) ∧
      Module.finrank ℂ (curvedHarmonicPQ g p q) =
        Module.finrank ℂ (curvedHarmonicPQ g (m - p) (m - q))) ∧
    (∀ k : Fin (2 * m + 1),
      Nonempty (Complexify (SmoothDeRham (2 * m) k) ≃ₗ[ℂ]
        ((p : Fin (k.1 + 1)) → curvedHarmonicPQ g p.1 (k.1 - p.1))) ∧
      Module.finrank ℂ (curvedComplexHarmonic g k.1) =
        ∑ p : Fin (k.1 + 1), Module.finrank ℂ (curvedHarmonicPQ g p.1 (k.1 - p.1))) ∧
    (∀ k : ℕ, k ≤ m →
      Nonempty (curvedComplexHarmonic g k ≃ₗ[ℂ] curvedComplexHarmonic g (2 * m - k))) ∧
    (∀ k : ℕ, k ≤ 2 * m →
      Nonempty ((∀ r : Finset.Icc (k - m) (k / 2),
        (curvedHarmonicSL2Rep g).primitive (k - 2 * r.1)) ≃ₗ[ℂ] curvedComplexHarmonic g k)) ∧
    (∀ (k : ℕ) (α : ComplexSmoothForm m (k + 2)),
      smoothDel m (k + 2) α = 0 →
      smoothDelBar m (k + 2) α = 0 →
      ((∃ η, smoothDel m (k + 1) η = α) ∨
       (∃ η, smoothDelBar m (k + 1) η = α) ∨
       (∃ η, cSmoothD m (k + 1) η = α)) →
      ∃ β : ComplexSmoothForm m k, α = smoothDel m (k + 1) (smoothDelBar m k β)) :=
  ⟨fun p q => ⟨fun ω =>
      let hd := curvedSmoothDolbeaultHodge_decomp g ω
      ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1⟩,
      ⟨curvedDolbeaultEquivHarmonic g p q⟩,
      finrank_curvedHarmonicPQ g p q,
      ⟨curvedHodgeSymmetryEquiv g p q⟩,
      curvedHodgeSymmetry_finrank g p q⟩,
    fun p q hp hq => ⟨⟨curvedSerreAntiEquiv g p q hp hq⟩,
      ⟨curvedSerreDualityEquiv g p q hp hq⟩,
      curvedSerreDuality_finrank g p q hp hq⟩,
    fun k => ⟨⟨curvedHodgeDecompEquiv g k⟩, finrank_curvedHodgeDecomp g k⟩,
    fun _ hk => ⟨curvedHardLefschetzEquiv g hk⟩,
    fun _ hk => ⟨curvedPrimitiveDecompEquiv g hk⟩,
    fun _ α hd hdb hex => ⟨_, curved_ddbar_lemma g α hd hdb hex⟩⟩

end BotgeAnalysis2Lean.Kahler
