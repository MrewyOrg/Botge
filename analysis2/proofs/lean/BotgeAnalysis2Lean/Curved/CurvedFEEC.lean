/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.LipschitzMetric
public import BotgeAnalysis2Lean.Core.FEECSpectral

/-!
# Curved FEEC: Fourier–Galerkin approximation on curved Lipschitz tori (Theorem 3.3)

Constructs the finite-dimensional Fourier–Galerkin subcomplex `curvedGalerkinSubcomplex g k N`
for every `N : ℕ` (modes in `freqBox n N`), the uniformly bounded cochain projection
`curvedGalerkinProj g k N` converging pointwise to the identity, and the symmetric Galerkin
resolvent `curvedGalerkinResolvent g k N = Q_N ∘ (I + Δ_{g,k})⁻¹ ∘ Q_N` using the `g`-orthogonal
projection `Q_N`.

Proves `‖K - K_N‖ → 0` via `Core.norm_comp_tendsto_zero_of_compact`, and instantiates
**Core Theorem 0.4 (`thm_feec_convergence_and_spectral`)** in capstone
**Theorem 3.3 (`thm_curved_feec_fourier_galerkin`)**:

1. uniform discrete Poincaré–Friedrichs stability across all `N`;
2. eventual exact Betti-number recovery `finrank H^k_{g,N} = n.choose k`;
3. spurious-free convergence of every nonzero eigenvalue limit of `K_N` to an eigenvalue of
   `(I + Δ_{g,k})⁻¹`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators ENNReal
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Core
open BotgeAnalysis2Lean.Flat

/-! ### Part 1: Fourier–Galerkin subspaces and uniformly bounded cochain projections -/

/-- Flat Fourier–Galerkin truncation `π_N : L2Form n k →L[ℝ] L2Form n k` onto `freqBox n N`. -/
def flatTruncL2CLM (n k N : ℕ) : L2Form n k →L[ℝ] L2Form n k :=
  sobolevFormMap (fourierTrunc 0 0 N)

theorem flatTruncL2CLM_coeff (n k N : ℕ) (ω : L2Form n k) (I : FormIdx n k) (m : Freq n) :
    ((flatTruncL2CLM n k N ω).ofLp I).coeff m =
      if m ∈ freqBox n N then (ω.ofLp I).coeff m else 0 := by
  rw [flatTruncL2CLM, sobolevFormMap_apply, fourierTrunc_coeff]

theorem flatTruncL2CLM_norm_le_one (n k N : ℕ) (ω : L2Form n k) :
    ‖flatTruncL2CLM n k N ω‖ ≤ ‖ω‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg ω)
  rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
  refine ((flatTruncL2CLM n k N ω).ofLp I).summable_weighted_norm_sq.tsum_le_tsum (fun m => ?_)
    (ω.ofLp I).summable_weighted_norm_sq
  rw [flatTruncL2CLM_coeff]
  by_cases hm : m ∈ freqBox n N
  · rw [ite_eq_left hm]
  · rw [ite_eq_right hm, norm_zero, zero_pow (by norm_num), mul_zero]; positivity

theorem flatTruncL2CLM_idemp (n k N : ℕ) (ω : L2Form n k) :
    flatTruncL2CLM n k N (flatTruncL2CLM n k N ω) = flatTruncL2CLM n k N ω := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  simp only [flatTruncL2CLM_coeff]
  by_cases hm : m ∈ freqBox n N <;> simp [hm]

theorem flatTruncL2CLM_tendsto_self (n k : ℕ) (ω : L2Form n k) :
    Tendsto (fun N : ℕ => ‖ω - flatTruncL2CLM n k N ω‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsq : ∀ I : FormIdx n k,
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ‖ω.ofLp I - (flatTruncL2CLM n k N ω).ofLp I‖ ^ 2 <
          ε ^ 2 / ((Fintype.card (FormIdx n k) : ℝ) + 1) := fun I => by
    have hsum := (ω.ofLp I).summable_weighted_norm_sq
    let δ := ε ^ 2 / ((Fintype.card (FormIdx n k) : ℝ) + 1)
    have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) (by positivity)
    obtain ⟨s, hs⟩ := ((tendsto_order.mp hsum.hasSum).1
      ((∑' m : Freq n, (sobolevWeight 0 m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2) - δ)
      (by linarith)).exists
    let N₀ : ℕ := s.sup fun m => Finset.univ.sup fun i : Fin n => (m i).natAbs
    refine ⟨N₀, fun N hN => ?_⟩
    have hsub : s ⊆ freqBox n N := fun m hm => by
      rw [freqBox, Fintype.mem_piFinset]
      intro i; rw [Finset.mem_Icc]
      have hi : (m i).natAbs ≤ N₀ :=
        (Finset.le_sup (f := fun j : Fin n => (m j).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun r : Freq n => Finset.univ.sup fun j => (r j).natAbs) hm)
      omega
    have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl (s := (freqBox n N : Set (Freq n)))
    have htail : ∑' m : {m : Freq n // m ∉ freqBox n N},
        (sobolevWeight 0 m.1) ^ 2 * ‖(ω.ofLp I).coeff m.1‖ ^ 2 < δ := by
      have hle : ∑ m ∈ s, (sobolevWeight 0 m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2 ≤
          ∑ m ∈ freqBox n N, (sobolevWeight 0 m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have hcoe : (∑ b : (freqBox n N : Set (Freq n)),
          (sobolevWeight 0 b.1) ^ 2 * ‖(ω.ofLp I).coeff b.1‖ ^ 2) =
          ∑ m ∈ freqBox n N, (sobolevWeight 0 m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2 :=
        Finset.sum_coe_sort (freqBox n N)
          (fun m => (sobolevWeight 0 m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2)
      have hts_eq : (∑ m ∈ freqBox n N, (sobolevWeight 0 m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2) +
          ∑' m : {m : Freq n // m ∉ freqBox n N},
            (sobolevWeight 0 m.1) ^ 2 * ‖(ω.ofLp I).coeff m.1‖ ^ 2 =
          ∑' m : Freq n, (sobolevWeight 0 m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2 := by
        have hfin_ts : (∑' b : (freqBox n N : Set (Freq n)),
            (sobolevWeight 0 b.1) ^ 2 * ‖(ω.ofLp I).coeff b.1‖ ^ 2) =
            ∑ m ∈ freqBox n N, (sobolevWeight 0 m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2 :=
          (tsum_fintype (L := SummationFilter.unconditional _) _).trans hcoe
        rw [← hfin_ts]; exact hsplit
      linarith [hs, hle, hts_eq]
    have hdiff_eq : ‖ω.ofLp I - (flatTruncL2CLM n k N ω).ofLp I‖ ^ 2 =
        ∑' m : {m : Freq n // m ∉ freqBox n N},
          (sobolevWeight 0 m.1) ^ 2 * ‖(ω.ofLp I).coeff m.1‖ ^ 2 := by
      rw [SobolevScalar.norm_sq_eq_tsum]
      have hds := (ω.ofLp I - (flatTruncL2CLM n k N ω).ofLp I).summable_weighted_norm_sq
      rw [← hds.tsum_subtype_add_tsum_subtype_compl (s := (freqBox n N : Set (Freq n)))]
      have h0 : ∑' m : (freqBox n N : Set (Freq n)),
          (sobolevWeight 0 m.1) ^ 2 *
            ‖(ω.ofLp I - (flatTruncL2CLM n k N ω).ofLp I).coeff m.1‖ ^ 2 = 0 := by
        rw [show (fun m : (freqBox n N : Set (Freq n)) =>
            (sobolevWeight 0 m.1) ^ 2 *
              ‖(ω.ofLp I - (flatTruncL2CLM n k N ω).ofLp I).coeff m.1‖ ^ 2) = fun _ => 0 from
          funext fun m => by
            have hm : m.1 ∈ freqBox n N := Finset.mem_coe.mp m.2
            rw [SobolevScalar.sub_coeff, flatTruncL2CLM_coeff, ite_eq_left hm, sub_self,
              norm_zero, zero_pow (by norm_num), mul_zero]]
        exact tsum_zero
      rw [h0, zero_add]
      refine tsum_congr fun m => ?_
      have hm : m.1 ∉ freqBox n N := fun h => m.2 (Finset.mem_coe.mpr h)
      rw [SobolevScalar.sub_coeff, flatTruncL2CLM_coeff, ite_eq_right hm, sub_zero]
    rw [hdiff_eq]; exact htail
  choose N_I hN_I using hsq
  refine ⟨Finset.univ.sup N_I, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hnorm_sq : ‖ω - flatTruncL2CLM n k N ω‖ ^ 2 < ε ^ 2 := by
    rw [sobolevForm_norm_sq_eq_sum]
    have hle : ∑ I : FormIdx n k, ‖ω.ofLp I - (flatTruncL2CLM n k N ω).ofLp I‖ ^ 2 ≤
        ∑ _I : FormIdx n k, ε ^ 2 / ((Fintype.card (FormIdx n k) : ℝ) + 1) :=
      Finset.sum_le_sum fun I _ =>
        (hN_I I N ((Finset.le_sup (Finset.mem_univ I)).trans hN)).le
    have hlt : (Fintype.card (FormIdx n k) : ℝ) *
        (ε ^ 2 / ((Fintype.card (FormIdx n k) : ℝ) + 1)) < ε ^ 2 := by
      have hc : (Fintype.card (FormIdx n k) : ℝ) < (Fintype.card (FormIdx n k) : ℝ) + 1 := by
        linarith
      calc _ = (Fintype.card (FormIdx n k) : ℝ) / ((Fintype.card (FormIdx n k) : ℝ) + 1) *
              ε ^ 2 := by ring
        _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hc)
            (sq_pos_of_pos hε)
        _ = ε ^ 2 := one_mul _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    exact hle.trans_lt hlt
  nlinarith [norm_nonneg (ω - flatTruncL2CLM n k N ω), hε]

/-- Finite-dimensional Fourier–Galerkin subspace of curved `k`-forms supported in `freqBox n N`. -/
def fourierGalerkinSubspace {n : ℕ} (g : RoughMetric n) (k N : ℕ) :
    Submodule ℝ (CurvedL2Form g k) where
  carrier := {ω | ∀ (I : FormIdx n k) (m : Freq n), m ∉ freqBox n N → (ω.ofFlat.ofLp I).coeff m = 0}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb I m hm := by
    change ((_ + _ : L2Form n k).ofLp I).coeff m = 0
    rw [WithLp.ofLp_add, Pi.add_apply, SobolevScalar.add_coeff, ha I m hm, hb I m hm, add_zero]
  smul_mem' r a ha I m hm := by
    change ((r • a.ofFlat : L2Form n k).ofLp I).coeff m = 0
    rw [WithLp.ofLp_smul, Pi.smul_apply, SobolevScalar.smul_coeff, ha I m hm, mul_zero]

theorem fourierGalerkinSubspace_finiteDimensional {n : ℕ} (g : RoughMetric n) (k N : ℕ) :
    FiniteDimensional ℝ (fourierGalerkinSubspace g k N) := by
  let f : fourierGalerkinSubspace g k N →ₗ[ℝ] (FormIdx n k → freqBox n N → ℂ) :=
    { toFun := fun ω I m => (ω.1.ofFlat.ofLp I).coeff m.1
      map_add' := fun _ _ => funext fun _ => funext fun _ => SobolevScalar.add_coeff _ _ _
      map_smul' := fun _ _ => funext fun _ => funext fun _ => SobolevScalar.smul_coeff _ _ _ }
  have hinj : Function.Injective f := fun a b hab => Subtype.ext (CurvedL2Form.ext
    (WithLp.ofLp_injective 2 (funext fun I => by
      ext m
      by_cases hm : m ∈ freqBox n N
      · exact congrFun (congrFun hab I) ⟨m, hm⟩
      · rw [a.2 I m hm, b.2 I m hm])))
  exact FiniteDimensional.of_injective f hinj

theorem fourierGalerkinSubspace_mem_curvedDOp {n : ℕ} (g : RoughMetric n) (k N : ℕ)
    (ω : CurvedL2Form g k) (hω : ω ∈ fourierGalerkinSubspace g k N) :
    ω ∈ (curvedDOp g k).domain := fun J => by
  have hfin : Set.Finite (Function.support fun m : Freq n =>
      flatDSymbol n k m (fun I => (ω.ofFlat.ofLp I).coeff m) J) :=
    (freqBox n N).finite_toSet.subset fun m hm => by
      by_contra hnot
      apply hm
      simp only [flatDSymbol]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ J.val
      · rw [dite_eq_left hj, hω (eraseIdx J j hj) m hnot, mul_zero]
      · rw [dite_eq_right hj]
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
  exact summable_of_ne_finset_zero (s := freqBox n N) fun m hm => by
    have h0 : flatDSymbol n k m (fun I => (ω.ofFlat.ofLp I).coeff m) J = 0 := by
      simp only [flatDSymbol]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ J.val
      · rw [dite_eq_left hj, hω (eraseIdx J j hj) m hm, mul_zero]
      · rw [dite_eq_right hj]
    simp [h0]

theorem fourierGalerkinSubspace_maps_d {n : ℕ} (g : RoughMetric n) (k N : ℕ)
    (ω : CurvedL2Form g k) (hω : ω ∈ fourierGalerkinSubspace g k N) :
    curvedDOp g k ⟨ω, fourierGalerkinSubspace_mem_curvedDOp g k N ω hω⟩ ∈
      fourierGalerkinSubspace g (k + 1) N := fun J m hm => by
  change flatDSymbol n k m (fun I => (ω.ofFlat.ofLp I).coeff m) J = 0
  simp only [flatDSymbol]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj, hω (eraseIdx J j hj) m hm, mul_zero]
  · rw [dite_eq_right hj]

/-- Curved Fourier–Galerkin truncation `π_N : CurvedL2Form g k →L[ℝ] CurvedL2Form g k`. -/
def curvedTruncCLM {n : ℕ} (g : RoughMetric n) (k N : ℕ) :
    CurvedL2Form g k →L[ℝ] CurvedL2Form g k :=
  (CurvedL2Form.toFlatEquiv g k).symm.toContinuousLinearMap.comp
    ((flatTruncL2CLM n k N).comp (CurvedL2Form.toFlatEquiv g k).toContinuousLinearMap)

theorem curvedTruncCLM_norm_le {n : ℕ} (g : RoughMetric n) (k N : ℕ) :
    ‖curvedTruncCLM g k N‖ ≤
      Real.sqrt (metricHi g.c₀ g.C₀ n k) / Real.sqrt (metricLo g.c₀ g.C₀ n k) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ω => ?_
  have hlo_pos : 0 < Real.sqrt (metricLo g.c₀ g.C₀ n k) :=
    Real.sqrt_pos.mpr (metricLo_pos g.hc₀ g.hle n k)
  calc ‖curvedTruncCLM g k N ω‖
      ≤ Real.sqrt (metricHi g.c₀ g.C₀ n k) * ‖flatTruncL2CLM n k N ω.ofFlat‖ :=
        CurvedL2Form.norm_equiv_hi _
    _ ≤ Real.sqrt (metricHi g.c₀ g.C₀ n k) * ‖ω.ofFlat‖ :=
        mul_le_mul_of_nonneg_left (flatTruncL2CLM_norm_le_one n k N _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (metricHi g.c₀ g.C₀ n k) *
          ((Real.sqrt (metricLo g.c₀ g.C₀ n k))⁻¹ * ‖ω‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have := mul_le_mul_of_nonneg_left (CurvedL2Form.norm_equiv_lo ω)
          (inv_nonneg.mpr hlo_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hlo_pos.ne', one_mul] at this
    _ = _ := by ring

theorem curvedTruncCLM_mem {n : ℕ} (g : RoughMetric n) (k N : ℕ) (ω : CurvedL2Form g k) :
    curvedTruncCLM g k N ω ∈ fourierGalerkinSubspace g k N := fun I m hm => by
  change ((flatTruncL2CLM n k N ω.ofFlat).ofLp I).coeff m = 0
  rw [flatTruncL2CLM_coeff, ite_eq_right hm]

theorem curvedTruncCLM_id_on {n : ℕ} (g : RoughMetric n) (k N : ℕ)
    (ω : CurvedL2Form g k) (hω : ω ∈ fourierGalerkinSubspace g k N) :
    curvedTruncCLM g k N ω = ω :=
  CurvedL2Form.ext (WithLp.ofLp_injective 2 (funext fun I => by
    ext m
    change ((flatTruncL2CLM n k N ω.ofFlat).ofLp I).coeff m = _
    rw [flatTruncL2CLM_coeff]
    by_cases hm : m ∈ freqBox n N
    · simp [hm]
    · simp [hm, hω I m hm]))

theorem curvedTruncCLM_tendsto_self {n : ℕ} (g : RoughMetric n) (k : ℕ) (ω : CurvedL2Form g k) :
    Tendsto (fun N : ℕ => ‖ω - curvedTruncCLM g k N ω‖) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ =>
      Real.sqrt (metricHi g.c₀ g.C₀ n k) * ‖ω.ofFlat - flatTruncL2CLM n k N ω.ofFlat‖)
      atTop (𝓝 0) := by
    have h := (flatTruncL2CLM_tendsto_self n k ω.ofFlat).const_mul
      (Real.sqrt (metricHi g.c₀ g.C₀ n k))
    rwa [mul_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun N => CurvedL2Form.norm_equiv_hi (ω - curvedTruncCLM g k N ω)) hlim

/-- Finite-dimensional Fourier–Galerkin `CochainSubcomplex` of `curvedSegment g k`. -/
def curvedGalerkinSubcomplex {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) (N : ℕ) :
    CochainSubcomplex (curvedSegment g k) where
  W₀h := match k with
    | ⟨0, _⟩ => (⊥ : Submodule ℝ FlatZeroSpace)
    | ⟨i + 1, _⟩ => fourierGalerkinSubspace g i N
  W₁h := fourierGalerkinSubspace g k.1 N
  W₂h := fourierGalerkinSubspace g (k.1 + 1) N
  fin₀ := match k with
    | ⟨0, _⟩ => (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ FlatZeroSpace))
    | ⟨i + 1, _⟩ => fourierGalerkinSubspace_finiteDimensional g i N
  fin₁ := fourierGalerkinSubspace_finiteDimensional g k.1 N
  fin₂ := fourierGalerkinSubspace_finiteDimensional g (k.1 + 1) N
  sub₀ := match k with
    | ⟨0, _⟩ => le_top
    | ⟨i + 1, _⟩ => fun ω hω => fourierGalerkinSubspace_mem_curvedDOp g i N ω hω
  sub₁ := fun ω hω => fourierGalerkinSubspace_mem_curvedDOp g k.1 N ω hω
  map₀ := match k with
    | ⟨0, _⟩ => fun _ _ => Submodule.zero_mem _
    | ⟨i + 1, _⟩ => fun ω hω => fourierGalerkinSubspace_maps_d g i N ω hω
  map₁ := fun ω hω => fourierGalerkinSubspace_maps_d g k.1 N ω hω

/-- Uniformly bounded Fourier–Galerkin cochain projection onto `curvedGalerkinSubcomplex g k N`. -/
def curvedGalerkinProj {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) (N : ℕ) :
    BoundedCochainProjection (curvedSegment g k) (curvedGalerkinSubcomplex g k N) :=
  match k with
  | ⟨0, _⟩ =>
    { π₀ := (0 : FlatZeroSpace →L[ℝ] FlatZeroSpace)
      π₁ := curvedTruncCLM g 0 N
      π₂ := curvedTruncCLM g 1 N
      mem₀ := fun _ => (⊥ : Submodule ℝ FlatZeroSpace).zero_mem
      mem₁ := fun ω => curvedTruncCLM_mem g 0 N ω
      mem₂ := fun ω => curvedTruncCLM_mem g 1 N ω
      id₀ := fun x hx => by
        have h0 : x = (0 : FlatZeroSpace) := hx
        exact h0.symm
      id₁ := fun ω hω => curvedTruncCLM_id_on g 0 N ω hω
      id₂ := fun ω hω => curvedTruncCLM_id_on g 1 N ω hω
      comm₀ := fun _ => by
        change (0 : CurvedL2Form g 0) = curvedTruncCLM g 0 N 0
        exact (curvedTruncCLM g 0 N).map_zero.symm
      comm₁ := fun x => CurvedL2Form.ext (WithLp.ofLp_injective 2 (funext fun J => by
        ext m
        change flatDSymbol n 0 m (fun I => ((flatTruncL2CLM n 0 N x.1.ofFlat).ofLp I).coeff m) J =
          ((flatTruncL2CLM n 1 N (flatDOp n 0 ⟨x.1.ofFlat, x.2⟩)).ofLp J).coeff m
        rw [flatTruncL2CLM_coeff, flatDOp_apply_coeff]
        by_cases hm : m ∈ freqBox n N
        · rw [ite_eq_left hm]; simp only [flatTruncL2CLM_coeff, ite_eq_left hm]
        · rw [ite_eq_right hm]
          simp only [flatDSymbol]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∈ J.val
          · rw [dite_eq_left hj, flatTruncL2CLM_coeff, ite_eq_right hm, mul_zero]
          · rw [dite_eq_right hj])) }
  | ⟨i + 1, _⟩ =>
    { π₀ := curvedTruncCLM g i N
      π₁ := curvedTruncCLM g (i + 1) N
      π₂ := curvedTruncCLM g (i + 2) N
      mem₀ := fun ω => curvedTruncCLM_mem g i N ω
      mem₁ := fun ω => curvedTruncCLM_mem g (i + 1) N ω
      mem₂ := fun ω => curvedTruncCLM_mem g (i + 2) N ω
      id₀ := fun ω hω => curvedTruncCLM_id_on g i N ω hω
      id₁ := fun ω hω => curvedTruncCLM_id_on g (i + 1) N ω hω
      id₂ := fun ω hω => curvedTruncCLM_id_on g (i + 2) N ω hω
      comm₀ := fun x => CurvedL2Form.ext (WithLp.ofLp_injective 2 (funext fun J => by
        ext m
        change flatDSymbol n i m (fun I => ((flatTruncL2CLM n i N x.1.ofFlat).ofLp I).coeff m) J =
          ((flatTruncL2CLM n (i + 1) N (flatDOp n i ⟨x.1.ofFlat, x.2⟩)).ofLp J).coeff m
        rw [flatTruncL2CLM_coeff, flatDOp_apply_coeff]
        by_cases hm : m ∈ freqBox n N
        · rw [ite_eq_left hm]; simp only [flatTruncL2CLM_coeff, ite_eq_left hm]
        · rw [ite_eq_right hm]
          simp only [flatDSymbol]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∈ J.val
          · rw [dite_eq_left hj, flatTruncL2CLM_coeff, ite_eq_right hm, mul_zero]
          · rw [dite_eq_right hj]))
      comm₁ := fun x => CurvedL2Form.ext (WithLp.ofLp_injective 2 (funext fun J => by
        ext m
        change flatDSymbol n (i + 1) m
            (fun I => ((flatTruncL2CLM n (i + 1) N x.1.ofFlat).ofLp I).coeff m) J =
          ((flatTruncL2CLM n (i + 2) N (flatDOp n (i + 1) ⟨x.1.ofFlat, x.2⟩)).ofLp J).coeff m
        rw [flatTruncL2CLM_coeff, flatDOp_apply_coeff]
        by_cases hm : m ∈ freqBox n N
        · rw [ite_eq_left hm]; simp only [flatTruncL2CLM_coeff, ite_eq_left hm]
        · rw [ite_eq_right hm]
          simp only [flatDSymbol]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∈ J.val
          · rw [dite_eq_left hj, flatTruncL2CLM_coeff, ite_eq_right hm, mul_zero]
          · rw [dite_eq_right hj])) }

/-! ### Part 2: Symmetric Galerkin resolvent `Q_N K Q_N` and Theorem 3.3 -/

/-- `g`-orthogonal projection `Q_N : CurvedL2Form g k →L[ℝ] CurvedL2Form g k` onto
`fourierGalerkinSubspace g k N`. -/
def curvedGalerkinOrthProj {n : ℕ} (g : RoughMetric n) (k N : ℕ) :
    CurvedL2Form g k →L[ℝ] CurvedL2Form g k :=
  have := fourierGalerkinSubspace_finiteDimensional g k N
  haveI : CompleteSpace (fourierGalerkinSubspace g k N) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  (fourierGalerkinSubspace g k N).starProjection

/-- Symmetric Galerkin resolvent `K_N = Q_N ∘ (I + Δ_{g,k})⁻¹ ∘ Q_N`. -/
def curvedGalerkinResolvent {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) (N : ℕ) :
    CurvedL2Form g k.1 →L[ℝ] CurvedL2Form g k.1 :=
  (curvedGalerkinOrthProj g k.1 N).comp
    ((HilbertComplexAt.resolvent (curvedSegment g k)).comp (curvedGalerkinOrthProj g k.1 N))

theorem curvedGalerkinOrthProj_isSymmetric {n : ℕ} (g : RoughMetric n) (k N : ℕ) :
    (curvedGalerkinOrthProj g k N).IsSymmetric := fun u v => by
  have := fourierGalerkinSubspace_finiteDimensional g k N
  have : CompleteSpace (fourierGalerkinSubspace g k N) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  let S := fourierGalerkinSubspace g k N
  let Q := S.starProjection
  have h1 : ⟪Q u, v - Q v⟫ = 0 :=
    (Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem u)
      (S.sub_starProjection_mem_orthogonal v))
  have h2 : ⟪u - Q u, Q v⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem v)
      (S.sub_starProjection_mem_orthogonal u)
  rw [inner_sub_right] at h1
  rw [inner_sub_left] at h2
  change ⟪Q u, v⟫ = ⟪u, Q v⟫
  linarith

theorem curvedGalerkinOrthProj_norm_le_one {n : ℕ} (g : RoughMetric n) (k N : ℕ) :
    ‖curvedGalerkinOrthProj g k N‖ ≤ 1 := by
  have := fourierGalerkinSubspace_finiteDimensional g k N
  have : CompleteSpace (fourierGalerkinSubspace g k N) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  let S := fourierGalerkinSubspace g k N
  have horth : ⟪S.starProjection u, u - S.starProjection u⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem u)
      (S.sub_starProjection_mem_orthogonal u)
  have hpyth : ‖u‖ ^ 2 = ‖S.starProjection u‖ ^ 2 + ‖u - S.starProjection u‖ ^ 2 := by
    have := norm_add_sq_real (S.starProjection u) (u - S.starProjection u)
    rw [add_sub_cancel, horth] at this
    linarith
  change ‖S.starProjection u‖ ≤ ‖u‖
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖u - S.starProjection u‖]) (norm_nonneg u)

theorem curvedGalerkinOrthProj_tendsto_self {n : ℕ} (g : RoughMetric n) (k : ℕ)
    (u : CurvedL2Form g k) :
    Tendsto (fun N : ℕ => ‖u - curvedGalerkinOrthProj g k N u‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (curvedTruncCLM_tendsto_self g k u)
  have := fourierGalerkinSubspace_finiteDimensional g k N
  have : CompleteSpace (fourierGalerkinSubspace g k N) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  let S := fourierGalerkinSubspace g k N
  let w := curvedTruncCLM g k N u
  have hw_mem : w ∈ S := curvedTruncCLM_mem g k N u
  have horth : ⟪S.starProjection u - w, u - S.starProjection u⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (S.sub_mem (S.starProjection_apply_mem u) hw_mem)
      (S.sub_starProjection_mem_orthogonal u)
  have hpyth : ‖u - w‖ ^ 2 = ‖u - S.starProjection u‖ ^ 2 + ‖S.starProjection u - w‖ ^ 2 := by
    have := norm_add_sq_real (u - S.starProjection u) (S.starProjection u - w)
    rw [sub_add_sub_cancel, real_inner_comm, horth] at this
    linarith
  change ‖u - S.starProjection u‖ ≤ ‖u - w‖
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖S.starProjection u - w‖]) (norm_nonneg _)

theorem curvedGalerkinResolvent_isSymmetric {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) (N : ℕ) :
    (curvedGalerkinResolvent g k N).IsSymmetric := fun u v => by
  have hQ := curvedGalerkinOrthProj_isSymmetric g k.1 N
  have hK := (curvedSegment g k).resolvent_isSymmetric
  change ⟪curvedGalerkinOrthProj g k.1 N
      (HilbertComplexAt.resolvent (curvedSegment g k) (curvedGalerkinOrthProj g k.1 N u)), v⟫ =
    ⟪u, curvedGalerkinOrthProj g k.1 N
      (HilbertComplexAt.resolvent (curvedSegment g k) (curvedGalerkinOrthProj g k.1 N v))⟫
  calc ⟪curvedGalerkinOrthProj g k.1 N
          (HilbertComplexAt.resolvent (curvedSegment g k) (curvedGalerkinOrthProj g k.1 N u)), v⟫
      = ⟪HilbertComplexAt.resolvent (curvedSegment g k) (curvedGalerkinOrthProj g k.1 N u),
          curvedGalerkinOrthProj g k.1 N v⟫ := hQ _ _
    _ = ⟪curvedGalerkinOrthProj g k.1 N u,
          HilbertComplexAt.resolvent (curvedSegment g k) (curvedGalerkinOrthProj g k.1 N v)⟫ :=
        hK _ _
    _ = ⟪u, curvedGalerkinOrthProj g k.1 N
          (HilbertComplexAt.resolvent (curvedSegment g k) (curvedGalerkinOrthProj g k.1 N v))⟫ :=
        hQ _ _

theorem curvedGalerkinResolvent_norm_tendsto {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    Tendsto (fun N : ℕ =>
      ‖HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k) -
        curvedGalerkinResolvent g.toRoughMetric k N‖) atTop (𝓝 0) := by
  let g0 := g.toRoughMetric
  let K := HilbertComplexAt.resolvent (curvedSegment g0 k)
  let Q : ℕ → CurvedL2Form g0 k.1 →L[ℝ] CurvedL2Form g0 k.1 := curvedGalerkinOrthProj g0 k.1
  let I : CurvedL2Form g0 k.1 →L[ℝ] CurvedL2Form g0 k.1 := ContinuousLinearMap.id ℝ _
  have hK_comp : IsCompactOperator K :=
    (curvedSegment g0 k).resolvent_isCompact (curvedSegment_compact g k)
  have hK_symm : K.IsSymmetric := (curvedSegment g0 k).resolvent_isSymmetric
  have hQ_bdd : ∀ N, ‖I - Q N‖ ≤ 2 := fun N =>
    (norm_sub_le _ _).trans (by
      linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := CurvedL2Form g0 k.1),
        curvedGalerkinOrthProj_norm_le_one g0 k.1 N])
  have h1 : Tendsto (fun N => ‖(I - Q N).comp K‖) atTop (𝓝 0) :=
    norm_comp_tendsto_zero_of_compact hK_comp (by norm_num) hQ_bdd
      (curvedGalerkinOrthProj_tendsto_self g0 k.1)
  have h2 : ∀ N, ‖K.comp (I - Q N)‖ = ‖(I - Q N).comp K‖ := fun N => by
    have hadj : (I - Q N).comp K = (K.comp (I - Q N)).adjoint := by
      refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪(I - Q N) (K u), v⟫ = ⟪u, K ((I - Q N) v)⟫
      rw [sub_apply, sub_apply, map_sub, inner_sub_left, inner_sub_right,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
        show ⟪K u, v⟫ = ⟪u, K v⟫ from hK_symm u v,
        show ⟪Q N (K u), v⟫ = ⟪K u, Q N v⟫ from
          curvedGalerkinOrthProj_isSymmetric g0 k.1 N (K u) v,
        show ⟪K u, Q N v⟫ = ⟪u, K (Q N v)⟫ from hK_symm u (Q N v)]
    rw [hadj, LinearIsometryEquiv.norm_map]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (by simpa [add_zero] using h1.const_mul 2)
  have hsplit : K - curvedGalerkinResolvent g0 k N =
      (I - Q N).comp K + (Q N).comp (K.comp (I - Q N)) := by
    ext u : 1
    change K u - Q N (K (Q N u)) = (K u - Q N (K u)) + Q N (K (u - Q N u))
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  calc ‖(I - Q N).comp K + (Q N).comp (K.comp (I - Q N))‖
      ≤ ‖(I - Q N).comp K‖ + ‖(Q N).comp (K.comp (I - Q N))‖ := norm_add_le _ _
    _ ≤ ‖(I - Q N).comp K‖ + ‖Q N‖ * ‖K.comp (I - Q N)‖ :=
        add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ‖(I - Q N).comp K‖ + 1 * ‖(I - Q N).comp K‖ := by
        rw [h2 N]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (curvedGalerkinOrthProj_norm_le_one g0 k.1 N)
            (norm_nonneg _))
    _ = 2 * ‖(I - Q N).comp K‖ := by ring

/-- Compactness of the incoming quotient graph embedding `kerOrthDom (curvedSegment g0 k) ↪ W₀`. -/
theorem curvedSegment_kerOrthDom_compact {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    IsCompactOperator (fun x : kerOrthDom (curvedSegment g.toRoughMetric k) => x.1.val) := by
  let g0 := g.toRoughMetric
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    have : Subsingleton (curvedDegPred g0 ⟨0, hkv⟩) := by
      change Subsingleton FlatZeroSpace; infer_instance
    change IsCompactOperator (fun x : kerOrthDom (curvedSegment g0 ⟨0, hkv⟩) =>
      (x.1.val : FlatZeroSpace))
    have hzero : (fun x : kerOrthDom (curvedSegment g0 ⟨0, hkv⟩) =>
        (x.1.val : FlatZeroSpace)) = 0 := funext fun _ => Subsingleton.elim _ _
    rw [hzero]
    exact isCompactOperator_zero
  | succ i =>
    let C := curvedSegment g0 ⟨i + 1, hkv⟩
    let Cprev := curvedSegment g0 ⟨i, by omega⟩
    obtain ⟨hc0p, h1p⟩ := curvedSegment_closed_ranges g0 ⟨i, by omega⟩
    have hcomp_adj : ∀ y : Cprev.d₁†.domain,
        ∃ hy : Cprev.d₁† y ∈ Cprev.d₀†.domain, Cprev.d₀† ⟨Cprev.d₁† y, hy⟩ = 0 := fun y => by
      have hfa : ∀ z : Cprev.d₀.domain, ⟪(0 : curvedDegPred g0 ⟨i, by omega⟩), z.1⟫ =
          ⟪Cprev.d₁† y, Cprev.d₀ z⟫ := fun z => by
        rw [inner_zero_left]
        have hf := LinearPMap.adjoint_isFormalAdjoint Cprev.d₁_dense y
          ⟨Cprev.d₀ z, (Cprev.comp_zero z).1⟩
        rw [(Cprev.comp_zero z).2, inner_zero_right] at hf
        exact hf.symm
      have hm := LinearPMap.mem_adjoint_domain_of_exists (Cprev.d₁† y) ⟨0, hfa⟩
      exact ⟨hm, LinearPMap.adjoint_apply_eq Cprev.d₀_dense ⟨Cprev.d₁† y, hm⟩ hfa⟩
    have hdom_mem : ∀ (v : CurvedL2Form g0 i), v ∈ (kerSub Cprev.d₁)ᗮ →
        ∃ h0 : v ∈ Cprev.d₀†.domain, Cprev.d₀† ⟨v, h0⟩ = 0 := fun v hthis => by
      have hcl1 := (Cprev.thm_closed_range_hodge hc0p h1p).1
      have heq_s : (kerSub Cprev.d₁)ᗮ = Cprev.im₁Star := by
        have hadj := adjoint_adjoint_eq Cprev.d₁_dense Cprev.d₁_closed
        have h := rangeSub_orthogonal_eq_kerSub_adjoint
          (adjoint_dense Cprev.d₁_dense Cprev.d₁_closed)
        rw [hadj] at h
        rw [← h, Submodule.orthogonal_orthogonal_eq_closure]
        exact hcl1.submodule_topologicalClosure_eq
      rw [heq_s] at hthis
      rcases mem_rangeSub_iff.mp hthis with ⟨y, hy⟩
      rcases hcomp_adj y with ⟨hm, hz⟩
      have hm' : v ∈ Cprev.d₀†.domain := hy ▸ hm
      refine ⟨hm', ?_⟩
      have hsub : (⟨v, hm'⟩ : Cprev.d₀†.domain) = ⟨Cprev.d₁† y, hm⟩ := Subtype.ext hy.symm
      rw [hsub, hz]
    let lift : kerOrthDom C →L[ℝ] Cprev.DomBoth :=
      LinearMap.mkContinuous
        { toFun := fun x => ⟨x.1.val, x.1.mem, (hdom_mem x.1.val x.2).1⟩
          map_add' := fun _ _ => HilbertComplexAt.DomBoth.ext rfl
          map_smul' := fun _ _ => HilbertComplexAt.DomBoth.ext rfl }
        1 fun x => by
          rw [one_mul]
          refine le_of_sq_le_sq ?_ (norm_nonneg x)
          have h1 := HilbertComplexAt.DomBoth.norm_sq_def
            (⟨x.1.val, x.1.mem, (hdom_mem x.1.val x.2).1⟩ : Cprev.DomBoth)
          have hd0 : (⟨x.1.val, x.1.mem, (hdom_mem x.1.val x.2).1⟩ : Cprev.DomBoth).d₀StarApp =
              0 := (hdom_mem x.1.val x.2).2
          have hd1 : (⟨x.1.val, x.1.mem, (hdom_mem x.1.val x.2).1⟩ : Cprev.DomBoth).d₁App =
              x.1.apply := rfl
          have hval : (⟨x.1.val, x.1.mem, (hdom_mem x.1.val x.2).1⟩ : Cprev.DomBoth).val =
              x.1.val := rfl
          rw [hd0, hd1, hval, norm_zero, zero_pow (by norm_num), add_zero] at h1
          have h2 : ‖x‖ ^ 2 = ‖x.1.val‖ ^ 2 + ‖x.1.apply‖ ^ 2 := GraphSpace.norm_sq_def x.1
          change ‖(⟨x.1.val, x.1.mem, (hdom_mem x.1.val x.2).1⟩ : Cprev.DomBoth)‖ ^ 2 ≤ ‖x‖ ^ 2
          rw [h1, h2]
          exact le_of_eq (by
            have hn : @Norm.norm (CurvedL2Form g0 i) _ x.1.val =
                @Norm.norm (curvedDegPred g0 ⟨i + 1, hkv⟩) _ x.1.val := rfl
            rw [hn])
    exact (curvedSegment_compact g ⟨i, by omega⟩).comp_clm lift

/-- Genuine discrete mixed Hodge–Laplace solution operator `T_{g,k,N}` on
`curvedGalerkinSubcomplex g.toRoughMetric k N`. -/
def curvedGalerkinMixedOp {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) (N : ℕ) :
    CurvedL2Form g k.1 →L[ℝ] CurvedL2Form g k.1 :=
  discreteMixedSolutionOp (curvedGalerkinSubcomplex g k N)

/-- Uniform operator-norm bound and strong convergence for `curvedGalerkinProj`. -/
private theorem curvedGalerkinProj_uniform_bound {n : ℕ} (g : LipschitzMetric n)
    (k : Fin (n + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ N, ‖(curvedGalerkinProj g.toRoughMetric k N).π₀‖ ≤ M) ∧
      (∀ N, ‖(curvedGalerkinProj g.toRoughMetric k N).π₁‖ ≤ M) ∧
      (∀ x,
        Tendsto (fun N => ‖x - (curvedGalerkinProj g.toRoughMetric k N).π₀ x‖) atTop (𝓝 0)) ∧
      (∀ y,
        Tendsto (fun N => ‖y - (curvedGalerkinProj g.toRoughMetric k N).π₁ y‖) atTop (𝓝 0)) ∧
      (∀ z,
        Tendsto (fun N => ‖z - (curvedGalerkinProj g.toRoughMetric k N).π₂ z‖) atTop (𝓝 0)) := by
  let g0 := g.toRoughMetric
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    have : Subsingleton (curvedDegPred g0 ⟨0, hkv⟩) := by
      change Subsingleton FlatZeroSpace; infer_instance
    refine ⟨Real.sqrt (metricHi g.c₀ g.C₀ n 0) / Real.sqrt (metricLo g.c₀ g.C₀ n 0),
      by positivity,
      fun _ => by
        change ‖(0 : FlatZeroSpace →L[ℝ] FlatZeroSpace)‖ ≤ _
        rw [norm_zero]; positivity,
      fun N => curvedTruncCLM_norm_le g0 0 N,
      fun x => by
        have hx0 : x = 0 := Subsingleton.elim x 0
        subst hx0
        have hz : (fun N => ‖(0 : curvedDegPred g0 ⟨0, hkv⟩) -
            (curvedGalerkinProj g0 ⟨0, hkv⟩ N).π₀ 0‖) = fun _ => 0 :=
          funext fun N => by rw [map_zero, sub_self, norm_zero]
        rw [hz]; exact tendsto_const_nhds,
      fun y => curvedTruncCLM_tendsto_self g0 0 y,
      fun z => curvedTruncCLM_tendsto_self g0 1 z⟩
  | succ i =>
    let M := max
        (Real.sqrt (metricHi g.c₀ g.C₀ n (i + 1)) / Real.sqrt (metricLo g.c₀ g.C₀ n (i + 1)))
        (Real.sqrt (metricHi g.c₀ g.C₀ n i) / Real.sqrt (metricLo g.c₀ g.C₀ n i))
    have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    have hπ0 : ∀ N, ‖(curvedGalerkinProj g0 ⟨i + 1, hkv⟩ N).π₀‖ ≤ M := fun N =>
      (curvedTruncCLM_norm_le g0 i N).trans (le_max_right _ _)
    have hπ1 : ∀ N, ‖(curvedGalerkinProj g0 ⟨i + 1, hkv⟩ N).π₁‖ ≤ M := fun N =>
      (curvedTruncCLM_norm_le g0 (i + 1) N).trans (le_max_left _ _)
    exact ⟨M, hM0, hπ0, hπ1,
      fun x => curvedTruncCLM_tendsto_self g0 i x,
      fun y => curvedTruncCLM_tendsto_self g0 (i + 1) y,
      fun z => curvedTruncCLM_tendsto_self g0 (i + 2) z⟩

/-- Operator-norm convergence of the genuine discrete mixed solution operator:
`‖T_{g,k} - T_{g,k,N}‖ → 0`. -/
theorem curvedGalerkinMixedOp_norm_tendsto {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    let g0 := g.toRoughMetric
    let hc := curvedSegment_closed_ranges g0 k
    Tendsto (fun N => ‖mixedSolutionOp (curvedSegment g0 k) hc.1 hc.2 -
      curvedGalerkinMixedOp g0 k N‖) atTop (𝓝 0) := by
  intro g0 hc
  obtain ⟨M, hM, hM0, hM1, hpt0, hpt1, hpt2⟩ := curvedGalerkinProj_uniform_bound g k
  exact tendsto_discreteMixedSolutionOp_norm hc.1 hc.2 (curvedSegment_compact g k)
    (curvedSegment_kerOrthDom_compact g k) (curvedGalerkinProj g0 k)
    hM hM0 hM1 hpt0 hpt1 hpt2

/-- Abstract two-sided spectral completeness from operator-norm convergence of symmetric
operators vanishing on orthogonal complements of finite-dimensional invariant subspaces. -/
private theorem exists_ev_approx_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H) (Tseq : ℕ → H →L[ℝ] H)
    (hconv : Tendsto (fun N => ‖T - Tseq N‖) atTop (𝓝 0))
    (hsym : ∀ N, (Tseq N).IsSymmetric)
    (V : ℕ → Submodule ℝ H) [∀ N, FiniteDimensional ℝ (V N)]
    (hinv : ∀ N v, v ∈ V N → Tseq N v ∈ V N)
    (hzero : ∀ N v, v ∈ (V N)ᗮ → Tseq N v = 0)
    (μ : ℝ) (hμ : μ ≠ 0) (heig : Module.End.HasEigenvalue T.toLinearMap μ) :
    ∀ᶠ N in atTop, ∃ μN : ℝ,
      Module.End.HasEigenvalue (Tseq N).toLinearMap μN ∧ |μ - μN| ≤ ‖T - Tseq N‖ := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hconv (|μ| / 2) (half_pos (abs_pos.mpr hμ))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
  have hlt : ‖T - Tseq N‖ < |μ| / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₀ N hN
  have hlt' : ‖T - Tseq N‖ < |μ| := by linarith [abs_pos.mpr hμ]
  exact exists_eigenvalue_near_of_symmetric_approx (hsym N) (hinv N) (hzero N) heig hlt'

/-- Two-sided spectral completeness for `curvedGalerkinMixedOp`. -/
private theorem curvedGalerkinMixedOp_eigenvalue_approx {n : ℕ} (g : LipschitzMetric n)
    (k : Fin (n + 1)) :
    let g0 := g.toRoughMetric
    let hc := curvedSegment_closed_ranges g0 k
    let T := mixedSolutionOp (curvedSegment g0 k) hc.1 hc.2
    let Tseq := curvedGalerkinMixedOp g0 k
    ∀ μ : ℝ, μ ≠ 0 → Module.End.HasEigenvalue T.toLinearMap μ →
      ∀ᶠ N in atTop, ∃ μN : ℝ,
        Module.End.HasEigenvalue (Tseq N).toLinearMap μN ∧ |μ - μN| ≤ ‖T - Tseq N‖ :=
  fun μ hμ heig =>
    exists_ev_approx_of_tendsto
      (mixedSolutionOp (curvedSegment g.toRoughMetric k)
        (curvedSegment_closed_ranges g.toRoughMetric k).1
        (curvedSegment_closed_ranges g.toRoughMetric k).2)
      (curvedGalerkinMixedOp g.toRoughMetric k)
      (curvedGalerkinMixedOp_norm_tendsto g k)
      (fun N => discreteMixedSolutionOp_isSymmetric (curvedGalerkinSubcomplex g.toRoughMetric k N))
      (fun N => (curvedGalerkinSubcomplex g.toRoughMetric k N).W₁h)
      (fun N v _ => discreteMixedSolutionOp_mem (curvedGalerkinSubcomplex g.toRoughMetric k N) v)
      (fun N _ hv => discreteMixedSolutionOp_eq_zero_of_orth
        (curvedGalerkinSubcomplex g.toRoughMetric k N) hv)
      μ hμ heig

/-- Discrete Poincaré–Friedrichs stability, exact Betti recovery, and spurious-free
eigenvalue convergence. -/
private theorem curvedGalerkin_feec_core {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    let g0 := g.toRoughMetric
    let K := HilbertComplexAt.resolvent (curvedSegment g0 k)
    let S := curvedGalerkinSubcomplex g0 k
    let Kseq := curvedGalerkinResolvent g0 k
    (∃ cP : ℝ, 0 < cP ∧ ∀ N (u : (S N).W₁h), u ∈ (S N).toComplex.harmonicᗮ →
      ‖u‖ ≤ cP * (‖(S N).d₁CLM u‖ + ‖(S N).d₀CLM.adjoint u‖)) ∧
    (∃ N₀ : ℕ, ∀ N ≥ N₀, Module.finrank ℝ (S N).toComplex.harmonic = n.choose k.1) ∧
    (∀ (μseq : ℕ → ℝ) (μ : ℝ), μ ≠ 0 →
      (∀ N, Module.End.HasEigenvalue (Kseq N).toLinearMap (μseq N)) →
      Tendsto μseq atTop (𝓝 μ) →
      Module.End.HasEigenvalue K.toLinearMap μ) := by
  intro g0 K S Kseq
  have hcomp := curvedSegment_compact g k
  have h01b := (curvedSegment g0 k).thm_compactness_fredholm_resolvent hcomp
  have hK_comp : IsCompactOperator K := (curvedSegment g0 k).resolvent_isCompact hcomp
  obtain ⟨M, hM, hM0, hM1, _, hpt1, _⟩ := curvedGalerkinProj_uniform_bound g k
  have hfeec := thm_feec_convergence_and_spectral h01b.2.1 h01b.2.2.1 h01b.1
    hK_comp (curvedGalerkinProj g0 k) hM hM0 hM1 hpt1 (curvedGalerkinResolvent_norm_tendsto g k)
  obtain ⟨N₀, hN₀⟩ := hfeec.2.1
  exact ⟨hfeec.1, ⟨N₀, fun N hN => (hN₀ N hN).trans (finrank_curvedHarmonic g0 k)⟩, hfeec.2.2⟩

/-- **Theorem 3.3 (Curved FEEC via Fourier–Galerkin Subcomplexes)**:
For every uniformly elliptic `ℤⁿ`-periodic Lipschitz Riemannian metric `g` and every degree `k`,
the Fourier–Galerkin subcomplexes `curvedGalerkinSubcomplex g.toRoughMetric k N`, symmetric
Galerkin resolvents `curvedGalerkinResolvent g.toRoughMetric k N`, and genuine discrete mixed
solution operators `curvedGalerkinMixedOp g.toRoughMetric k N` satisfy:

1. **Uniform discrete Poincaré–Friedrichs stability** independent of `N`;
2. **Eventual exact Betti-number recovery**: `∃ N₀, ∀ N ≥ N₀, dim H^k_{g,N} = n.choose k`;
3. **Spurious-free eigenvalue convergence**: every nonzero limit `μ ≠ 0` of eigenvalues `μ_N` of
   `curvedGalerkinResolvent g.toRoughMetric k N` is an eigenvalue of `(I + Δ_{g,k})⁻¹`;
4. **Operator-norm convergence** `‖(I + Δ_{g,k})⁻¹ - K_N‖ → 0` and symmetry of `K_N`;
5. **Genuine discrete mixed operator convergence & two-sided spectral completeness**:
   `‖T_{g,k} - T_{g,k,N}‖ → 0`, symmetry of `T_{g,k,N}`, and every nonzero eigenvalue `μ` of
   `T_{g,k}` is approximated within `‖T_{g,k} - T_{g,k,N}‖` by a discrete eigenvalue `μ_N`. -/
theorem thm_curved_feec_fourier_galerkin {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    let g0 := g.toRoughMetric
    let hc := curvedSegment_closed_ranges g0 k
    let K := HilbertComplexAt.resolvent (curvedSegment g0 k)
    let T := mixedSolutionOp (curvedSegment g0 k) hc.1 hc.2
    let S := curvedGalerkinSubcomplex g0 k
    let Kseq := curvedGalerkinResolvent g0 k
    let Tseq := curvedGalerkinMixedOp g0 k
    (∀ N, (Kseq N).IsSymmetric) ∧
    Tendsto (fun N => ‖K - Kseq N‖) atTop (𝓝 0) ∧
    (∃ cP : ℝ, 0 < cP ∧ ∀ N (u : (S N).W₁h), u ∈ (S N).toComplex.harmonicᗮ →
      ‖u‖ ≤ cP * (‖(S N).d₁CLM u‖ + ‖(S N).d₀CLM.adjoint u‖)) ∧
    (∃ N₀ : ℕ, ∀ N ≥ N₀, Module.finrank ℝ (S N).toComplex.harmonic = n.choose k.1) ∧
    (∀ (μseq : ℕ → ℝ) (μ : ℝ), μ ≠ 0 →
      (∀ N, Module.End.HasEigenvalue (Kseq N).toLinearMap (μseq N)) →
      Tendsto μseq atTop (𝓝 μ) →
      Module.End.HasEigenvalue K.toLinearMap μ) ∧
    (∀ N, (Tseq N).IsSymmetric) ∧
    Tendsto (fun N => ‖T - Tseq N‖) atTop (𝓝 0) ∧
    (∀ μ : ℝ, μ ≠ 0 → Module.End.HasEigenvalue T.toLinearMap μ →
      ∀ᶠ N in atTop, ∃ μN : ℝ,
        Module.End.HasEigenvalue (Tseq N).toLinearMap μN ∧ |μ - μN| ≤ ‖T - Tseq N‖) := by
  intro g0 hc K T S Kseq Tseq
  dsimp only [g0, hc, K, T, S, Kseq, Tseq]
  exact ⟨curvedGalerkinResolvent_isSymmetric g.toRoughMetric k,
    curvedGalerkinResolvent_norm_tendsto g k,
    (curvedGalerkin_feec_core g k).1,
    (curvedGalerkin_feec_core g k).2.1,
    (curvedGalerkin_feec_core g k).2.2,
    fun N => discreteMixedSolutionOp_isSymmetric (curvedGalerkinSubcomplex g.toRoughMetric k N),
    curvedGalerkinMixedOp_norm_tendsto g k,
    curvedGalerkinMixedOp_eigenvalue_approx g k⟩

end BotgeAnalysis2Lean.Curved
