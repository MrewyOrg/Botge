/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Schatten Ideals: Hilbert–Schmidt (`𝔖₂`) and Trace-Class (`𝔖₁`) Operators

Formalizes the two-sided `⋆`-ideals of Hilbert–Schmidt and trace-class operators on arbitrary
complex Hilbert spaces `H₁, H₂, H : Type u`:

* `IsHilbertSchmidt`, `hsNorm`, `hsInner`: basis-independent Hilbert–Schmidt norm and inner
  product via Parseval and Tonelli (`tsum_comm`).
* `hsNorm_adjoint`, `hsNorm_comp_left_le`, `hsNorm_comp_right_le`, `hsNorm_add_le`,
  `norm_hsInner_le`, `norm_le_hsNorm`, `IsHilbertSchmidt.isCompactOperator`.
* `rankOneCLM`: rank-one operator `v ↦ ⟪y, v⟫ • x` in `𝔖₂` and `𝔖₁`.
* `IsTraceClass`, `opTrace`, `traceNorm`: trace-class operators factored as products of two
  Hilbert–Schmidt operators, basis-independent trace, linearity, `‖opTrace T‖ ≤ traceNorm T`,
  `traceNorm` ideal inequalities, and cyclicity `opTrace (S ∘L T) = opTrace (T ∘L S)`.
* `diagOp`: diagonal `ℓ¹` operators on any Hilbert basis (`IsTraceClass`, exact trace `∑' i, c i`).
* `sum_norm_sq_le_hsNorm_sq`: finite orthonormal lower bound for Birman–Schwinger.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open Filter Complex Real ContinuousLinearMap

namespace BotgeQuantum2Lean.SpectralAsymptotics

universe u

variable {H H₁ H₂ H₃ K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-! ### Parseval helpers and canonical Hilbert basis -/

/-- Canonical index set for the chosen Hilbert basis of `H`. -/
abbrev basisIdx (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Type u :=
  ↥(exists_hilbertBasis ℂ H).choose

/-- Chosen Hilbert basis of `H`. -/
def chosenBasis (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    HilbertBasis (basisIdx H) ℂ H :=
  (exists_hilbertBasis ℂ H).choose_spec.choose

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hne : ∑' i, ENNReal.ofReal (f i) ≠ ⊤) : Summable f := by
  have hs : Summable (fun i => (ENNReal.ofReal (f i)).toReal) :=
    ENNReal.summable_toReal hne
  exact hs.congr fun i => ENNReal.toReal_ofReal (hf i)

private lemma enorm_sq_eq_ofReal_sq {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma enorm_star_complex (z : ℂ) : ‖star z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_star]

private lemma inner_basis_self {ι : Type*} (b : HilbertBasis ι ℂ H) (i : ι) :
    ⟪b i, b i⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num

/-- Parseval identity in `ℝ` for any Hilbert basis. -/
theorem hilbertBasis_hasSum_norm_sq {ι : Type*}
    (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  have hre : HasSum (fun i => (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re) (⟪x, x⟫_ℂ).re :=
    Complex.hasSum_re h
  have hfun : (fun i => (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re) = fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    ext i
    rw [← inner_conj_symm (b i) x, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
      norm_conj]
  have hval : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) x
  rwa [hfun, hval] at hre

/-- Parseval identity in `ℝ≥0∞` for any Hilbert basis. -/
theorem hilbertBasis_tsum_ennreal_norm_sq {ι : Type*}
    (b : HilbertBasis ι ℂ H) (x : H) :
    ∑' i, ‖⟪b i, x⟫_ℂ‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have h := hilbertBasis_hasSum_norm_sq b x
  simp_rw [enorm_sq_eq_ofReal_sq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable, h.tsum_eq]

/-- Rank-one bounded linear operator `v ↦ ⟪y, v⟫ • x` from `H₁` to `H₂`. -/
def rankOneCLM (x : H₂) (y : H₁) : H₁ →L[ℂ] H₂ :=
  (innerSL ℂ y).smulRight x

@[simp]
theorem rankOneCLM_apply (x : H₂) (y : H₁) (v : H₁) :
    rankOneCLM x y v = ⟪y, v⟫_ℂ • x := rfl

@[simp]
theorem rankOneCLM_adjoint [CompleteSpace H₁] [CompleteSpace H₂] (x : H₂) (y : H₁) :
    (rankOneCLM x y).adjoint = rankOneCLM y x := by
  ext v : 1; refine ext_inner_left ℂ fun u => ?_
  rw [adjoint_inner_right, rankOneCLM_apply, rankOneCLM_apply, inner_smul_right,
    inner_smul_left, inner_conj_symm, mul_comm]

theorem norm_rankOneCLM (x : H₂) (y : H₁) : ‖rankOneCLM x y‖ = ‖x‖ * ‖y‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (by positivity) fun v => ?_
    rw [rankOneCLM_apply, norm_smul]
    calc ‖⟪y, v⟫_ℂ‖ * ‖x‖ ≤ (‖y‖ * ‖v‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖x‖ * ‖y‖ * ‖v‖ := by ring
  · by_cases hy : y = 0
    · subst hy; simp
    · have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have h := le_opNorm (rankOneCLM x y) y
      rw [rankOneCLM_apply, inner_self_eq_norm_sq_to_K, norm_smul, norm_pow,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y)] at h
      have h2 : ‖x‖ * ‖y‖ * ‖y‖ ≤ ‖rankOneCLM x y‖ * ‖y‖ := by linarith
      exact le_of_mul_le_mul_right h2 hyp

theorem isCompactOperator_rankOneCLM (x : H₂) (y : H₁) :
    IsCompactOperator (rankOneCLM x y) := by
  refine ⟨(fun c : ℂ => c • x) '' Metric.closedBall (0 : ℂ) ‖y‖,
    (isCompact_closedBall (0 : ℂ) ‖y‖).image (continuous_id.smul continuous_const), ?_⟩
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : H₁) zero_lt_one) fun v hv => ?_
  refine ⟨⟪y, v⟫_ℂ, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
  calc ‖⟪y, v⟫_ℂ‖ ≤ ‖y‖ * ‖v‖ := norm_inner_le_norm y v
    _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg y)
    _ = ‖y‖ := mul_one _

/-! ### Hilbert–Schmidt operators `𝔖₂(H₁, H₂)` -/

/-- A bounded operator `T : H₁ →L[ℂ] H₂` is **Hilbert–Schmidt** if `∑_i ‖T e_i‖² < ∞` for some
Hilbert basis `{e_i}` of `H₁`. -/
def IsHilbertSchmidt (T : H₁ →L[ℂ] H₂) : Prop :=
  ∃ (ι : Type u) (b : HilbertBasis ι ℂ H₁), Summable (fun i => ‖T (b i)‖ ^ 2)

/-- Hilbert–Schmidt **Tonelli identity** in `ℝ≥0∞`: `∑_i ‖T e_i‖ₑ² = ∑_j ‖T* f_j‖ₑ²`. -/
theorem tsum_ennreal_norm_sq_eq_adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (T : H₁ →L[ℂ] H₂) :
    ∑' i, ‖T (b₁ i)‖ₑ ^ 2 = ∑' j, ‖T.adjoint (b₂ j)‖ₑ ^ 2 := by
  calc ∑' i, ‖T (b₁ i)‖ₑ ^ 2
      = ∑' i, ∑' j, ‖⟪b₂ j, T (b₁ i)⟫_ℂ‖ₑ ^ 2 :=
        tsum_congr fun i => (hilbertBasis_tsum_ennreal_norm_sq b₂ _).symm
    _ = ∑' j, ∑' i, ‖⟪b₂ j, T (b₁ i)⟫_ℂ‖ₑ ^ 2 := tsum_comm
    _ = ∑' j, ∑' i, ‖⟪b₁ i, T.adjoint (b₂ j)⟫_ℂ‖ₑ ^ 2 := by
        refine tsum_congr fun j => tsum_congr fun i => ?_
        rw [← adjoint_inner_left, ← inner_conj_symm (T.adjoint (b₂ j)) (b₁ i),
          show starRingEnd ℂ _ = star _ from rfl, enorm_star_complex]
    _ = ∑' j, ‖T.adjoint (b₂ j)‖ₑ ^ 2 :=
        tsum_congr fun j => hilbertBasis_tsum_ennreal_norm_sq b₁ _

/-- Basis independence of `∑_i ‖T e_i‖ₑ²` in `ℝ≥0∞`. -/
theorem tsum_ennreal_norm_sq_indep [CompleteSpace H₁] [CompleteSpace H₂]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₁)
    (T : H₁ →L[ℂ] H₂) :
    ∑' i, ‖T (b₁ i)‖ₑ ^ 2 = ∑' j, ‖T (b₂ j)‖ₑ ^ 2 := by
  rw [tsum_ennreal_norm_sq_eq_adjoint b₁ (chosenBasis H₂) T,
    tsum_ennreal_norm_sq_eq_adjoint b₂ (chosenBasis H₂) T]

theorem IsHilbertSchmidt.summable_basis [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T)
    {ι : Type*} (b : HilbertBasis ι ℂ H₁) : Summable (fun i => ‖T (b i)‖ ^ 2) := by
  obtain ⟨ι₀, b₀, hs⟩ := hT
  have heq := tsum_ennreal_norm_sq_indep b b₀ T
  refine summable_of_tsum_ofReal_ne_top (fun _ => sq_nonneg _) ?_
  simp_rw [← enorm_sq_eq_ofReal_sq]
  rw [heq]
  simp_rw [enorm_sq_eq_ofReal_sq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]
  exact ENNReal.ofReal_ne_top

theorem IsHilbertSchmidt.tsum_norm_sq_indep [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T)
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₁) :
    ∑' i, ‖T (b₁ i)‖ ^ 2 = ∑' j, ‖T (b₂ j)‖ ^ 2 := by
  have he := tsum_ennreal_norm_sq_indep b₁ b₂ T
  have hconv₁ : ∑' i, ‖T (b₁ i)‖ₑ ^ 2 = ENNReal.ofReal (∑' i, ‖T (b₁ i)‖ ^ 2) := by
    simp_rw [enorm_sq_eq_ofReal_sq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hT.summable_basis b₁)]
  have hconv₂ : ∑' j, ‖T (b₂ j)‖ₑ ^ 2 = ENNReal.ofReal (∑' j, ‖T (b₂ j)‖ ^ 2) := by
    simp_rw [enorm_sq_eq_ofReal_sq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hT.summable_basis b₂)]
  rw [hconv₁, hconv₂] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (tsum_nonneg fun _ => sq_nonneg _)).mp he

/-- Hilbert–Schmidt norm `‖T‖₂ = (∑_i ‖T e_i‖²)^{1/2}`. -/
def hsNorm [CompleteSpace H₁] (T : H₁ →L[ℂ] H₂) : ℝ :=
  Real.sqrt (∑' i, ‖T (chosenBasis H₁ i)‖ ^ 2)

/-- Hilbert–Schmidt inner product `⟪A, B⟫₂ = ∑_i ⟪A e_i, B e_i⟫` (conjugate-linear in `A`). -/
def hsInner [CompleteSpace H₁] (A B : H₁ →L[ℂ] H₂) : ℂ :=
  ∑' i, ⟪A (chosenBasis H₁ i), B (chosenBasis H₁ i)⟫_ℂ

theorem hsNorm_nonneg [CompleteSpace H₁] (T : H₁ →L[ℂ] H₂) : 0 ≤ hsNorm T :=
  Real.sqrt_nonneg _

theorem hsNorm_sq [CompleteSpace H₁] (T : H₁ →L[ℂ] H₂) :
    hsNorm T ^ 2 = ∑' i, ‖T (chosenBasis H₁ i)‖ ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

theorem hsNorm_sq_eq_tsum [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) {ι : Type*} (b : HilbertBasis ι ℂ H₁) :
    hsNorm T ^ 2 = ∑' i, ‖T (b i)‖ ^ 2 := by
  rw [hsNorm_sq]; exact hT.tsum_norm_sq_indep (chosenBasis H₁) b

theorem hsNorm_eq_sqrt_tsum [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) {ι : Type*} (b : HilbertBasis ι ℂ H₁) :
    hsNorm T = Real.sqrt (∑' i, ‖T (b i)‖ ^ 2) := by
  rw [← hsNorm_sq_eq_tsum hT b, Real.sqrt_sq (hsNorm_nonneg T)]

theorem isHilbertSchmidt_of_summable {ι : Type u}
    (b : HilbertBasis ι ℂ H₁) {T : H₁ →L[ℂ] H₂}
    (hs : Summable (fun i => ‖T (b i)‖ ^ 2)) :
    IsHilbertSchmidt T := ⟨ι, b, hs⟩

theorem IsHilbertSchmidt.adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) : IsHilbertSchmidt T.adjoint := by
  have h1 := hT.summable_basis (chosenBasis H₁)
  have he := tsum_ennreal_norm_sq_eq_adjoint (chosenBasis H₁) (chosenBasis H₂) T
  refine ⟨basisIdx H₂, chosenBasis H₂,
    summable_of_tsum_ofReal_ne_top (fun _ => sq_nonneg _) ?_⟩
  simp_rw [← enorm_sq_eq_ofReal_sq]
  rw [← he]
  simp_rw [enorm_sq_eq_ofReal_sq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h1]
  exact ENNReal.ofReal_ne_top

theorem hsNorm_adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) : hsNorm T.adjoint = hsNorm T := by
  have hsq : hsNorm T.adjoint ^ 2 = hsNorm T ^ 2 := by
    rw [hsNorm_sq, hsNorm_sq]
    have he := (tsum_ennreal_norm_sq_eq_adjoint (chosenBasis H₁) (chosenBasis H₂) T).symm
    have hL : ∑' j, ‖T.adjoint (chosenBasis H₂ j)‖ₑ ^ 2 =
        ENNReal.ofReal (∑' j, ‖T.adjoint (chosenBasis H₂ j)‖ ^ 2) := by
      simp_rw [enorm_sq_eq_ofReal_sq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        (hT.adjoint.summable_basis (chosenBasis H₂))]
    have hR : ∑' i, ‖T (chosenBasis H₁ i)‖ₑ ^ 2 =
        ENNReal.ofReal (∑' i, ‖T (chosenBasis H₁ i)‖ ^ 2) := by
      simp_rw [enorm_sq_eq_ofReal_sq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        (hT.summable_basis (chosenBasis H₁))]
    rw [hL, hR] at he
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
      (tsum_nonneg fun _ => sq_nonneg _)).mp he
  nlinarith [hsNorm_nonneg T.adjoint, hsNorm_nonneg T]

/-- Every finite orthonormal family `{u_j}` satisfies `∑_j ‖T u_j‖² ≤ ‖T‖₂²`. -/
theorem sum_norm_sq_le_hsNorm_sq [CompleteSpace H₁] [CompleteSpace H₂]
    {N : ℕ} {u : Fin N → H₁} (hu : Orthonormal ℂ u)
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    ∑ j : Fin N, ‖T (u j)‖ ^ 2 ≤ hsNorm T ^ 2 := by
  classical
  have ho_set : Orthonormal ℂ (fun x : Set.range u => (x : H₁)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, j, rfl⟩; exact hu.1 j
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hij
      have hne : i ≠ j := fun h => hij (Subtype.ext (congrArg u h))
      exact hu.2 hne
  obtain ⟨w, b, hw, hb⟩ := ho_set.exists_hilbertBasis_extension
  rw [hsNorm_sq_eq_tsum hT b]
  let f : Fin N → w := fun j => ⟨u j, hw ⟨j, rfl⟩⟩
  have hf_inj : Function.Injective f := fun i j hij => by
    have heq : u i = u j := congrArg Subtype.val hij
    by_contra hne
    have h0 : ⟪u i, u j⟫_ℂ = 0 := hu.2 hne
    rw [heq, inner_self_eq_norm_sq_to_K, hu.1 j] at h0
    norm_num at h0
  calc ∑ j : Fin N, ‖T (u j)‖ ^ 2
      = ∑ j : Fin N, ‖T (b (f j))‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [show b (f j) = u j from congrFun hb _]
    _ = ∑ x ∈ Finset.univ.image f, ‖T (b x)‖ ^ 2 :=
        (Finset.sum_image (f := fun x => ‖T (b x)‖ ^ 2) fun _ _ _ _ h => hf_inj h).symm
    _ ≤ ∑' x, ‖T (b x)‖ ^ 2 :=
        (hT.summable_basis b).sum_le_tsum _ fun _ _ => sq_nonneg _

theorem norm_le_hsNorm [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) : ‖T‖ ≤ hsNorm T := by
  refine opNorm_le_bound _ (hsNorm_nonneg T) fun x => ?_
  have hpt : ∀ y : H₂, ‖⟪y, T x⟫_ℂ‖ ≤ ‖y‖ * hsNorm T * ‖x‖ := fun y => by
    rw [← adjoint_inner_left]
    calc ‖⟪T.adjoint y, x⟫_ℂ‖ ≤ ‖T.adjoint y‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (hsNorm T * ‖y‖) * ‖x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
          by_cases hy : y = 0
          · subst hy; simp
          · let u : H₂ := (‖y‖⁻¹ : ℝ) • y
            have hu : ‖u‖ = 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
            have ho : Orthonormal ℂ (fun _ : Fin 1 => u) :=
              ⟨fun _ => hu, fun i j h => (h (Subsingleton.elim i j)).elim⟩
            have hsq := sum_norm_sq_le_hsNorm_sq ho hT.adjoint
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
              hsNorm_adjoint hT] at hsq
            have hle : ‖T.adjoint u‖ ≤ hsNorm T := by
              nlinarith [norm_nonneg (T.adjoint u), hsNorm_nonneg T]
            have hsc : T.adjoint y = ‖y‖ • T.adjoint u := by
              have hu' : y = ((‖y‖ : ℝ) : ℂ) • u := by
                dsimp only [u]; rw [← Complex.coe_smul, smul_smul]
                have hne : (‖y‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hy
                have hc : ((‖y‖ : ℂ) * ((‖y‖⁻¹ : ℝ) : ℂ)) = ((‖y‖ * ‖y‖⁻¹ : ℝ) : ℂ) := by
                  push_cast; rfl
                rw [hc, mul_inv_cancel₀ hne, Complex.ofReal_one, one_smul]
              calc T.adjoint y = T.adjoint (((‖y‖ : ℝ) : ℂ) • u) := by rw [← hu']
                _ = ((‖y‖ : ℝ) : ℂ) • T.adjoint u := map_smul _ _ _
                _ = ‖y‖ • T.adjoint u := Complex.coe_smul _ _
            rw [hsc, norm_smul, Real.norm_of_nonneg (norm_nonneg y), mul_comm (hsNorm T)]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg y)
      _ = ‖y‖ * hsNorm T * ‖x‖ := by ring
  by_cases hTx : T x = 0
  · simp [hTx, mul_nonneg (hsNorm_nonneg T) (norm_nonneg x)]
  · have h := hpt (T x)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg (T x))] at h
    have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    nlinarith

theorem isHilbertSchmidt_zero [CompleteSpace H₁] :
    IsHilbertSchmidt (0 : H₁ →L[ℂ] H₂) :=
  ⟨basisIdx H₁, chosenBasis H₁, by simp [summable_zero]⟩

@[simp]
theorem hsNorm_zero [CompleteSpace H₁] : hsNorm (0 : H₁ →L[ℂ] H₂) = 0 := by simp [hsNorm]

theorem IsHilbertSchmidt.smul [CompleteSpace H₁] [CompleteSpace H₂]
    (c : ℂ) {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    IsHilbertSchmidt (c • T) :=
  ⟨basisIdx H₁, chosenBasis H₁, by
    simpa [smul_apply, norm_smul, mul_pow] using
      (hT.summable_basis (chosenBasis H₁)).mul_left (‖c‖ ^ 2)⟩

theorem hsNorm_smul [CompleteSpace H₁] (c : ℂ) (T : H₁ →L[ℂ] H₂) :
    hsNorm (c • T) = ‖c‖ * hsNorm T := by
  have hsq : hsNorm (c • T) ^ 2 = (‖c‖ * hsNorm T) ^ 2 := by
    rw [hsNorm_sq, mul_pow, hsNorm_sq, ← tsum_mul_left]
    exact tsum_congr fun i => by rw [smul_apply, norm_smul, mul_pow]
  nlinarith [hsNorm_nonneg (c • T), mul_nonneg (norm_nonneg c) (hsNorm_nonneg T)]

theorem IsHilbertSchmidt.add [CompleteSpace H₁] [CompleteSpace H₂]
    {A B : H₁ →L[ℂ] H₂} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    IsHilbertSchmidt (A + B) := by
  refine ⟨basisIdx H₁, chosenBasis H₁, ?_⟩
  have hs := ((hA.summable_basis (chosenBasis H₁)).add
    (hB.summable_basis (chosenBasis H₁))).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) hs
  have h1 : ‖(A + B) (chosenBasis H₁ i)‖ ≤
      ‖A (chosenBasis H₁ i)‖ + ‖B (chosenBasis H₁ i)‖ := norm_add_le _ _
  nlinarith [sq_nonneg (‖A (chosenBasis H₁ i)‖ - ‖B (chosenBasis H₁ i)‖),
    norm_nonneg ((A + B) (chosenBasis H₁ i))]

theorem IsHilbertSchmidt.neg [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) : IsHilbertSchmidt (-T) := by
  simpa using hT.smul (-1 : ℂ)

theorem IsHilbertSchmidt.sub [CompleteSpace H₁] [CompleteSpace H₂]
    {A B : H₁ →L[ℂ] H₂} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    IsHilbertSchmidt (A - B) := by simpa [sub_eq_add_neg] using hA.add hB.neg

theorem IsHilbertSchmidt.comp_left [CompleteSpace H₁] [CompleteSpace H₂]
    (S : H₂ →L[ℂ] H₃) {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    IsHilbertSchmidt (S ∘L T) := by
  refine ⟨basisIdx H₁, chosenBasis H₁, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    ((hT.summable_basis (chosenBasis H₁)).mul_left (‖S‖ ^ 2))
  have h := le_opNorm S (T (chosenBasis H₁ i))
  change ‖S (T (chosenBasis H₁ i))‖ ^ 2 ≤ _
  nlinarith [norm_nonneg (S (T (chosenBasis H₁ i))), norm_nonneg S,
    norm_nonneg (T (chosenBasis H₁ i))]

theorem hsNorm_comp_left_le [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    (S : H₂ →L[ℂ] H₃) {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    hsNorm (S ∘L T) ≤ ‖S‖ * hsNorm T := by
  have hsq : hsNorm (S ∘L T) ^ 2 ≤ (‖S‖ * hsNorm T) ^ 2 := by
    rw [hsNorm_sq, mul_pow, hsNorm_sq, ← tsum_mul_left]
    refine ((hT.comp_left S).summable_basis (chosenBasis H₁)).tsum_le_tsum (fun i => ?_)
      ((hT.summable_basis (chosenBasis H₁)).mul_left (‖S‖ ^ 2))
    have h := le_opNorm S (T (chosenBasis H₁ i))
    change ‖S (T (chosenBasis H₁ i))‖ ^ 2 ≤ _
    nlinarith [norm_nonneg (S (T (chosenBasis H₁ i))), norm_nonneg S,
      norm_nonneg (T (chosenBasis H₁ i))]
  nlinarith [hsNorm_nonneg (S ∘L T), mul_nonneg (norm_nonneg S) (hsNorm_nonneg T)]

theorem IsHilbertSchmidt.comp_right [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    {T : H₂ →L[ℂ] H₃} (hT : IsHilbertSchmidt T) (S : H₁ →L[ℂ] H₂) :
    IsHilbertSchmidt (T ∘L S) := by
  have h : IsHilbertSchmidt (S.adjoint ∘L T.adjoint) := hT.adjoint.comp_left S.adjoint
  have hadj : (S.adjoint ∘L T.adjoint).adjoint = T ∘L S := by
    rw [adjoint_comp, adjoint_adjoint, adjoint_adjoint]
  exact hadj ▸ h.adjoint

theorem hsNorm_comp_right_le [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    {T : H₂ →L[ℂ] H₃} (hT : IsHilbertSchmidt T) (S : H₁ →L[ℂ] H₂) :
    hsNorm (T ∘L S) ≤ hsNorm T * ‖S‖ := by
  have hadj : (T ∘L S).adjoint = S.adjoint ∘L T.adjoint := adjoint_comp _ _
  calc hsNorm (T ∘L S) = hsNorm (T ∘L S).adjoint := (hsNorm_adjoint (hT.comp_right S)).symm
    _ = hsNorm (S.adjoint ∘L T.adjoint) := by rw [hadj]
    _ ≤ ‖S.adjoint‖ * hsNorm T.adjoint := hsNorm_comp_left_le S.adjoint hT.adjoint
    _ = hsNorm T * ‖S‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map, hsNorm_adjoint hT, mul_comm]

theorem summable_hsInner [CompleteSpace H₁] [CompleteSpace H₂]
    {A B : H₁ →L[ℂ] H₂} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    {ι : Type*} (b : HilbertBasis ι ℂ H₁) :
    Summable (fun i => ⟪A (b i), B (b i)⟫_ℂ) := by
  refine Summable.of_norm_bounded (g := fun i => (‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2) / 2)
    (((hA.summable_basis b).add (hB.summable_basis b)).div_const 2) fun i => ?_
  calc ‖⟪A (b i), B (b i)⟫_ℂ‖ ≤ ‖A (b i)‖ * ‖B (b i)‖ := norm_inner_le_norm _ _
    _ ≤ (‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖A (b i)‖ - ‖B (b i)‖)]

theorem norm_hsInner_le [CompleteSpace H₁] [CompleteSpace H₂]
    {A B : H₁ →L[ℂ] H₂} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    ‖hsInner A B‖ ≤ hsNorm A * hsNorm B := by
  by_cases hA0 : hsNorm A = 0
  · have hzero : ∀ i, A (chosenBasis H₁ i) = 0 := fun i => by
      have hsq : hsNorm A ^ 2 = 0 := by rw [hA0]; norm_num
      rw [hsNorm_sq] at hsq
      have hle := (hA.summable_basis (chosenBasis H₁)).le_tsum i fun _ _ => sq_nonneg _
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A (chosenBasis H₁ i))])
    simp [hsInner, hzero, hA0]
  by_cases hB0 : hsNorm B = 0
  · have hzero : ∀ i, B (chosenBasis H₁ i) = 0 := fun i => by
      have hsq : hsNorm B ^ 2 = 0 := by rw [hB0]; norm_num
      rw [hsNorm_sq] at hsq
      have hle := (hB.summable_basis (chosenBasis H₁)).le_tsum i fun _ _ => sq_nonneg _
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (B (chosenBasis H₁ i))])
    simp [hsInner, hzero, hB0]
  have hAp : 0 < hsNorm A := lt_of_le_of_ne (hsNorm_nonneg A) (Ne.symm hA0)
  have hBp : 0 < hsNorm B := lt_of_le_of_ne (hsNorm_nonneg B) (Ne.symm hB0)
  set t : ℝ := hsNorm B / hsNorm A
  have ht : 0 < t := div_pos hBp hAp
  have hbd : ∀ i, ‖⟪A (chosenBasis H₁ i), B (chosenBasis H₁ i)⟫_ℂ‖ ≤
      (t * ‖A (chosenBasis H₁ i)‖ ^ 2 + t⁻¹ * ‖B (chosenBasis H₁ i)‖ ^ 2) / 2 := fun i => by
    have hsq := sq_nonneg (Real.sqrt t * ‖A (chosenBasis H₁ i)‖ -
      Real.sqrt t⁻¹ * ‖B (chosenBasis H₁ i)‖)
    have hcan : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
      rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
    have h1 : ‖⟪A (chosenBasis H₁ i), B (chosenBasis H₁ i)⟫_ℂ‖ ≤
        ‖A (chosenBasis H₁ i)‖ * ‖B (chosenBasis H₁ i)‖ :=
      norm_inner_le_norm (𝕜 := ℂ) _ _
    have hexp : (Real.sqrt t * ‖A (chosenBasis H₁ i)‖ -
          Real.sqrt t⁻¹ * ‖B (chosenBasis H₁ i)‖) ^ 2 =
        t * ‖A (chosenBasis H₁ i)‖ ^ 2 + t⁻¹ * ‖B (chosenBasis H₁ i)‖ ^ 2 -
          2 * (‖A (chosenBasis H₁ i)‖ * ‖B (chosenBasis H₁ i)‖) := by
      calc _ = (Real.sqrt t ^ 2) * ‖A (chosenBasis H₁ i)‖ ^ 2 +
            (Real.sqrt t⁻¹ ^ 2) * ‖B (chosenBasis H₁ i)‖ ^ 2 -
            2 * ((Real.sqrt t * Real.sqrt t⁻¹) *
              (‖A (chosenBasis H₁ i)‖ * ‖B (chosenBasis H₁ i)‖)) := by ring
        _ = _ := by rw [Real.sq_sqrt ht.le, Real.sq_sqrt (inv_pos.mpr ht).le, hcan, one_mul]
    linarith
  have hs_dom : Summable (fun i =>
      (t * ‖A (chosenBasis H₁ i)‖ ^ 2 + t⁻¹ * ‖B (chosenBasis H₁ i)‖ ^ 2) / 2) :=
    (((hA.summable_basis (chosenBasis H₁)).mul_left t).add
      ((hB.summable_basis (chosenBasis H₁)).mul_left t⁻¹)).div_const 2
  calc ‖hsInner A B‖
      ≤ ∑' i, ‖⟪A (chosenBasis H₁ i), B (chosenBasis H₁ i)⟫_ℂ‖ :=
        norm_tsum_le_tsum_norm (summable_hsInner hA hB (chosenBasis H₁)).norm
    _ ≤ ∑' i, (t * ‖A (chosenBasis H₁ i)‖ ^ 2 + t⁻¹ * ‖B (chosenBasis H₁ i)‖ ^ 2) / 2 :=
        (summable_hsInner hA hB (chosenBasis H₁)).norm.tsum_le_tsum hbd hs_dom
    _ = (t * hsNorm A ^ 2 + t⁻¹ * hsNorm B ^ 2) / 2 := by
        rw [tsum_div_const, Summable.tsum_add ((hA.summable_basis _).mul_left t)
            ((hB.summable_basis _).mul_left t⁻¹),
          tsum_mul_left, tsum_mul_left, ← hsNorm_sq, ← hsNorm_sq]
    _ = hsNorm A * hsNorm B := by dsimp only [t]; field_simp [hAp.ne', hBp.ne']; ring

theorem hsNorm_add_le [CompleteSpace H₁] [CompleteSpace H₂]
    {A B : H₁ →L[ℂ] H₂} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  have hsq : hsNorm (A + B) ^ 2 ≤ (hsNorm A + hsNorm B) ^ 2 := by
    rw [hsNorm_sq]
    have hsum : ∑' i, ‖(A + B) (chosenBasis H₁ i)‖ ^ 2 =
        hsNorm A ^ 2 + 2 * (hsInner A B).re + hsNorm B ^ 2 := by
      have hexp : ∀ i, ‖(A + B) (chosenBasis H₁ i)‖ ^ 2 =
          ‖A (chosenBasis H₁ i)‖ ^ 2 +
            2 * (⟪A (chosenBasis H₁ i), B (chosenBasis H₁ i)⟫_ℂ).re +
            ‖B (chosenBasis H₁ i)‖ ^ 2 := fun i => by
        rw [add_apply]; exact norm_add_sq (𝕜 := ℂ) _ _
      simp_rw [hexp]
      have hre_s := Complex.hasSum_re (summable_hsInner hA hB (chosenBasis H₁)).hasSum
      rw [Summable.tsum_add ((hA.summable_basis _).add (hre_s.summable.mul_left 2))
            (hB.summable_basis _),
        Summable.tsum_add (hA.summable_basis _) (hre_s.summable.mul_left 2),
        tsum_mul_left, ← hsNorm_sq, ← hsNorm_sq, hre_s.tsum_eq]
      rfl
    rw [hsum]
    have hre : (hsInner A B).re ≤ hsNorm A * hsNorm B :=
      (Complex.re_le_norm _).trans (norm_hsInner_le hA hB)
    nlinarith
  nlinarith [hsNorm_nonneg (A + B), hsNorm_nonneg A, hsNorm_nonneg B]

private theorem tsum_hsInner_eq_polarization [CompleteSpace H₁] [CompleteSpace H₂]
    {A B : H₁ →L[ℂ] H₂} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    {ι₀ : Type*} (b₀ : HilbertBasis ι₀ ℂ H₁) :
    ∑' i, ⟪A (b₀ i), B (b₀ i)⟫_ℂ =
      (1 / 4 : ℂ) * (((hsNorm (A + B) ^ 2 - hsNorm (A - B) ^ 2 : ℝ) : ℂ) -
        Complex.I * ((hsNorm (A + Complex.I • B) ^ 2 -
          hsNorm (A - Complex.I • B) ^ 2 : ℝ) : ℂ)) := by
  have h1 : ∀ c : ℂ, hsNorm (A + c • B) ^ 2 =
      hsNorm A ^ 2 + 2 * (c * ∑' i, ⟪A (b₀ i), B (b₀ i)⟫_ℂ).re +
        ‖c‖ ^ 2 * hsNorm B ^ 2 := fun c => by
    have hc : ∀ i, ‖(A + c • B) (b₀ i)‖ ^ 2 =
        ‖A (b₀ i)‖ ^ 2 + 2 * (c * ⟪A (b₀ i), B (b₀ i)⟫_ℂ).re +
          ‖c‖ ^ 2 * ‖B (b₀ i)‖ ^ 2 := fun i => by
      rw [add_apply, smul_apply, norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow, inner_smul_right]
      rfl
    have hre_s := Complex.hasSum_re ((summable_hsInner hA hB b₀).mul_left c).hasSum
    rw [hsNorm_sq_eq_tsum (hA.add (hB.smul c)) b₀]
    simp_rw [hc]
    rw [Summable.tsum_add ((hA.summable_basis b₀).add (hre_s.summable.mul_left 2))
          ((hB.summable_basis b₀).mul_left _),
      Summable.tsum_add (hA.summable_basis b₀) (hre_s.summable.mul_left 2),
      tsum_mul_left, tsum_mul_left, hre_s.tsum_eq,
      ← hsNorm_sq_eq_tsum hA b₀, ← hsNorm_sq_eq_tsum hB b₀]
    have : ∑' i, c * ⟪A (b₀ i), B (b₀ i)⟫_ℂ = c * ∑' i, ⟪A (b₀ i), B (b₀ i)⟫_ℂ :=
      tsum_mul_left
    rw [this]
  have hp1 := h1 1
  have hm1 := h1 (-1)
  have hpI := h1 Complex.I
  have hmI := h1 (-Complex.I)
  simp only [one_smul, neg_smul, one_mul, neg_mul, norm_one, norm_neg, Complex.norm_I,
    one_pow, Complex.neg_re, Complex.I_mul_re] at hp1 hm1 hpI hmI
  have hsub1 : A - B = A + (-1 : ℂ) • B := by rw [neg_smul, one_smul, sub_eq_add_neg]
  have hsubI : A - Complex.I • B = A + (-Complex.I) • B := by rw [neg_smul, sub_eq_add_neg]
  have hm1' : hsNorm (A + (-1 : ℂ) • B) ^ 2 =
      hsNorm A ^ 2 + 2 * -(∑' i, ⟪A (b₀ i), B (b₀ i)⟫_ℂ).re + hsNorm B ^ 2 := by
    simpa [neg_smul, one_smul] using hm1
  have hmI' : hsNorm (A + (-Complex.I) • B) ^ 2 =
      hsNorm A ^ 2 + 2 * - -(∑' i, ⟪A (b₀ i), B (b₀ i)⟫_ℂ).im + hsNorm B ^ 2 := by
    simpa [neg_smul] using hmI
  rw [hsub1, hsubI, hp1, hm1', hpI, hmI']
  set s := ∑' i, ⟪A (b₀ i), B (b₀ i)⟫_ℂ
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, one_div]; norm_num; ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, one_div]; norm_num; ring

/-- Basis independence of `hsInner A B`. -/
theorem hsInner_eq_tsum [CompleteSpace H₁] [CompleteSpace H₂]
    {A B : H₁ →L[ℂ] H₂} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    {ι : Type*} (b : HilbertBasis ι ℂ H₁) :
    hsInner A B = ∑' i, ⟪A (b i), B (b i)⟫_ℂ := by
  rw [hsInner, tsum_hsInner_eq_polarization hA hB (chosenBasis H₁),
    tsum_hsInner_eq_polarization hA hB b]

theorem rankOneCLM_isHilbertSchmidt [CompleteSpace H₁] (x : H₂) (y : H₁) :
    IsHilbertSchmidt (rankOneCLM x y) := by
  refine ⟨basisIdx H₁, chosenBasis H₁, ?_⟩
  have h := (hilbertBasis_hasSum_norm_sq (chosenBasis H₁) y).summable.mul_right (‖x‖ ^ 2)
  exact h.congr fun i => by
    rw [rankOneCLM_apply, norm_smul, mul_pow, ← inner_conj_symm (chosenBasis H₁ i) y, norm_conj]

theorem hsNorm_rankOneCLM [CompleteSpace H₁] (x : H₂) (y : H₁) :
    hsNorm (rankOneCLM x y) = ‖x‖ * ‖y‖ := by
  have hsq : hsNorm (rankOneCLM x y) ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    rw [hsNorm_sq]
    have h := (hilbertBasis_hasSum_norm_sq (chosenBasis H₁) y).tsum_eq
    calc ∑' i, ‖rankOneCLM x y (chosenBasis H₁ i)‖ ^ 2
        = ∑' i, ‖⟪chosenBasis H₁ i, y⟫_ℂ‖ ^ 2 * ‖x‖ ^ 2 := by
          refine tsum_congr fun i => ?_
          rw [rankOneCLM_apply, norm_smul, mul_pow,
            ← inner_conj_symm (chosenBasis H₁ i) y, norm_conj]
      _ = (∑' i, ‖⟪chosenBasis H₁ i, y⟫_ℂ‖ ^ 2) * ‖x‖ ^ 2 := tsum_mul_right
      _ = (‖x‖ * ‖y‖) ^ 2 := by rw [h]; ring
  nlinarith [hsNorm_nonneg (rankOneCLM x y), mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- Every Hilbert–Schmidt operator is compact (norm limit of finite-rank partial sums). -/
theorem IsHilbertSchmidt.isCompactOperator [CompleteSpace H₁] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) : IsCompactOperator T := by
  classical
  let b := chosenBasis H₁
  let F : Finset (basisIdx H₁) → (H₁ →L[ℂ] H₂) :=
    fun s => ∑ i ∈ s, rankOneCLM (T (b i)) (b i)
  have hF_comp : ∀ s, IsCompactOperator (F s) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [F] using isCompactOperator_zero
    | @insert a t ha ih =>
        have : (F (insert a t) : H₁ → H₂) =
            (rankOneCLM (T (b a)) (b a) : H₁ → H₂) + (F t : H₁ → H₂) := by
          ext v; simp [F, Finset.sum_insert ha, add_apply]
        rw [this]
        exact (isCompactOperator_rankOneCLM _ _).add ih
  have hF_hs : ∀ s, IsHilbertSchmidt (F s) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [F] using isHilbertSchmidt_zero
    | @insert a t ha ih =>
        simpa [F, Finset.sum_insert ha] using (rankOneCLM_isHilbertSchmidt _ _).add ih
  have htail : ∀ s : Finset (basisIdx H₁),
      hsNorm (T - F s) ^ 2 = ∑' i, (if i ∈ s then 0 else ‖T (b i)‖ ^ 2) := fun s => by
    rw [hsNorm_sq_eq_tsum (hT.sub (hF_hs s)) b]
    refine tsum_congr fun i => ?_
    rw [sub_apply, show F s (b i) = ∑ j ∈ s, ⟪b j, b i⟫_ℂ • T (b j) by
      change (∑ j ∈ s, rankOneCLM (T (b j)) (b j)) (b i) = _; rw [sum_apply]; rfl]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i (fun j _ hj => by
          rw [b.orthonormal.2 hj, zero_smul]) (fun h => (h hi).elim),
        inner_basis_self, one_smul, sub_self, norm_zero, sq, mul_zero, ite_eq_left hi]
    · rw [Finset.sum_eq_zero fun j hj => by
          rw [b.orthonormal.2 (fun h : j = i => hi (h ▸ hj)), zero_smul],
        sub_zero, ite_eq_right hi]
  have htend : Tendsto F atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum := hT.summable_basis b
    have hlt : Tendsto (fun s : Finset (basisIdx H₁) => ∑ i ∈ s, ‖T (b i)‖ ^ 2)
        atTop (𝓝 (∑' i, ‖T (b i)‖ ^ 2)) := hsum.hasSum
    rw [Metric.tendsto_atTop] at hlt
    obtain ⟨s₀, hs₀⟩ := hlt (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s₀, fun s hs => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hsq_eq : ∑' i, (if i ∈ s then 0 else ‖T (b i)‖ ^ 2) =
        (∑' i, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2 := by
      have hs1 : Summable (fun i => if i ∈ s then ‖T (b i)‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := s) fun i hi => ite_eq_right hi
      have hs2 : Summable (fun i => if i ∈ s then 0 else ‖T (b i)‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
          (fun i => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsum
      have htot := hs1.tsum_add hs2
      have hadd_f : (fun i => (if i ∈ s then ‖T (b i)‖ ^ 2 else 0) +
            (if i ∈ s then 0 else ‖T (b i)‖ ^ 2)) = fun i => ‖T (b i)‖ ^ 2 := by
        ext i; split_ifs <;> ring
      rw [hadd_f, tsum_eq_sum (s := s) fun i hi => ite_eq_right hi] at htot
      have h1 : ∑ i ∈ s, (if i ∈ s then ‖T (b i)‖ ^ 2 else 0) = ∑ i ∈ s, ‖T (b i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i hi => ite_eq_left hi
      linarith
    have hdist := hs₀ s hs
    rw [Real.dist_eq, abs_lt] at hdist
    have hnorm := norm_le_hsNorm (hT.sub (hF_hs s))
    have hsq_lt : hsNorm (T - F s) ^ 2 < ε ^ 2 := by rw [htail s, hsq_eq]; linarith
    nlinarith [norm_nonneg (T - F s), hsNorm_nonneg (T - F s)]
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hF_comp)

/-! ### Trace-class operators `𝔖₁(H)` -/

/-- A bounded operator `T : H →L[ℂ] H` is **trace-class** if it factors as `T = A ∘L B` for two
Hilbert–Schmidt operators `A : K →L[ℂ] H` and `B : H →L[ℂ] K` through some Hilbert space `K`. -/
def IsTraceClass (T : H →L[ℂ] H) : Prop :=
  ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (A : K →L[ℂ] H) (B : H →L[ℂ] K),
      IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧ T = A ∘L B

/-- Operator trace `Tr(T) = ∑_i ⟪e_i, T e_i⟫` defined on the chosen Hilbert basis. -/
def opTrace [CompleteSpace H] (T : H →L[ℂ] H) : ℂ :=
  ∑' i, ⟪chosenBasis H i, T (chosenBasis H i)⟫_ℂ

/-- Trace norm `‖T‖₁ = inf { ‖A‖₂ ‖B‖₂ : T = A ∘L B, A, B ∈ 𝔖₂ }`. -/
def traceNorm [CompleteSpace H] (T : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (_ : CompleteSpace K) (A : K →L[ℂ] H) (B : H →L[ℂ] K),
      IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧ T = A ∘L B ∧ r = hsNorm A * hsNorm B}

theorem opTrace_eq_hsInner_of_factor [CompleteSpace H] [CompleteSpace K]
    {A : K →L[ℂ] H} {B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) {ι : Type*} (b : HilbertBasis ι ℂ H) :
    ∑' i, ⟪b i, (A ∘L B) (b i)⟫_ℂ = hsInner A.adjoint B := by
  have heq : ∀ i, ⟪b i, (A ∘L B) (b i)⟫_ℂ = ⟪A.adjoint (b i), B (b i)⟫_ℂ := fun i => by
    change ⟪b i, A (B (b i))⟫_ℂ = _; rw [← adjoint_inner_left]
  simp_rw [heq]
  exact (hsInner_eq_tsum hA.adjoint hB b).symm

/-- Basis independence of the operator trace for every trace-class operator. -/
theorem opTrace_eq_tsum [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsTraceClass T)
    {ι : Type*} (b : HilbertBasis ι ℂ H) :
    opTrace T = ∑' i, ⟪b i, T (b i)⟫_ℂ := by
  obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT
  rw [opTrace, opTrace_eq_hsInner_of_factor hA hB (chosenBasis H),
    opTrace_eq_hsInner_of_factor hA hB b]

theorem summable_trace_diag [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsTraceClass T)
    {ι : Type*} (b : HilbertBasis ι ℂ H) :
    Summable (fun i => ⟪b i, T (b i)⟫_ℂ) := by
  obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT
  have heq : (fun i => ⟪b i, (A ∘L B) (b i)⟫_ℂ) = fun i => ⟪A.adjoint (b i), B (b i)⟫_ℂ := by
    ext i; change ⟪b i, A (B (b i))⟫_ℂ = _; rw [← adjoint_inner_left]
  rw [heq]; exact summable_hsInner hA.adjoint hB b

theorem norm_opTrace_le_mul_hsNorm [CompleteSpace H] [CompleteSpace K]
    {A : K →L[ℂ] H} {B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    ‖opTrace (A ∘L B)‖ ≤ hsNorm A * hsNorm B := by
  rw [opTrace, opTrace_eq_hsInner_of_factor hA hB (chosenBasis H)]
  calc ‖hsInner A.adjoint B‖ ≤ hsNorm A.adjoint * hsNorm B := norm_hsInner_le hA.adjoint hB
    _ = hsNorm A * hsNorm B := by rw [hsNorm_adjoint hA]

theorem traceNorm_nonneg [CompleteSpace H] (T : H →L[ℂ] H) : 0 ≤ traceNorm T :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, hr⟩ =>
    hr ▸ mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)

theorem traceNorm_comp_hs_le [CompleteSpace H] [CompleteSpace K]
    {A : K →L[ℂ] H} {B : H →L[ℂ] K}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    traceNorm (A ∘L B) ≤ hsNorm A * hsNorm B :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, _, _, _, _, _, hr⟩ =>
    hr ▸ mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)⟩
    ⟨K, inferInstance, inferInstance, inferInstance, A, B, hA, hB, rfl, rfl⟩

theorem norm_opTrace_le_traceNorm [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    ‖opTrace T‖ ≤ traceNorm T := by
  refine le_csInf ?_ ?_
  · obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT
    exact ⟨_, K, inferInstance, inferInstance, inferInstance, A, B, hA, hB, rfl, rfl⟩
  · rintro _ ⟨K, _, _, _, A, B, hA, hB, rfl, rfl⟩
    exact norm_opTrace_le_mul_hsNorm hA hB

theorem norm_le_traceNorm [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    ‖T‖ ≤ traceNorm T := by
  refine le_csInf ?_ ?_
  · obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT
    exact ⟨_, K, inferInstance, inferInstance, inferInstance, A, B, hA, hB, rfl, rfl⟩
  · rintro _ ⟨K, _, _, _, A, B, hA, hB, rfl, rfl⟩
    calc ‖A ∘L B‖ ≤ ‖A‖ * ‖B‖ := opNorm_comp_le A B
      _ ≤ hsNorm A * hsNorm B := mul_le_mul (norm_le_hsNorm hA) (norm_le_hsNorm hB)
          (norm_nonneg _) (hsNorm_nonneg _)

/-- **Cyclicity of the trace** for products of Hilbert–Schmidt operators:
`Tr(A ∘L B) = Tr(B ∘L A)`. -/
theorem opTrace_comp_hs [CompleteSpace H] [CompleteSpace K]
    (A : K →L[ℂ] H) (B : H →L[ℂ] K)
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    opTrace (A ∘L B) = opTrace (B ∘L A) := by
  let bH := chosenBasis H
  let bK := chosenBasis K
  have h1 : Summable (fun p : basisIdx H × basisIdx K =>
      ‖⟪bH p.1, A (bK p.2)⟫_ℂ‖ ^ 2) := by
    refine summable_of_tsum_ofReal_ne_top (fun _ => sq_nonneg _) ?_
    simp_rw [← enorm_sq_eq_ofReal_sq]
    rw [tsum_prod']
    have hrow : ∀ i, ∑' j, ‖⟪bH i, A (bK j)⟫_ℂ‖ₑ ^ 2 = ‖A.adjoint (bH i)‖ₑ ^ 2 := fun i => by
      have : ∀ j, ‖⟪bH i, A (bK j)⟫_ℂ‖ₑ ^ 2 = ‖⟪bK j, A.adjoint (bH i)⟫_ℂ‖ₑ ^ 2 := fun j => by
        rw [← adjoint_inner_left, ← inner_conj_symm (A.adjoint (bH i)) (bK j),
          show starRingEnd ℂ _ = star _ from rfl, enorm_star_complex]
      simp_rw [this]; exact hilbertBasis_tsum_ennreal_norm_sq bK _
    simp_rw [hrow, enorm_sq_eq_ofReal_sq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hA.adjoint.summable_basis bH)]
    exact ENNReal.ofReal_ne_top
  have h2 : Summable (fun p : basisIdx H × basisIdx K =>
      ‖⟪bK p.2, B (bH p.1)⟫_ℂ‖ ^ 2) := by
    refine summable_of_tsum_ofReal_ne_top (fun _ => sq_nonneg _) ?_
    simp_rw [← enorm_sq_eq_ofReal_sq]
    rw [tsum_prod']
    simp_rw [hilbertBasis_tsum_ennreal_norm_sq bK, enorm_sq_eq_ofReal_sq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hB.summable_basis bH)]
    exact ENNReal.ofReal_ne_top
  have hsum : Summable (Function.uncurry fun (i : basisIdx H) (j : basisIdx K) =>
      ⟪bH i, A (bK j)⟫_ℂ * ⟪bK j, B (bH i)⟫_ℂ) := by
    refine Summable.of_norm_bounded ((h1.add h2).div_const 2) fun p => ?_
    rw [Function.uncurry_apply_pair, norm_mul]
    nlinarith [sq_nonneg (‖⟪bH p.1, A (bK p.2)⟫_ℂ‖ - ‖⟪bK p.2, B (bH p.1)⟫_ℂ‖)]
  calc opTrace (A ∘L B)
      = ∑' i, ⟪bH i, A (B (bH i))⟫_ℂ := rfl
    _ = ∑' i, ⟪A.adjoint (bH i), B (bH i)⟫_ℂ :=
        tsum_congr fun i => (adjoint_inner_left A (B (bH i)) (bH i)).symm
    _ = ∑' i, ∑' j, ⟪A.adjoint (bH i), bK j⟫_ℂ * ⟪bK j, B (bH i)⟫_ℂ :=
        tsum_congr fun i => (bK.tsum_inner_mul_inner _ _).symm
    _ = ∑' i, ∑' j, ⟪bH i, A (bK j)⟫_ℂ * ⟪bK j, B (bH i)⟫_ℂ :=
        tsum_congr fun i => tsum_congr fun j => by rw [adjoint_inner_left]
    _ = ∑' j, ∑' i, ⟪bH i, A (bK j)⟫_ℂ * ⟪bK j, B (bH i)⟫_ℂ :=
        hsum.tsum_comm.symm
    _ = ∑' j, ∑' i, ⟪B.adjoint (bK j), bH i⟫_ℂ * ⟪bH i, A (bK j)⟫_ℂ :=
        tsum_congr fun j => tsum_congr fun i => by rw [mul_comm, adjoint_inner_left]
    _ = ∑' j, ⟪B.adjoint (bK j), A (bK j)⟫_ℂ :=
        tsum_congr fun j => bH.tsum_inner_mul_inner _ _
    _ = ∑' j, ⟪bK j, B (A (bK j))⟫_ℂ :=
        tsum_congr fun j => adjoint_inner_left B (A (bK j)) (bK j)
    _ = opTrace (B ∘L A) := rfl

theorem IsTraceClass.zero [CompleteSpace H] : IsTraceClass (0 : H →L[ℂ] H) :=
  ⟨H, inferInstance, inferInstance, inferInstance, 0, 0,
    isHilbertSchmidt_zero, isHilbertSchmidt_zero, by simp⟩

@[simp]
theorem opTrace_zero [CompleteSpace H] : opTrace (0 : H →L[ℂ] H) = 0 := by simp [opTrace]

theorem IsTraceClass.smul [CompleteSpace H] (c : ℂ) {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass (c • T) := by
  obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT
  exact ⟨K, inferInstance, inferInstance, inferInstance, c • A, B, hA.smul c, hB,
    by ext v; simp⟩

theorem opTrace_smul [CompleteSpace H] (c : ℂ) (T : H →L[ℂ] H) :
    opTrace (c • T) = c * opTrace T := by
  unfold opTrace
  simp_rw [smul_apply, inner_smul_right]
  exact tsum_mul_left

theorem IsTraceClass.add [CompleteSpace H] {T₁ T₂ : H →L[ℂ] H}
    (h₁ : IsTraceClass T₁) (h₂ : IsTraceClass T₂) : IsTraceClass (T₁ + T₂) := by
  obtain ⟨K₁, _, _, _, A₁, B₁, hA₁, hB₁, rfl⟩ := h₁
  obtain ⟨K₂, _, _, _, A₂, B₂, hA₂, hB₂, rfl⟩ := h₂
  let Kp := WithLp 2 (K₁ × K₂)
  let e1 : K₁ →L[ℂ] Kp :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ K₁ K₂).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.inl ℂ K₁ K₂)
  let e2 : K₂ →L[ℂ] Kp :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ K₁ K₂).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.inr ℂ K₁ K₂)
  let p1 : Kp →L[ℂ] K₁ :=
    (ContinuousLinearMap.fst ℂ K₁ K₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ K₁ K₂).toContinuousLinearMap
  let p2 : Kp →L[ℂ] K₂ :=
    (ContinuousLinearMap.snd ℂ K₁ K₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ K₁ K₂).toContinuousLinearMap
  let A : Kp →L[ℂ] H := A₁ ∘L p1 + A₂ ∘L p2
  let B : H →L[ℂ] Kp := e1 ∘L B₁ + e2 ∘L B₂
  refine ⟨Kp, inferInstance, inferInstance, inferInstance, A, B,
    (hA₁.comp_right p1).add (hA₂.comp_right p2),
    (hB₁.comp_left e1).add (hB₂.comp_left e2), ?_⟩
  ext v
  simp only [A, B, e1, e2, p1, p2, comp_apply, add_apply, inl_apply, inr_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply]
  change A₁ (B₁ v) + A₂ (B₂ v) = A₁ ((B₁ v, 0).1 + (0, B₂ v).1) + A₂ ((B₁ v, 0).2 + (0, B₂ v).2)
  simp

theorem IsTraceClass.neg [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass (-T) := by simpa using hT.smul (-1 : ℂ)

theorem IsTraceClass.sub [CompleteSpace H] {T₁ T₂ : H →L[ℂ] H}
    (h₁ : IsTraceClass T₁) (h₂ : IsTraceClass T₂) : IsTraceClass (T₁ - T₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem opTrace_add [CompleteSpace H] {T₁ T₂ : H →L[ℂ] H}
    (h₁ : IsTraceClass T₁) (h₂ : IsTraceClass T₂) :
    opTrace (T₁ + T₂) = opTrace T₁ + opTrace T₂ := by
  unfold opTrace
  simp_rw [add_apply, inner_add_right]
  exact (summable_trace_diag h₁ (chosenBasis H)).tsum_add
    (summable_trace_diag h₂ (chosenBasis H))

theorem opTrace_sub [CompleteSpace H] {T₁ T₂ : H →L[ℂ] H}
    (h₁ : IsTraceClass T₁) (h₂ : IsTraceClass T₂) :
    opTrace (T₁ - T₂) = opTrace T₁ - opTrace T₂ := by
  unfold opTrace
  simp_rw [sub_apply, inner_sub_right]
  exact (summable_trace_diag h₁ (chosenBasis H)).tsum_sub
    (summable_trace_diag h₂ (chosenBasis H))

theorem IsTraceClass.adjoint [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass T.adjoint := by
  obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT
  exact ⟨K, inferInstance, inferInstance, inferInstance, B.adjoint, A.adjoint,
    hB.adjoint, hA.adjoint, adjoint_comp A B⟩

theorem IsTraceClass.comp_left [CompleteSpace H] (S : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : IsTraceClass T) : IsTraceClass (S ∘L T) := by
  obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT
  exact ⟨K, inferInstance, inferInstance, inferInstance, S ∘L A, B, hA.comp_left S, hB,
    by ext v; rfl⟩

theorem IsTraceClass.comp_right [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (S : H →L[ℂ] H) : IsTraceClass (T ∘L S) := by
  obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT
  exact ⟨K, inferInstance, inferInstance, inferInstance, A, B ∘L S, hA, hB.comp_right S,
    by ext v; rfl⟩

/-- **Cyclicity of the trace** for a bounded operator times a trace-class operator:
`Tr(S ∘L T) = Tr(T ∘L S)`. -/
theorem opTrace_comp_comm [CompleteSpace H] (S : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : IsTraceClass T) : opTrace (S ∘L T) = opTrace (T ∘L S) := by
  obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT
  calc opTrace (S ∘L (A ∘L B)) = opTrace ((S ∘L A) ∘L B) := rfl
    _ = opTrace (B ∘L (S ∘L A)) := opTrace_comp_hs (S ∘L A) B (hA.comp_left S) hB
    _ = opTrace ((B ∘L S) ∘L A) := rfl
    _ = opTrace (A ∘L (B ∘L S)) := opTrace_comp_hs (B ∘L S) A (hB.comp_right S) hA
    _ = opTrace ((A ∘L B) ∘L S) := rfl

theorem traceNorm_comp_left_le [CompleteSpace H] (S : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : IsTraceClass T) : traceNorm (S ∘L T) ≤ ‖S‖ * traceNorm T := by
  by_cases hS : ‖S‖ = 0
  · have hS0 : S = 0 := norm_eq_zero.mp hS
    subst hS0
    simp only [zero_comp, norm_zero, zero_mul]
    have := traceNorm_comp_hs_le (isHilbertSchmidt_zero (H₁ := H) (H₂ := H))
      (isHilbertSchmidt_zero (H₁ := H) (H₂ := H))
    simpa using this
  have hSp : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS)
  refine (div_le_iff₀' hSp).mp (le_csInf ?_ ?_)
  · obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT
    exact ⟨_, K, inferInstance, inferInstance, inferInstance, A, B, hA, hB, rfl, rfl⟩
  · rintro _ ⟨K, _, _, _, A, B, hA, hB, rfl, rfl⟩
    rw [div_le_iff₀' hSp]
    calc traceNorm ((S ∘L A) ∘L B)
        ≤ hsNorm (S ∘L A) * hsNorm B := traceNorm_comp_hs_le (hA.comp_left S) hB
      _ ≤ (‖S‖ * hsNorm A) * hsNorm B :=
          mul_le_mul_of_nonneg_right (hsNorm_comp_left_le S hA) (hsNorm_nonneg B)
      _ = ‖S‖ * (hsNorm A * hsNorm B) := by ring

theorem rankOneCLM_isTraceClass [CompleteSpace H] (x y : H) :
    IsTraceClass (rankOneCLM x y) := by
  by_cases hx : x = 0
  · subst hx; simpa [rankOneCLM] using IsTraceClass.zero (H := H)
  let e : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]; rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hne]
  have hee : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he_norm]; norm_num
  refine ⟨H, inferInstance, inferInstance, inferInstance,
    rankOneCLM x e, rankOneCLM e y,
    rankOneCLM_isHilbertSchmidt _ _, rankOneCLM_isHilbertSchmidt _ _, ?_⟩
  ext v; simp [comp_apply, rankOneCLM_apply, he_norm]

theorem opTrace_rankOneCLM [CompleteSpace H] (x y : H) :
    opTrace (rankOneCLM x y) = ⟪y, x⟫_ℂ := by
  unfold opTrace
  simp_rw [rankOneCLM_apply, inner_smul_right]
  exact (chosenBasis H).tsum_inner_mul_inner y x

/-! ### Diagonal trace-class operators on any Hilbert basis -/

/-- Diagonal bounded operator `∑_i c_i |b_i⟩⟨b_i|` for `c ∈ ℓ¹(ι, ℂ)`. -/
def diagOp [CompleteSpace H] {ι : Type u} (b : HilbertBasis ι ℂ H) (c : ι → ℂ)
    (hc : Summable (fun i => ‖c i‖)) : H →L[ℂ] H :=
  let M : ℝ := ∑' i, ‖c i‖
  let hsum : ∀ x : H, Summable (fun i => (c i * ⟪b i, x⟫_ℂ) • b i) := fun x =>
    Summable.of_norm_bounded (g := fun i => ‖c i‖ * ‖x‖) (hc.mul_right ‖x‖) fun i => by
      rw [norm_smul, norm_mul, b.orthonormal.1 i, mul_one]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq (by
        rw [b.orthonormal.1 i, one_mul])) (norm_nonneg _)
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x => ∑' i, (c i * ⟪b i, x⟫_ℂ) • b i
      map_add' := fun x y => by
        simp_rw [inner_add_right, mul_add, add_smul]
        exact (hsum x).tsum_add (hsum y)
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        have : (fun i => (c i * ⟪b i, r • x⟫_ℂ) • b i) =
            fun i => r • ((c i * ⟪b i, x⟫_ℂ) • b i) := by
          ext i; rw [inner_smul_right, smul_smul]; congr 1; ring
        rw [this, (hsum x).tsum_const_smul] }
  L.mkContinuous M fun x => by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    have hpt : ∀ i, ‖(c i * ⟪b i, x⟫_ℂ) • b i‖ ≤ ‖c i‖ * ‖x‖ := fun i => by
      rw [norm_smul, norm_mul, b.orthonormal.1 i, mul_one]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by
        rw [b.orthonormal.1 i, one_mul])) (norm_nonneg _)
    have hsn : Summable (fun i => ‖(c i * ⟪b i, x⟫_ℂ) • b i‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hc.mul_right ‖x‖)
    calc ‖∑' i, (c i * ⟪b i, x⟫_ℂ) • b i‖
        ≤ ∑' i, ‖(c i * ⟪b i, x⟫_ℂ) • b i‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' i, ‖c i‖ * ‖x‖ := hsn.tsum_le_tsum hpt (hc.mul_right ‖x‖)
      _ = M * ‖x‖ := tsum_mul_right

theorem diagOp_apply_basis [CompleteSpace H] {ι : Type u}
    (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖)) (j : ι) :
    diagOp b c hc (b j) = c j • b j := by
  classical
  change ∑' i, (c i * ⟪b i, b j⟫_ℂ) • b i = c j • b j
  rw [tsum_eq_single j fun i hi => by rw [b.orthonormal.2 hi, mul_zero, zero_smul],
    inner_basis_self, mul_one]

/-- Every `ℓ¹` diagonal operator is trace-class with exact trace `∑' i, c i`. -/
theorem diagOp_isTraceClass [CompleteSpace H] {ι : Type u}
    (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖)) :
    IsTraceClass (diagOp b c hc) := by
  have hsqrt : Summable (fun i => (Real.sqrt ‖c i‖) ^ 2) :=
    hc.congr fun i => (Real.sq_sqrt (norm_nonneg _)).symm
  let w1 : ι → ℂ := fun i => (Real.sqrt ‖c i‖ : ℂ)
  let w2 : ι → ℂ := fun i => if c i = 0 then 0 else c i / (Real.sqrt ‖c i‖ : ℂ)
  have hw1 : Summable (fun i => ‖w1 i‖ ^ 2) :=
    hsqrt.congr fun i => by
      dsimp only [w1]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hw2 : Summable (fun i => ‖w2 i‖ ^ 2) :=
    hc.congr fun i => by
      dsimp only [w2]; split_ifs with hi
      · simp [hi]
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          div_pow, Real.sq_sqrt (norm_nonneg _), sq,
          mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hi)]
  have hmk : ∀ (w : ι → ℂ), Summable (fun i => ‖w i‖ ^ 2) →
      ∃ (S : H →L[ℂ] H), IsHilbertSchmidt S ∧ ∀ j, S (b j) = w j • b j := fun w hw => by
    have hsum : ∀ x : H, Summable (fun i => (w i * ⟪b i, x⟫_ℂ) • b i) := fun x => by
      have hsq : Summable (fun i => (‖w i‖ ^ 2 + ‖⟪b i, x⟫_ℂ‖ ^ 2) / 2) :=
        (hw.add (hilbertBasis_hasSum_norm_sq b x).summable).div_const 2
      refine Summable.of_norm_bounded hsq fun i => ?_
      rw [norm_smul, norm_mul, b.orthonormal.1 i, mul_one]
      nlinarith [sq_nonneg (‖w i‖ - ‖⟪b i, x⟫_ℂ‖)]
    have hbd : ∀ x : H, ‖∑' i, (w i * ⟪b i, x⟫_ℂ) • b i‖ ≤
        Real.sqrt (∑' i, ‖w i‖ ^ 2) * ‖x‖ := fun x => by
      have hrepr : ∀ j, ⟪b j, ∑' i, (w i * ⟪b i, x⟫_ℂ) • b i⟫_ℂ = w j * ⟪b j, x⟫_ℂ := fun j => by
        classical
        have h := (innerSL ℂ (b j)).map_tsum (hsum x)
        simp only [innerSL_apply_apply] at h; rw [h]
        rw [tsum_eq_single j fun i hi => by
          simp [inner_smul_right, b.orthonormal.2 hi.symm]]
        simp [inner_smul_right, b.orthonormal.1 j]
      have hsq_b : ‖∑' i, (w i * ⟪b i, x⟫_ℂ) • b i‖ ^ 2 ≤
          (∑' i, ‖w i‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [← (hilbertBasis_hasSum_norm_sq b _).tsum_eq]
        simp_rw [hrepr, norm_mul, mul_pow]
        have hsum_w := hw.mul_right (‖x‖ ^ 2)
        have hpt : ∀ j, ‖w j‖ ^ 2 * ‖⟪b j, x⟫_ℂ‖ ^ 2 ≤ ‖w j‖ ^ 2 * ‖x‖ ^ 2 := fun j => by
          have hi : ‖⟪b j, x⟫_ℂ‖ ≤ ‖x‖ :=
            (norm_inner_le_norm (𝕜 := ℂ) (b j) x).trans_eq (by rw [b.orthonormal.1 j, one_mul])
          exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg ⟪b j, x⟫_ℂ]) (sq_nonneg _)
        have hsum_lhs : Summable (fun j => ‖w j‖ ^ 2 * ‖⟪b j, x⟫_ℂ‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun _ => by positivity) hpt hsum_w
        rw [← tsum_mul_right]
        exact hsum_lhs.tsum_le_tsum hpt hsum_w
      have hprod_sq : (Real.sqrt (∑' i, ‖w i‖ ^ 2) * ‖x‖) ^ 2 =
          (∑' i, ‖w i‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg ‖w i‖)]
      have hmul_nn : 0 ≤ Real.sqrt (∑' i, ‖w i‖ ^ 2) * ‖x‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
      nlinarith [norm_nonneg (∑' i, (w i * ⟪b i, x⟫_ℂ) • b i), hprod_sq, hmul_nn]
    let L : H →ₗ[ℂ] H :=
      { toFun := fun x => ∑' i, (w i * ⟪b i, x⟫_ℂ) • b i
        map_add' := fun x y => by
          simp_rw [inner_add_right, mul_add, add_smul]; exact (hsum x).tsum_add (hsum y)
        map_smul' := fun r x => by
          simp only [RingHom.id_apply]
          have : (fun i => (w i * ⟪b i, r • x⟫_ℂ) • b i) =
              fun i => r • ((w i * ⟪b i, x⟫_ℂ) • b i) := by
            ext i; rw [inner_smul_right, smul_smul]; congr 1; ring
          rw [this, (hsum x).tsum_const_smul] }
    let S := L.mkContinuous (Real.sqrt (∑' i, ‖w i‖ ^ 2)) hbd
    have happ : ∀ j, S (b j) = w j • b j := fun j => by
      classical
      change ∑' i, (w i * ⟪b i, b j⟫_ℂ) • b i = w j • b j
      rw [tsum_eq_single j fun i hi => by rw [b.orthonormal.2 hi, mul_zero, zero_smul],
        inner_basis_self, mul_one]
    exact ⟨S, ⟨ι, b, hw.congr fun j => by rw [happ j, norm_smul, b.orthonormal.1 j, mul_one]⟩, happ⟩
  obtain ⟨A, hA, hAb⟩ := hmk w1 hw1
  obtain ⟨B, hB, hBb⟩ := hmk w2 hw2
  refine ⟨H, inferInstance, inferInstance, inferInstance, A, B, hA, hB, ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 := (diagOp b c hc).map_tsum (b.hasSum_repr x).summable
  have h2 := (A ∘L B).map_tsum (b.hasSum_repr x).summable
  have hrepr : ∑' j, b.repr x j • b j = x := (b.hasSum_repr x).tsum_eq
  rw [← hrepr, h1, h2]
  refine tsum_congr fun j => ?_
  rw [map_smul, map_smul, diagOp_apply_basis, comp_apply, hBb, map_smul, hAb, smul_smul, smul_smul]
  have hcw : c j = w1 j * w2 j := by
    dsimp only [w1, w2]; split_ifs with hj
    · simp [hj]
    · have hne : ((Real.sqrt ‖c j‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (norm_pos_iff.mpr hj)).ne'
      field_simp [hne]
  rw [hcw, smul_smul]; congr 1; ring

theorem opTrace_diagOp [CompleteSpace H] {ι : Type u}
    (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖)) :
    opTrace (diagOp b c hc) = ∑' i, c i := by
  rw [opTrace_eq_tsum (diagOp_isTraceClass b c hc) b]
  refine tsum_congr fun i => ?_
  rw [diagOp_apply_basis, inner_smul_right, inner_basis_self, mul_one]

end BotgeQuantum2Lean.SpectralAsymptotics
