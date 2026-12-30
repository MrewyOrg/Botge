/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.SpectralAsymptotics.SchattenIdeals
public import BotgeQuantum2Lean.PhaseSpace.FourierL2

/-!
# Density Matrices, Pure States, Von Neumann Equation, and Hartree Convolution

Develops the operator-theoretic foundations of reduced density matrices and the BBGKY/Hartree
hierarchy on any complex Hilbert space `ℋ : Type u`:

* `IsDensityMatrix`: self-adjoint, positive semidefinite, trace-class operator with unit trace.
* `pureState`: rank-one projection `|ψ⟩⟨ψ|` (`rankOneCLM ψ ψ`), with exact adjoint, positivity,
  idempotence, trace `‖ψ‖²`, Hilbert–Schmidt norm `‖ψ‖²`, and exact pairwise distance
  `hsNorm (pureState φ - pureState ψ) ^ 2 = 2 * (1 - ‖⟪φ, ψ⟫_ℂ‖ ^ 2)`.
* `densityMatrix_quad_le_norm_sq` and `densityMatrix_hsNorm_sq_le_one`: unit-trace positivity
  bounds `0 ≤ Re ⟪v, γ v⟫ ≤ ‖v‖²` and `hsNorm γ ^ 2 ≤ 1`.
* `hsNorm_densityMatrix_sub_pureState_sq_le`: sharp overlap-to-Hilbert–Schmidt control
  `hsNorm (γ - pureState φ) ^ 2 ≤ 2 * (1 - Re ⟪φ, γ φ⟫)`.
* `vonNeumann_pureState_deriv`: exact operator ODE `d/dt |u(t)⟩⟨u(t)| = -i [H, |u(t)⟩⟨u(t)|]`.
* `hartreeConv`: mean-field potential `(V * |φ|²)(x) = ∫ V(x - y) |φ(y)|² dy`, with uniform and
  `L²`-Lipschitz estimates for bounded measurable interaction potentials `V`.
* `traceNorm_commutator_le`: `traceNorm [A, T] ≤ 2 ‖A‖ traceNorm T`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real ContinuousLinearMap
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.SpectralAsymptotics

namespace BotgeQuantum3Lean.Nonlinear

universe u

/-! ### Density matrices and pure states -/

/-- A bounded operator `γ : ℋ →L[ℂ] ℋ` is a **density matrix** if it is self-adjoint,
positive semidefinite, trace-class, and has unit trace `Tr(γ) = 1`. -/
def IsDensityMatrix {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (γ : ℋ →L[ℂ] ℋ) : Prop :=
  γ.adjoint = γ ∧ (∀ ψ : ℋ, 0 ≤ (⟪ψ, γ ψ⟫_ℂ).re) ∧ IsTraceClass γ ∧ opTrace γ = 1

/-- Pure-state rank-one operator `|ψ⟩⟨ψ| : v ↦ ⟪ψ, v⟫ • ψ`. -/
def pureState {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (ψ : ℋ) : ℋ →L[ℂ] ℋ :=
  rankOneCLM ψ ψ

theorem pureState_apply {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (ψ v : ℋ) : pureState ψ v = ⟪ψ, v⟫_ℂ • ψ := rfl

theorem pureState_adjoint {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (ψ : ℋ) : (pureState ψ).adjoint = pureState ψ :=
  rankOneCLM_adjoint ψ ψ

theorem pureState_pos {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (ψ v : ℋ) : 0 ≤ (⟪v, pureState ψ v⟫_ℂ).re := by
  rw [pureState_apply, inner_smul_right, ← inner_conj_symm ψ v, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

theorem pureState_comp_self {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {ψ : ℋ} (hψ : ‖ψ‖ = 1) : pureState ψ ∘L pureState ψ = pureState ψ := by
  ext v
  change ⟪ψ, ⟪ψ, v⟫_ℂ • ψ⟫_ℂ • ψ = ⟪ψ, v⟫_ℂ • ψ
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

theorem pureState_isTraceClass {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (ψ : ℋ) : IsTraceClass (pureState ψ) :=
  rankOneCLM_isTraceClass ψ ψ

theorem pureState_isHilbertSchmidt {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (ψ : ℋ) : IsHilbertSchmidt (pureState ψ) :=
  rankOneCLM_isHilbertSchmidt ψ ψ

/-- Exact trace of a pure state: `Tr(|ψ⟩⟨ψ|) = ‖ψ‖²`. -/
theorem pureState_opTrace {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (ψ : ℋ) : opTrace (pureState ψ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  unfold opTrace
  have heq : (fun i => ⟪chosenBasis ℋ i, pureState ψ (chosenBasis ℋ i)⟫_ℂ) =
      fun i => ((‖⟪chosenBasis ℋ i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    ext i
    rw [pureState_apply, inner_smul_right, ← inner_conj_symm (chosenBasis ℋ i) ψ,
      Complex.mul_conj', norm_conj, Complex.ofReal_pow]
  rw [heq]
  exact (Complex.hasSum_ofReal.mpr (hilbertBasis_hasSum_norm_sq (chosenBasis ℋ) ψ)).tsum_eq

/-- Every unit vector defines a density matrix `|ψ⟩⟨ψ|`. -/
theorem pureState_isDensityMatrix {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {ψ : ℋ} (hψ : ‖ψ‖ = 1) : IsDensityMatrix (pureState ψ) := by
  refine ⟨pureState_adjoint ψ, pureState_pos ψ, pureState_isTraceClass ψ, ?_⟩
  rw [pureState_opTrace, hψ]; simp

/-- Exact Hilbert–Schmidt norm squared of a pure state: `‖|ψ⟩⟨ψ|‖₂² = ‖ψ‖⁴`. -/
theorem pureState_hsNorm_sq {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (ψ : ℋ) : hsNorm (pureState ψ) ^ 2 = ‖ψ‖ ^ 4 := by
  rw [hsNorm_sq_eq_tsum (pureState_isHilbertSchmidt ψ) (chosenBasis ℋ)]
  have heq : (fun i => ‖pureState ψ (chosenBasis ℋ i)‖ ^ 2) =
      fun i => ‖ψ‖ ^ 2 * ‖⟪chosenBasis ℋ i, ψ⟫_ℂ‖ ^ 2 := by
    ext i
    rw [pureState_apply, norm_smul, mul_pow, ← inner_conj_symm (chosenBasis ℋ i) ψ,
      norm_conj, mul_comm]
  rw [heq, tsum_mul_left, (hilbertBasis_hasSum_norm_sq (chosenBasis ℋ) ψ).tsum_eq]
  ring

/-- Exact Hilbert–Schmidt distance squared between two pure states of unit norm:
`‖|φ⟩⟨φ| - |ψ⟩⟨ψ|‖₂² = 2 (1 - |⟪φ, ψ⟫|²)`. -/
theorem hsNorm_pureState_sub_sq {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {φ ψ : ℋ} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    hsNorm (pureState φ - pureState ψ) ^ 2 = 2 * (1 - ‖⟪φ, ψ⟫_ℂ‖ ^ 2) := by
  have h1 := pureState_isHilbertSchmidt φ
  have h2 := pureState_isHilbertSchmidt ψ
  have hsq_eq : hsNorm (pureState φ - pureState ψ) ^ 2 =
      (opTrace ((pureState φ - pureState ψ).adjoint ∘L (pureState φ - pureState ψ))).re := by
    have htr := opTrace_eq_hsInner_of_factor (h1.sub h2).adjoint (h1.sub h2) (chosenBasis ℋ)
    rw [adjoint_adjoint] at htr
    rw [hsNorm_sq_eq_tsum (h1.sub h2) (chosenBasis ℋ)]
    have htr_re := congrArg Complex.re htr
    change (opTrace ((pureState φ - pureState ψ).adjoint ∘L (pureState φ - pureState ψ))).re = _
      at htr_re
    rw [htr_re]
    have hsum := Complex.reCLM.map_tsum
      (summable_hsInner (h1.sub h2) (h1.sub h2) (chosenBasis ℋ))
    rw [show (hsInner (pureState φ - pureState ψ) (pureState φ - pureState ψ)).re =
      (∑' i, ⟪(pureState φ - pureState ψ) (chosenBasis ℋ i),
        (pureState φ - pureState ψ) (chosenBasis ℋ i)⟫_ℂ).re from by
          rw [hsInner_eq_tsum (h1.sub h2) (h1.sub h2) (chosenBasis ℋ)]]
    rw [show (∑' i, ⟪(pureState φ - pureState ψ) (chosenBasis ℋ i),
        (pureState φ - pureState ψ) (chosenBasis ℋ i)⟫_ℂ).re =
        Complex.reCLM (∑' i, ⟪(pureState φ - pureState ψ) (chosenBasis ℋ i),
          (pureState φ - pureState ψ) (chosenBasis ℋ i)⟫_ℂ) from rfl,
      Complex.reCLM.map_tsum
        (summable_hsInner (h1.sub h2) (h1.sub h2) (chosenBasis ℋ))]
    refine tsum_congr fun i => ?_
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have htr_re_sub := hsNorm_sq_eq_tsum (h1.sub h2) (chosenBasis ℋ)
  rw [hsq_eq, map_sub, pureState_adjoint, pureState_adjoint]
  have hexp : (pureState φ - pureState ψ) ∘L (pureState φ - pureState ψ) =
      pureState φ + pureState ψ - pureState φ ∘L pureState ψ - pureState ψ ∘L pureState φ := by
    ext v
    change pureState φ (pureState φ v - pureState ψ v) -
        pureState ψ (pureState φ v - pureState ψ v) = _
    rw [map_sub, map_sub]
    have hff := congrFun (congrArg DFunLike.coe (pureState_comp_self hφ)) v
    have hgg := congrFun (congrArg DFunLike.coe (pureState_comp_self hψ)) v
    change pureState φ (pureState φ v) = pureState φ v at hff
    change pureState ψ (pureState ψ v) = pureState ψ v at hgg
    rw [hff, hgg]; simp [sub_eq_add_neg]; abel
  have hcross : ∀ (x y : ℋ), opTrace (pureState x ∘L pureState y) =
      ((‖⟪x, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun x y => by
    have hfac : pureState x ∘L pureState y = rankOneCLM (⟪x, y⟫_ℂ • x) y := by
      ext v
      change ⟪x, ⟪y, v⟫_ℂ • y⟫_ℂ • x = ⟪y, v⟫_ℂ • (⟪x, y⟫_ℂ • x)
      rw [inner_smul_right, smul_smul, mul_comm]
    rw [hfac]
    unfold opTrace
    have heq : (fun i => ⟪chosenBasis ℋ i, rankOneCLM (⟪x, y⟫_ℂ • x) y (chosenBasis ℋ i)⟫_ℂ) =
        fun i => ⟪x, y⟫_ℂ * (⟪y, chosenBasis ℋ i⟫_ℂ * ⟪chosenBasis ℋ i, x⟫_ℂ) := by
      ext i; rw [rankOneCLM_apply, inner_smul_right, inner_smul_right]; ring
    rw [heq, tsum_mul_left, ((chosenBasis ℋ).hasSum_inner_mul_inner y x).tsum_eq,
      ← inner_conj_symm x y, Complex.conj_mul', norm_conj, Complex.ofReal_pow]
  have htφ := pureState_isTraceClass φ
  have htψ := pureState_isTraceClass ψ
  rw [hexp,
    opTrace_sub (((htφ.add htψ).sub (htφ.comp_right (pureState ψ)))) (htψ.comp_right (pureState φ)),
    opTrace_sub (htφ.add htψ) (htφ.comp_right (pureState ψ)),
    opTrace_add htφ htψ,
    pureState_opTrace, pureState_opTrace, hφ, hψ, hcross φ ψ, hcross ψ φ]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, one_pow]
  rw [← inner_conj_symm φ ψ, norm_conj]
  ring

/-! ### Density matrix inequalities and overlap-to-HS bound -/

/-- For any density matrix `γ` and vector `v ∈ ℋ`, `Re ⟪v, γ v⟫ ≤ ‖v‖²`. -/
theorem densityMatrix_quad_le_norm_sq {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {γ : ℋ →L[ℂ] ℋ} (hγ : IsDensityMatrix γ) (v : ℋ) :
    (⟪v, γ v⟫_ℂ).re ≤ ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  set e : ℋ := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hunit_bd : (⟪e, γ e⟫_ℂ).re ≤ 1 := by
    classical
    let S : Submodule ℂ ℋ := Submodule.span ℂ {e}
    let bS : HilbertBasis (basisIdx Sᗮ) ℂ Sᗮ := chosenBasis Sᗮ
    let f : Unit ⊕ basisIdx Sᗮ → ℋ := Sum.elim (fun _ => e) (fun i => (bS i : ℋ))
    have hON : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      rintro (⟨⟩ | i) (⟨⟩ | j)
      · simp [f, he_norm]
      · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact (bS j).2 e (Submodule.subset_span (Set.mem_singleton e))
      · simp only [f, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        rw [← inner_conj_symm,
          (bS i).2 e (Submodule.subset_span (Set.mem_singleton e)), map_zero]
      · simp only [f, Sum.elim_inr, Sum.inr.injEq]
        exact orthonormal_iff_ite.mp bS.orthonormal i j
    have hspan : ⊤ ≤ (Submodule.span ℂ (Set.range f)).topologicalClosure := by
      intro x _
      have hdecomp : x = S.starProjection x + (x - S.starProjection x) := by abel
      rw [hdecomp]
      refine Submodule.add_mem _ ?_ ?_
      · have hxS : S.starProjection x ∈ S := S.starProjection_apply_mem x
        refine Submodule.le_topologicalClosure _ ?_
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxS
        rw [← hc]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Sum.inl (), rfl⟩)
      · let xperp : Sᗮ := ⟨x - S.starProjection x, Submodule.sub_starProjection_mem_orthogonal x⟩
        have hsum := bS.hasSum_repr xperp
        have hsum' : HasSum (fun i => bS.repr xperp i • (bS i : ℋ))
            (x - S.starProjection x) :=
          (Submodule.subtypeL Sᗮ).hasSum hsum
        exact mem_closure_of_tendsto hsum' (Eventually.of_forall fun s =>
          Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩))
    let b : HilbertBasis (Unit ⊕ basisIdx Sᗮ) ℂ ℋ := HilbertBasis.mk hON hspan
    have hb_inl : b (Sum.inl ()) = e := by simp [b, f]
    have htr := opTrace_eq_tsum hγ.2.2.1 b
    rw [hγ.2.2.2] at htr
    have hre := congrArg Complex.re htr
    have hs := summable_trace_diag hγ.2.2.1 b
    have hs_re : Summable (fun i => (⟪b i, γ (b i)⟫_ℂ).re) := Complex.reCLM.summable hs
    have h1 : 1 = ∑' i, (⟪b i, γ (b i)⟫_ℂ).re := by
      rw [show (1 : ℝ) = (1 : ℂ).re by simp, hre]
      exact Complex.reCLM.map_tsum hs
    have hle := hs_re.le_tsum (Sum.inl ()) fun i _ => hγ.2.1 (b i)
    rw [hb_inl] at hle
    linarith
  have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • e := by
    dsimp only [e]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),
      Complex.ofReal_one, one_smul]
  rw [hv_eq, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg v), he_norm, mul_one]
  nlinarith [sq_nonneg ‖v‖]

/-- **Purity bound for density matrices**: every density matrix obeys `‖γ‖₂² ≤ 1`. -/
theorem densityMatrix_hsNorm_sq_le_one {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {γ : ℋ →L[ℂ] ℋ} (hγ : IsDensityMatrix γ) :
    IsHilbertSchmidt γ ∧ hsNorm γ ^ 2 ≤ 1 := by
  -- For any `v`, Cauchy–Schwarz for the PSD form `⟪x, γ y⟫` gives `‖γ v‖² ≤ Re ⟪v, γ v⟫`.
  have hpt : ∀ v : ℋ, ‖γ v‖ ^ 2 ≤ (⟪v, γ v⟫_ℂ).re := fun v => by
    by_cases hv : ‖γ v‖ = 0
    · rw [hv, sq, zero_mul]; exact hγ.2.1 v
    have hcs : (⟪γ v, γ v⟫_ℂ).re ^ 2 ≤ (⟪v, γ v⟫_ℂ).re * (⟪γ v, γ (γ v)⟫_ℂ).re := by
      have hdisc : ∀ t : ℝ, 0 ≤ (⟪v + (t : ℂ) • γ v, γ (v + (t : ℂ) • γ v)⟫_ℂ).re := fun t =>
        hγ.2.1 _
      have hexp : ∀ t : ℝ, (⟪v + (t : ℂ) • γ v, γ (v + (t : ℂ) • γ v)⟫_ℂ).re =
          (⟪v, γ v⟫_ℂ).re + 2 * t * (⟪γ v, γ v⟫_ℂ).re + t ^ 2 * (⟪γ v, γ (γ v)⟫_ℂ).re :=
        fun t => by
          have hsym : ⟪γ v, γ v⟫_ℂ = ⟪v, γ (γ v)⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hγ.1]
          rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal, ← hsym]
          simp only [Complex.add_re, Complex.re_ofReal_mul]
          ring
      set a : ℝ := (⟪γ v, γ (γ v)⟫_ℂ).re
      set b : ℝ := (⟪γ v, γ v⟫_ℂ).re
      set c : ℝ := (⟪v, γ v⟫_ℂ).re
      have ha_nn : 0 ≤ a := hγ.2.1 (γ v)
      by_cases ha0 : a = 0
      · have hb_pos : 0 < b := by
          dsimp only [b]
          have : (⟪γ v, γ v⟫_ℂ).re = ‖γ v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (γ v)
          rw [this]; positivity
        have hlin := hdisc (-(c + 1) / (2 * b))
        rw [hexp] at hlin
        have : c + 2 * (-(c + 1) / (2 * b)) * b + (-(c + 1) / (2 * b)) ^ 2 * a = -1 := by
          rw [ha0]; field_simp [hb_pos.ne']; ring
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
        have hmin := hdisc (-b / a)
        rw [hexp] at hmin
        have hmul := mul_le_mul_of_nonneg_left hmin ha_pos.le
        have : a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) = c * a - b ^ 2 := by
          field_simp [ha_pos.ne']; ring
        linarith
    have h1 : (⟪γ v, γ v⟫_ℂ).re = ‖γ v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (γ v)
    have h2 : (⟪γ v, γ (γ v)⟫_ℂ).re ≤ ‖γ v‖ ^ 2 := densityMatrix_quad_le_norm_sq hγ (γ v)
    have h3 : ‖γ v‖ ^ 2 * ‖γ v‖ ^ 2 ≤ (⟪v, γ v⟫_ℂ).re * ‖γ v‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (hγ.2.1 v)
      nlinarith
    have hpos : 0 < ‖γ v‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))
    nlinarith
  have hs_tr : Summable (fun i => (⟪chosenBasis ℋ i, γ (chosenBasis ℋ i)⟫_ℂ).re) :=
    Complex.reCLM.summable (summable_trace_diag hγ.2.2.1 (chosenBasis ℋ))
  have hs_norm : Summable (fun i => ‖γ (chosenBasis ℋ i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => hpt (chosenBasis ℋ i)) hs_tr
  have hhs : IsHilbertSchmidt γ := isHilbertSchmidt_of_summable (chosenBasis ℋ) hs_norm
  refine ⟨hhs, ?_⟩
  rw [hsNorm_sq_eq_tsum hhs (chosenBasis ℋ)]
  calc ∑' i, ‖γ (chosenBasis ℋ i)‖ ^ 2
      ≤ ∑' i, (⟪chosenBasis ℋ i, γ (chosenBasis ℋ i)⟫_ℂ).re :=
        hs_norm.tsum_le_tsum (fun i => hpt (chosenBasis ℋ i)) hs_tr
    _ = (opTrace γ).re := (Complex.reCLM.map_tsum (summable_trace_diag hγ.2.2.1 _)).symm
    _ = 1 := by rw [hγ.2.2.2]; simp

/-- **Sharp overlap-to-Hilbert–Schmidt control**: for any density matrix `γ` and unit vector `φ`,
`‖γ - |φ⟩⟨φ|‖₂² ≤ 2 (1 - Re ⟪φ, γ φ⟫)`. -/
theorem hsNorm_densityMatrix_sub_pureState_sq_le {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {γ : ℋ →L[ℂ] ℋ} (hγ : IsDensityMatrix γ)
    {φ : ℋ} (hφ : ‖φ‖ = 1) :
    hsNorm (γ - pureState φ) ^ 2 ≤ 2 * (1 - (⟪φ, γ φ⟫_ℂ).re) := by
  obtain ⟨hγ_hs, hγ_bd⟩ := densityMatrix_hsNorm_sq_le_one hγ
  have hφ_hs := pureState_isHilbertSchmidt φ
  have htr_re : hsNorm (γ - pureState φ) ^ 2 =
      (opTrace ((γ - pureState φ).adjoint ∘L (γ - pureState φ))).re := by
    have htr := opTrace_eq_hsInner_of_factor (hγ_hs.sub hφ_hs).adjoint
      (hγ_hs.sub hφ_hs) (chosenBasis ℋ)
    rw [adjoint_adjoint] at htr
    rw [hsNorm_sq_eq_tsum (hγ_hs.sub hφ_hs) (chosenBasis ℋ)]
    have hre := congrArg Complex.re htr
    change (opTrace ((γ - pureState φ).adjoint ∘L (γ - pureState φ))).re = _ at hre
    rw [hre, show (hsInner (γ - pureState φ) (γ - pureState φ)).re =
      (∑' i, ⟪(γ - pureState φ) (chosenBasis ℋ i),
        (γ - pureState φ) (chosenBasis ℋ i)⟫_ℂ).re from by
          rw [hsInner_eq_tsum (hγ_hs.sub hφ_hs) (hγ_hs.sub hφ_hs) (chosenBasis ℋ)]]
    rw [show (∑' i, ⟪(γ - pureState φ) (chosenBasis ℋ i),
        (γ - pureState φ) (chosenBasis ℋ i)⟫_ℂ).re =
        Complex.reCLM (∑' i, ⟪(γ - pureState φ) (chosenBasis ℋ i),
          (γ - pureState φ) (chosenBasis ℋ i)⟫_ℂ) from rfl,
      Complex.reCLM.map_tsum (summable_hsInner (hγ_hs.sub hφ_hs) (hγ_hs.sub hφ_hs) _)]
    exact tsum_congr fun i => (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hcross_tr : opTrace (γ ∘L pureState φ) = ⟪φ, γ φ⟫_ℂ := by
    have hfac : γ ∘L pureState φ = rankOneCLM (γ φ) φ := by
      ext v; change γ (⟪φ, v⟫_ℂ • φ) = ⟪φ, v⟫_ℂ • γ φ; rw [map_smul]
    rw [hfac]
    unfold opTrace
    have heq : (fun i => ⟪chosenBasis ℋ i, rankOneCLM (γ φ) φ (chosenBasis ℋ i)⟫_ℂ) =
        fun i => ⟪φ, chosenBasis ℋ i⟫_ℂ * ⟪chosenBasis ℋ i, γ φ⟫_ℂ := by
      ext i; rw [rankOneCLM_apply, inner_smul_right]
    rw [heq, ((chosenBasis ℋ).hasSum_inner_mul_inner φ (γ φ)).tsum_eq]
  have hcross_tr2 : opTrace (pureState φ ∘L γ) = ⟪φ, γ φ⟫_ℂ := by
    rw [opTrace_comp_comm (pureState φ) hγ.2.2.1, hcross_tr]
  have hγγ : (opTrace (γ ∘L γ)).re = hsNorm γ ^ 2 := by
    have htr := opTrace_eq_hsInner_of_factor hγ_hs hγ_hs (chosenBasis ℋ)
    rw [hγ.1] at htr
    rw [opTrace, htr, hsNorm_sq_eq_tsum hγ_hs (chosenBasis ℋ),
      hsInner_eq_tsum hγ_hs hγ_hs (chosenBasis ℋ),
      show (∑' i, ⟪γ (chosenBasis ℋ i), γ (chosenBasis ℋ i)⟫_ℂ).re =
        Complex.reCLM (∑' i, ⟪γ (chosenBasis ℋ i), γ (chosenBasis ℋ i)⟫_ℂ) from rfl,
      Complex.reCLM.map_tsum (summable_hsInner hγ_hs hγ_hs _)]
    exact tsum_congr fun i => inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hpp : (opTrace (pureState φ ∘L pureState φ)).re = 1 := by
    rw [pureState_comp_self hφ, pureState_opTrace, hφ]; simp
  rw [htr_re, map_sub, hγ.1, pureState_adjoint]
  have hexp : (γ - pureState φ) ∘L (γ - pureState φ) =
      γ ∘L γ + pureState φ ∘L pureState φ - γ ∘L pureState φ - pureState φ ∘L γ := by
    ext v
    change γ (γ v - pureState φ v) - pureState φ (γ v - pureState φ v) = _
    rw [map_sub, map_sub]
    simp [sub_eq_add_neg]; abel
  have hγt := hγ.2.2.1
  have hφt := pureState_isTraceClass φ
  rw [hexp,
    opTrace_sub (((hγt.comp_left γ).add (hφt.comp_left (pureState φ))).sub
      (hφt.comp_left γ)) (hφt.comp_right γ),
    opTrace_sub ((hγt.comp_left γ).add (hφt.comp_left (pureState φ)))
      (hφt.comp_left γ),
    opTrace_add (hγt.comp_left γ) (hφt.comp_left (pureState φ)),
    Complex.sub_re, Complex.sub_re, Complex.add_re, hγγ, hpp, hcross_tr, hcross_tr2]
  linarith

/-! ### Von Neumann equation, Hartree convolution, and trace-norm commutator bound -/

/-- **Von Neumann equation for pure states**: if `u'(t) = -i H u(t)` with bounded self-adjoint `H`,
then `d/dt |u(t)⟩⟨u(t)| = -i [H, |u(t)⟩⟨u(t)|]` in operator norm. -/
theorem vonNeumann_pureState_deriv {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {H : ℋ →L[ℂ] ℋ} (hsa : H.adjoint = H) {u : ℝ → ℋ} {t : ℝ}
    (hu : HasDerivAt u (-Complex.I • H (u t)) t) :
    HasDerivAt (fun s => pureState (u s))
      (-Complex.I • (H ∘L pureState (u t) - pureState (u t) ∘L H)) t := by
  let B : ℋ →L[ℝ] ℋ →L[ℝ] (ℋ →L[ℂ] ℋ) :=
    LinearMap.mkContinuous₂
      { toFun := fun x =>
          { toFun := fun y => rankOneCLM x y
            map_add' := fun y₁ y₂ => by
              ext v; simp [rankOneCLM_apply, inner_add_left, add_smul]
            map_smul' := fun r y => by
              ext v
              simp only [rankOneCLM_apply, RingHom.id_apply]
              rw [show r • y = ((r : ℂ) • y) from (Complex.coe_smul r y).symm,
                inner_smul_left, Complex.conj_ofReal, mul_smul]
              exact (Complex.coe_smul r _).symm }
        map_add' := fun x₁ x₂ => by
          ext y v; simp [rankOneCLM_apply, smul_add]
        map_smul' := fun r x => by
          ext y v
          simp only [rankOneCLM_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [show r • x = ((r : ℂ) • x) from (Complex.coe_smul r x).symm, smul_comm]
          exact (Complex.coe_smul r _).symm }
      1 (fun x y => by
        change ‖rankOneCLM x y‖ ≤ 1 * ‖x‖ * ‖y‖
        rw [norm_rankOneCLM, one_mul])
  have hB : HasDerivAt (fun s => B (u s) (u s))
      (B (u t) (-Complex.I • H (u t)) + B (-Complex.I • H (u t)) (u t)) t := by
    have h1 := (B.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hu
    simpa [add_comm] using h1
  refine hB.congr_deriv ?_
  ext v
  change ⟪-Complex.I • H (u t), v⟫_ℂ • u t + ⟪u t, v⟫_ℂ • (-Complex.I • H (u t)) =
    -Complex.I • (H (⟪u t, v⟫_ℂ • u t) - ⟪u t, H v⟫_ℂ • u t)
  rw [inner_smul_left, map_neg, Complex.conj_I, neg_neg,
    show ⟪H (u t), v⟫_ℂ = ⟪u t, H v⟫_ℂ by rw [← ContinuousLinearMap.adjoint_inner_right, hsa],
    map_smul, smul_sub, smul_smul, smul_smul, smul_smul]
  rw [sub_eq_add_neg, add_comm, ← neg_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Classical Hartree convolution potential `(V * |φ|²)(x) = ∫ V(x - y) ‖φ(y)‖² dy`. -/
def hartreeConv {n : ℕ} (V : Rn n → ℝ) (φ : Rn n → ℂ) (x : Rn n) : ℝ :=
  ∫ y : Rn n, V (x - y) * ‖φ y‖ ^ 2

/-- Uniform bound on the Hartree potential: `|(V * |φ|²)(x)| ≤ C_V ∫ ‖φ‖²`. -/
theorem abs_hartreeConv_le {n : ℕ} {V : Rn n → ℝ} {C_V : ℝ} (hC : 0 ≤ C_V)
    (hV : ∀ z : Rn n, |V z| ≤ C_V) {φ : Rn n → ℂ}
    (hφ : Integrable (fun y : Rn n => ‖φ y‖ ^ 2) volume) (x : Rn n) :
    |hartreeConv V φ x| ≤ C_V * ∫ y : Rn n, ‖φ y‖ ^ 2 := by
  unfold hartreeConv
  calc |∫ y : Rn n, V (x - y) * ‖φ y‖ ^ 2|
      ≤ ∫ y : Rn n, |V (x - y) * ‖φ y‖ ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ y : Rn n, C_V * ‖φ y‖ ^ 2 := by
        by_cases hint : Integrable (fun y : Rn n => |V (x - y) * ‖φ y‖ ^ 2|) volume
        · refine integral_mono hint (hφ.const_mul C_V) fun y => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖φ y‖)]
          exact mul_le_mul_of_nonneg_right (hV _) (sq_nonneg _)
        · rw [integral_undef hint]
          exact integral_nonneg fun y => mul_nonneg hC (sq_nonneg _)
    _ = C_V * ∫ y : Rn n, ‖φ y‖ ^ 2 := integral_const_mul _ _

/-- Triangle inequality for the Schatten-1 trace norm:
`traceNorm (T₁ + T₂) ≤ traceNorm T₁ + traceNorm T₂`. -/
theorem traceNorm_add_le_aux {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {T₁ T₂ : ℋ →L[ℂ] ℋ} (hT₁ : IsTraceClass T₁) (hT₂ : IsTraceClass T₂) :
    traceNorm (T₁ + T₂) ≤ traceNorm T₁ + traceNorm T₂ := by
  have hfact_le : ∀ {K₁ K₂ : Type u} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
      [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
      (A₁ : K₁ →L[ℂ] ℋ) (B₁ : ℋ →L[ℂ] K₁) (A₂ : K₂ →L[ℂ] ℋ) (B₂ : ℋ →L[ℂ] K₂),
      IsHilbertSchmidt A₁ → IsHilbertSchmidt B₁ → IsHilbertSchmidt A₂ → IsHilbertSchmidt B₂ →
      traceNorm (A₁ ∘L B₁ + A₂ ∘L B₂) ≤ hsNorm A₁ * hsNorm B₁ + hsNorm A₂ * hsNorm B₂ := by
    intro K₁ K₂ _ _ _ _ _ _ A₁ B₁ A₂ B₂ hA₁ hB₁ hA₂ hB₂
    -- Direct sum Hilbert space `WithLp 2 (K₁ × K₂)` with balanced scaling.
    let K := WithLp 2 (K₁ × K₂)
    have hbal : ∀ {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
        (A : L →L[ℂ] ℋ) (B : ℋ →L[ℂ] L), IsHilbertSchmidt A → IsHilbertSchmidt B →
        ∃ (A' : L →L[ℂ] ℋ) (B' : ℋ →L[ℂ] L),
          A' ∘L B' = A ∘L B ∧ IsHilbertSchmidt A' ∧ IsHilbertSchmidt B' ∧
          hsNorm A' ^ 2 = hsNorm A * hsNorm B ∧ hsNorm B' ^ 2 = hsNorm A * hsNorm B := by
      intro L _ _ _ A B hA hB
      by_cases h0 : hsNorm A = 0 ∨ hsNorm B = 0
      · rcases h0 with hA0 | hB0
        · have hAeq : A = 0 := by
            have := norm_le_hsNorm hA; rw [hA0] at this; exact norm_le_zero_iff.mp this
          exact ⟨0, 0, by simp [hAeq], isHilbertSchmidt_zero, isHilbertSchmidt_zero,
            by simp [hA0], by simp [hA0]⟩
        · have hBeq : B = 0 := by
            have := norm_le_hsNorm hB; rw [hB0] at this; exact norm_le_zero_iff.mp this
          exact ⟨0, 0, by simp [hBeq], isHilbertSchmidt_zero, isHilbertSchmidt_zero,
            by simp [hB0], by simp [hB0]⟩
      · push Not at h0
        have hAp : 0 < hsNorm A := lt_of_le_of_ne (hsNorm_nonneg A) (Ne.symm h0.1)
        have hBp : 0 < hsNorm B := lt_of_le_of_ne (hsNorm_nonneg B) (Ne.symm h0.2)
        set c : ℝ := Real.sqrt (hsNorm B / hsNorm A)
        have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hBp hAp)
        refine ⟨(c : ℂ) • A, ((c⁻¹ : ℝ) : ℂ) • B, ?_, hA.smul _, hB.smul _, ?_, ?_⟩
        · ext v
          change (c : ℂ) • A (((c⁻¹ : ℝ) : ℂ) • B v) = A (B v)
          rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',
            Complex.ofReal_one, one_smul]
        · rw [hsNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow,
            Real.sq_sqrt (div_pos hBp hAp).le]
          field_simp [hAp.ne']
        · rw [hsNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
            mul_pow, inv_pow, Real.sq_sqrt (div_pos hBp hAp).le]
          field_simp [hBp.ne']
    obtain ⟨A₁', B₁', hcomp₁, hA₁', hB₁', hA₁s, hB₁s⟩ := hbal A₁ B₁ hA₁ hB₁
    obtain ⟨A₂', B₂', hcomp₂, hA₂', hB₂', hA₂s, hB₂s⟩ := hbal A₂ B₂ hA₂ hB₂
    let p1 : K →L[ℂ] K₁ :=
      { toFun := fun x => x.fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        cont := continuous_fst.comp (WithLp.prod_continuous_ofLp 2 K₁ K₂) }
    let p2 : K →L[ℂ] K₂ :=
      { toFun := fun x => x.snd, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        cont := continuous_snd.comp (WithLp.prod_continuous_ofLp 2 K₁ K₂) }
    let i1 : K₁ →L[ℂ] K :=
      { toFun := fun x => WithLp.toLp 2 (x, 0)
        map_add' := fun x y => by
          rw [← WithLp.toLp_add]; simp
        map_smul' := fun c x => by
          rw [← WithLp.toLp_smul]; simp
        cont := (WithLp.prod_continuous_toLp 2 K₁ K₂).comp (continuous_id.prodMk continuous_const) }
    let i2 : K₂ →L[ℂ] K :=
      { toFun := fun x => WithLp.toLp 2 (0, x)
        map_add' := fun x y => by
          rw [← WithLp.toLp_add]; simp
        map_smul' := fun c x => by
          rw [← WithLp.toLp_smul]; simp
        cont := (WithLp.prod_continuous_toLp 2 K₁ K₂).comp (continuous_const.prodMk continuous_id) }
    let A : K →L[ℂ] ℋ := A₁' ∘L p1 + A₂' ∘L p2
    let B : ℋ →L[ℂ] K := i1 ∘L B₁' + i2 ∘L B₂'
    have hp11 : ∀ x : K₁, p1 (i1 x) = x := fun _ => rfl
    have hp12 : ∀ y : K₂, p1 (i2 y) = 0 := fun _ => rfl
    have hp21 : ∀ x : K₁, p2 (i1 x) = 0 := fun _ => rfl
    have hp22 : ∀ y : K₂, p2 (i2 y) = y := fun _ => rfl
    have hAB : A ∘L B = A₁ ∘L B₁ + A₂ ∘L B₂ := by
      rw [← hcomp₁, ← hcomp₂]; ext v
      change A₁' (p1 (i1 (B₁' v) + i2 (B₂' v))) + A₂' (p2 (i1 (B₁' v) + i2 (B₂' v))) =
        A₁' (B₁' v) + A₂' (B₂' v)
      rw [p1.map_add, p2.map_add, hp11, hp12, hp21, hp22, add_zero, zero_add]
    have hA_hs : IsHilbertSchmidt A := (hA₁'.comp_right p1).add (hA₂'.comp_right p2)
    have hB_hs : IsHilbertSchmidt B := (hB₁'.comp_left i1).add (hB₂'.comp_left i2)
    have hA_norm : hsNorm A ^ 2 ≤ hsNorm A₁ * hsNorm B₁ + hsNorm A₂ * hsNorm B₂ := by
      classical
      let b1 := chosenBasis K₁
      let b2 := chosenBasis K₂
      let f : basisIdx K₁ ⊕ basisIdx K₂ → K :=
        Sum.elim (fun i => i1 (b1 i)) (fun j => i2 (b2 j))
      have hON : Orthonormal ℂ f := by
        rw [orthonormal_iff_ite]
        rintro (i | i) (j | j)
        · change ⟪WithLp.toLp 2 (b1 i, (0 : K₂)), WithLp.toLp 2 (b1 j, 0)⟫_ℂ = _
          rw [WithLp.prod_inner_apply]
          simpa using orthonormal_iff_ite.mp b1.orthonormal i j
        · change ⟪WithLp.toLp 2 (b1 i, (0 : K₂)), WithLp.toLp 2 ((0 : K₁), b2 j)⟫_ℂ = _
          rw [WithLp.prod_inner_apply]; simp
        · change ⟪WithLp.toLp 2 ((0 : K₁), b2 i), WithLp.toLp 2 (b1 j, (0 : K₂))⟫_ℂ = _
          rw [WithLp.prod_inner_apply]; simp
        · change ⟪WithLp.toLp 2 ((0 : K₁), b2 i), WithLp.toLp 2 (0, b2 j)⟫_ℂ = _
          rw [WithLp.prod_inner_apply]
          simpa using orthonormal_iff_ite.mp b2.orthonormal i j
      have hspan : ⊤ ≤ (Submodule.span ℂ (Set.range f)).topologicalClosure := by
        intro x _
        have hdecomp : x = i1 x.fst + i2 x.snd := by
          apply WithLp.ofLp_injective 2
          change x.ofLp =
            (WithLp.toLp 2 (x.ofLp.1, (0 : K₂)) + WithLp.toLp 2 ((0 : K₁), x.ofLp.2)).ofLp
          rw [WithLp.ofLp_add]; ext <;> simp
        rw [hdecomp]
        refine Submodule.add_mem _ ?_ ?_
        · exact mem_closure_of_tendsto (i1.hasSum (b1.hasSum_repr x.fst)) (Eventually.of_forall
            fun s => Submodule.sum_mem _ fun i _ => by
              have hm : f (Sum.inl i) ∈ Submodule.span ℂ (Set.range f) :=
                Submodule.subset_span (Set.mem_range_self (Sum.inl i))
              simpa [f, map_smul] using Submodule.smul_mem _ (b1.repr x.fst i) hm)
        · exact mem_closure_of_tendsto (i2.hasSum (b2.hasSum_repr x.snd)) (Eventually.of_forall
            fun s => Submodule.sum_mem _ fun j _ => by
              have hm : f (Sum.inr j) ∈ Submodule.span ℂ (Set.range f) :=
                Submodule.subset_span (Set.mem_range_self (Sum.inr j))
              simpa [f, map_smul] using Submodule.smul_mem _ (b2.repr x.snd j) hm)
      let bK := HilbertBasis.mk hON hspan
      rw [hsNorm_sq_eq_tsum hA_hs bK]
      have hsum_split := Summable.tsum_sum
        ((hA_hs.summable_basis bK).comp_injective Sum.inl_injective)
        ((hA_hs.summable_basis bK).comp_injective Sum.inr_injective)
      have hinl : (fun i => ‖A (bK (Sum.inl i))‖ ^ 2) = fun i => ‖A₁' (b1 i)‖ ^ 2 := by
        ext i
        have h1 : A (bK (Sum.inl i)) = A₁' (b1 i) := by
          rw [show bK (Sum.inl i) = i1 (b1 i) from congrFun (HilbertBasis.coe_mk hON hspan) _]
          change A₁' (p1 (i1 (b1 i))) + A₂' (p2 (i1 (b1 i))) = A₁' (b1 i)
          rw [hp11, hp21, map_zero, add_zero]
        rw [h1]
      have hinr : (fun j => ‖A (bK (Sum.inr j))‖ ^ 2) = fun j => ‖A₂' (b2 j)‖ ^ 2 := by
        ext j
        have h2 : A (bK (Sum.inr j)) = A₂' (b2 j) := by
          rw [show bK (Sum.inr j) = i2 (b2 j) from congrFun (HilbertBasis.coe_mk hON hspan) _]
          change A₁' (p1 (i2 (b2 j))) + A₂' (p2 (i2 (b2 j))) = A₂' (b2 j)
          rw [hp12, hp22, map_zero, zero_add]
        rw [h2]
      rw [hsum_split, hinl, hinr, ← hsNorm_sq_eq_tsum hA₁' b1, ← hsNorm_sq_eq_tsum hA₂' b2,
        hA₁s, hA₂s]
    have hB_norm : hsNorm B ^ 2 ≤ hsNorm A₁ * hsNorm B₁ + hsNorm A₂ * hsNorm B₂ := by
      rw [hsNorm_sq_eq_tsum hB_hs (chosenBasis ℋ)]
      have heq : (fun i => ‖B (chosenBasis ℋ i)‖ ^ 2) =
          fun i => ‖B₁' (chosenBasis ℋ i)‖ ^ 2 + ‖B₂' (chosenBasis ℋ i)‖ ^ 2 := by
        ext i
        have hBi : B (chosenBasis ℋ i) =
            WithLp.toLp 2 (B₁' (chosenBasis ℋ i), B₂' (chosenBasis ℋ i)) := by
          apply WithLp.ofLp_injective 2
          change (WithLp.toLp 2 (B₁' (chosenBasis ℋ i), (0 : K₂)) +
              WithLp.toLp 2 ((0 : K₁), B₂' (chosenBasis ℋ i))).ofLp = _
          rw [WithLp.ofLp_add]; simp
        rw [hBi, WithLp.prod_norm_sq_eq_of_L2]; rfl
      rw [heq, (hB₁'.summable_basis _).tsum_add (hB₂'.summable_basis _),
        ← hsNorm_sq_eq_tsum hB₁' _, ← hsNorm_sq_eq_tsum hB₂' _, hB₁s, hB₂s]
    calc traceNorm (A₁ ∘L B₁ + A₂ ∘L B₂)
        = traceNorm (A ∘L B) := by rw [hAB]
      _ ≤ hsNorm A * hsNorm B := traceNorm_comp_hs_le hA_hs hB_hs
      _ ≤ hsNorm A₁ * hsNorm B₁ + hsNorm A₂ * hsNorm B₂ := by
          have hS : 0 ≤ hsNorm A₁ * hsNorm B₁ + hsNorm A₂ * hsNorm B₂ :=
            add_nonneg (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
              (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
          have h1 : hsNorm A ≤ Real.sqrt (hsNorm A₁ * hsNorm B₁ + hsNorm A₂ * hsNorm B₂) :=
            Real.le_sqrt_of_sq_le hA_norm
          have h2 : hsNorm B ≤ Real.sqrt (hsNorm A₁ * hsNorm B₁ + hsNorm A₂ * hsNorm B₂) :=
            Real.le_sqrt_of_sq_le hB_norm
          calc hsNorm A * hsNorm B
              ≤ Real.sqrt (hsNorm A₁ * hsNorm B₁ + hsNorm A₂ * hsNorm B₂) *
                  Real.sqrt (hsNorm A₁ * hsNorm B₁ + hsNorm A₂ * hsNorm B₂) :=
                mul_le_mul h1 h2 (hsNorm_nonneg B) (Real.sqrt_nonneg _)
            _ = hsNorm A₁ * hsNorm B₁ + hsNorm A₂ * hsNorm B₂ := Real.mul_self_sqrt hS
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hbdd : ∀ T : ℋ →L[ℂ] ℋ, BddBelow {r : ℝ | ∃ (K : Type u) (_ : NormedAddCommGroup K)
      (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (A : K →L[ℂ] ℋ) (B : ℋ →L[ℂ] K),
      IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧ T = A ∘L B ∧ r = hsNorm A * hsNorm B} :=
    fun _ => ⟨0, fun _ ⟨_, _, _, _, _, _, _, _, _, hr⟩ =>
      hr ▸ mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)⟩
  have hne₁ : {r : ℝ | ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (A : K →L[ℂ] ℋ) (B : ℋ →L[ℂ] K),
      IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧ T₁ = A ∘L B ∧
      r = hsNorm A * hsNorm B}.Nonempty := by
    obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT₁
    exact ⟨_, K, inferInstance, inferInstance, inferInstance, A, B, hA, hB, rfl, rfl⟩
  have hne₂ : {r : ℝ | ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (A : K →L[ℂ] ℋ) (B : ℋ →L[ℂ] K),
      IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧ T₂ = A ∘L B ∧
      r = hsNorm A * hsNorm B}.Nonempty := by
    obtain ⟨K, _, _, _, A, B, hA, hB, rfl⟩ := hT₂
    exact ⟨_, K, inferInstance, inferInstance, inferInstance, A, B, hA, hB, rfl, rfl⟩
  obtain ⟨r₁, ⟨K₁, _, _, _, A₁, B₁, hA₁, hB₁, hT₁eq, rfl⟩, hr₁⟩ :=
    exists_lt_of_csInf_lt hne₁ (lt_add_of_pos_right (traceNorm T₁) (half_pos hε))
  obtain ⟨r₂, ⟨K₂, _, _, _, A₂, B₂, hA₂, hB₂, hT₂eq, rfl⟩, hr₂⟩ :=
    exists_lt_of_csInf_lt hne₂ (lt_add_of_pos_right (traceNorm T₂) (half_pos hε))
  have h := hfact_le A₁ B₁ A₂ B₂ hA₁ hB₁ hA₂ hB₂
  rw [← hT₁eq, ← hT₂eq] at h
  linarith

/-- Trace-norm commutator bound: `‖[A, T]‖₁ ≤ 2 ‖A‖ ‖T‖₁`. -/
theorem traceNorm_commutator_le {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (A : ℋ →L[ℂ] ℋ) {T : ℋ →L[ℂ] ℋ} (hT : IsTraceClass T) :
    traceNorm (A ∘L T - T ∘L A) ≤ 2 * ‖A‖ * traceNorm T := by
  have hR : traceNorm (T ∘L A) ≤ ‖A‖ * traceNorm T := by
    by_cases hA : ‖A‖ = 0
    · have hA0 : A = 0 := norm_eq_zero.mp hA
      subst hA0
      simp only [comp_zero, norm_zero, zero_mul]
      simpa using traceNorm_comp_hs_le (isHilbertSchmidt_zero (H₁ := ℋ) (H₂ := ℋ))
        (isHilbertSchmidt_zero (H₁ := ℋ) (H₂ := ℋ))
    have hAp : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)
    refine (div_le_iff₀' hAp).mp (le_csInf ?_ ?_)
    · obtain ⟨K, _, _, _, X, Y, hX, hY, rfl⟩ := hT
      exact ⟨_, K, inferInstance, inferInstance, inferInstance, X, Y, hX, hY, rfl, rfl⟩
    · rintro _ ⟨K, _, _, _, X, Y, hX, hY, rfl, rfl⟩
      rw [div_le_iff₀' hAp]
      calc traceNorm (X ∘L (Y ∘L A))
          ≤ hsNorm X * hsNorm (Y ∘L A) := traceNorm_comp_hs_le hX (hY.comp_right A)
        _ ≤ hsNorm X * (hsNorm Y * ‖A‖) :=
            mul_le_mul_of_nonneg_left (hsNorm_comp_right_le hY A) (hsNorm_nonneg X)
        _ = ‖A‖ * (hsNorm X * hsNorm Y) := by ring
  have hL : traceNorm (A ∘L T) ≤ ‖A‖ * traceNorm T := traceNorm_comp_left_le A hT
  have hsub : traceNorm (A ∘L T - T ∘L A) ≤ traceNorm (A ∘L T) + traceNorm (T ∘L A) := by
    have hneg : traceNorm (-(T ∘L A)) ≤ traceNorm (T ∘L A) := by
      have : -(T ∘L A) = (-1 : ℋ →L[ℂ] ℋ) ∘L (T ∘L A) := by ext v; simp
      rw [this]
      calc traceNorm ((-1 : ℋ →L[ℂ] ℋ) ∘L (T ∘L A))
          ≤ ‖(-1 : ℋ →L[ℂ] ℋ)‖ * traceNorm (T ∘L A) := traceNorm_comp_left_le _ (hT.comp_right A)
        _ ≤ 1 * traceNorm (T ∘L A) :=
            mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp)
              (traceNorm_nonneg _)
        _ = traceNorm (T ∘L A) := one_mul _
    rw [sub_eq_add_neg]
    exact (traceNorm_add_le_aux (hT.comp_left A) (hT.comp_right A).neg).trans (by linarith)
  linarith

end BotgeQuantum3Lean.Nonlinear
