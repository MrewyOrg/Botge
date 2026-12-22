/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.CurvedKahlerIdentities

/-!
# Curved Dolbeault Hodge decomposition, Hodge numbers, and Hodge symmetry

For any uniformly elliptic `ℤ^{2m}`-periodic smooth Hermitian Kähler metric `g` on `(𝕋^{2m}, J₀)`:

* `curvedComplexHarmonic g k := LinearMap.ker (curvedSmoothLaplacian g k)`, equivalences with
  `d = d*_g = 0`, `∂̄ = ∂̄*_g = 0`, and `∂ = ∂*_g = 0`, finite-dimensionality, de Rham isomorphism,
  and Betti numbers `(2 * m).choose k`.
* `cSmoothCurvedHarmProj g k` and `cSmoothCurvedGreen g k`, the smooth curved Hodge identity,
  uniqueness, and the universal commutation theorem `cSmoothCurvedHarmProj_green_comm` with
  corollaries for `∂`, `∂̄`, `∂*_g`, `∂̄*_g`, `L_g`, `Λ_g`, and `cSmoothProjPQ`.
* `curvedHarmonicPQ g p q`, exact unique `L²_g`-orthogonal smooth Dolbeault Hodge decomposition
  (`curvedSmoothDolbeaultHodge_decomp`), `curvedDolbeaultEquivHarmonic`, metric-independent Hodge
  numbers `h^{p,q}_g = m.choose p * m.choose q`, Hodge `(p, q)`-decomposition of
  `Complexify (SmoothDeRham (2 * m) k)`, and Hodge symmetry `curvedHodgeSymmetryEquiv`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part 1: Curved complex harmonic forms, Green's operator, and commutation -/

/-- Space of smooth `Δ_g`-harmonic complex `k`-forms on `(𝕋^{2m}, J₀, g)`. -/
def curvedComplexHarmonic {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    Submodule ℂ (ComplexSmoothForm m k) :=
  LinearMap.ker (curvedSmoothLaplacian g k)

theorem curvedSmoothInner_re_nonneg {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m k) :
    0 ≤ (curvedSmoothInner g k ω ω).re := by
  rw [curvedSmoothInner_eq_curvedL2, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

private theorem curvedSmoothInner_self_eq_zero_of_re {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m k) (h : (curvedSmoothInner g k ω ω).re = 0) :
    curvedSmoothInner g k ω ω = 0 := by
  rw [curvedSmoothInner_eq_curvedL2, inner_self_eq_norm_sq_to_K] at h ⊢
  have hn : ‖curvedSmoothToComplexL2 g k ω‖ ^ 2 = 0 := by
    simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using h
  rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hn]; simp

theorem curvedSmoothInner_add_eq_zero_iff {m : ℕ} (g : SmoothKahlerMetric m)
    {k₁ k₂ : ℕ} (u : ComplexSmoothForm m k₁) (v : ComplexSmoothForm m k₂) :
    curvedSmoothInner g k₁ u u + curvedSmoothInner g k₂ v v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    rw [Complex.add_re, Complex.zero_re] at hre
    have h1 := curvedSmoothInner_re_nonneg g u
    have h2 := curvedSmoothInner_re_nonneg g v
    exact ⟨(curvedSmoothInner_self_eq_zero_iff g k₁ u).mp
        (curvedSmoothInner_self_eq_zero_of_re g u (by linarith)),
      (curvedSmoothInner_self_eq_zero_iff g k₂ v).mp
        (curvedSmoothInner_self_eq_zero_of_re g v (by linarith))⟩
  · rintro ⟨rfl, rfl⟩
    simp [curvedSmoothInner_eq_curvedL2]

theorem mem_curvedComplexHarmonic_iff_d_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    ω ∈ curvedComplexHarmonic g 0 ↔ cSmoothD m 0 ω = 0 := by
  change curvedSmoothLaplacian g 0 ω = 0 ↔ _
  constructor
  · intro h
    have hi : curvedSmoothInner g 0 (curvedSmoothLaplacian g 0 ω) ω = 0 := by
      rw [h, curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left]
    rw [curvedSmoothLaplacian_zero, ← curvedSmoothInner_conj_symm,
      ← cSmoothCurvedCodiff_adjoint, curvedSmoothInner_conj_symm] at hi
    exact (curvedSmoothInner_self_eq_zero_iff g 1 _).mp hi
  · intro h; rw [curvedSmoothLaplacian_zero, h, map_zero]

theorem mem_curvedComplexHarmonic_iff_d_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    ω ∈ curvedComplexHarmonic g (k + 1) ↔
      cSmoothD m (k + 1) ω = 0 ∧ cSmoothCurvedCodiff g k ω = 0 := by
  change curvedSmoothLaplacian g (k + 1) ω = 0 ↔ _
  constructor
  · intro h
    have hi : curvedSmoothInner g (k + 1) (curvedSmoothLaplacian g (k + 1) ω) ω = 0 := by
      rw [h, curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left]
    rw [curvedSmoothLaplacian_succ, curvedSmoothInner_add_left] at hi
    have ht1 : curvedSmoothInner g (k + 1) (cSmoothD m k (cSmoothCurvedCodiff g k ω)) ω =
        curvedSmoothInner g k (cSmoothCurvedCodiff g k ω) (cSmoothCurvedCodiff g k ω) :=
      cSmoothCurvedCodiff_adjoint g k _ ω
    have ht2 : curvedSmoothInner g (k + 1)
          (cSmoothCurvedCodiff g (k + 1) (cSmoothD m (k + 1) ω)) ω =
        curvedSmoothInner g (k + 2) (cSmoothD m (k + 1) ω) (cSmoothD m (k + 1) ω) := by
      rw [← curvedSmoothInner_conj_symm, ← cSmoothCurvedCodiff_adjoint,
        curvedSmoothInner_conj_symm]
    rw [ht1, ht2] at hi
    exact ((curvedSmoothInner_add_eq_zero_iff g _ _).mp hi).symm
  · rintro ⟨hd, hds⟩; rw [curvedSmoothLaplacian_succ, hd, hds, map_zero, map_zero, add_zero]

theorem mem_curvedComplexHarmonic_iff_delBar_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    ω ∈ curvedComplexHarmonic g 0 ↔ smoothDelBar m 0 ω = 0 := by
  change curvedSmoothLaplacian g 0 ω = 0 ↔ _
  rw [curvedSmoothLaplacian_eq_two_delBar, smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)]
  constructor
  · intro h
    have hi : curvedSmoothInner g 0 (curvedSmoothDelBarLaplacian g 0 ω) ω = 0 := by
      rw [h, curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left]
    rw [curvedSmoothDelBarLaplacian_zero, ← curvedSmoothInner_conj_symm,
      ← curvedSmoothDelBarStar_adjoint, curvedSmoothInner_conj_symm] at hi
    exact (curvedSmoothInner_self_eq_zero_iff g 1 _).mp hi
  · intro h; rw [curvedSmoothDelBarLaplacian_zero, h, map_zero]

theorem mem_curvedComplexHarmonic_iff_delBar_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    ω ∈ curvedComplexHarmonic g (k + 1) ↔
      smoothDelBar m (k + 1) ω = 0 ∧ curvedSmoothDelBarStar g k ω = 0 := by
  change curvedSmoothLaplacian g (k + 1) ω = 0 ↔ _
  rw [curvedSmoothLaplacian_eq_two_delBar, smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)]
  constructor
  · intro h
    have hi : curvedSmoothInner g (k + 1) (curvedSmoothDelBarLaplacian g (k + 1) ω) ω = 0 := by
      rw [h, curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left]
    rw [curvedSmoothDelBarLaplacian_succ, curvedSmoothInner_add_left] at hi
    have ht1 : curvedSmoothInner g (k + 1) (smoothDelBar m k (curvedSmoothDelBarStar g k ω)) ω =
        curvedSmoothInner g k (curvedSmoothDelBarStar g k ω) (curvedSmoothDelBarStar g k ω) :=
      curvedSmoothDelBarStar_adjoint g k _ ω
    have ht2 : curvedSmoothInner g (k + 1)
          (curvedSmoothDelBarStar g (k + 1) (smoothDelBar m (k + 1) ω)) ω =
        curvedSmoothInner g (k + 2) (smoothDelBar m (k + 1) ω) (smoothDelBar m (k + 1) ω) := by
      rw [← curvedSmoothInner_conj_symm, ← curvedSmoothDelBarStar_adjoint,
        curvedSmoothInner_conj_symm]
    rw [ht1, ht2] at hi
    exact ((curvedSmoothInner_add_eq_zero_iff g _ _).mp hi).symm
  · rintro ⟨hd, hds⟩
    rw [curvedSmoothDelBarLaplacian_succ, hd, hds, map_zero, map_zero, add_zero]

theorem mem_curvedComplexHarmonic_iff_del_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    ω ∈ curvedComplexHarmonic g 0 ↔ smoothDel m 0 ω = 0 := by
  change curvedSmoothLaplacian g 0 ω = 0 ↔ _
  rw [curvedSmoothLaplacian_eq_two_del, smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)]
  constructor
  · intro h
    have hi : curvedSmoothInner g 0 (curvedSmoothDelLaplacian g 0 ω) ω = 0 := by
      rw [h, curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left]
    rw [curvedSmoothDelLaplacian_zero, ← curvedSmoothInner_conj_symm,
      ← curvedSmoothDelStar_adjoint, curvedSmoothInner_conj_symm] at hi
    exact (curvedSmoothInner_self_eq_zero_iff g 1 _).mp hi
  · intro h; rw [curvedSmoothDelLaplacian_zero, h, map_zero]

theorem mem_curvedComplexHarmonic_iff_del_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    ω ∈ curvedComplexHarmonic g (k + 1) ↔
      smoothDel m (k + 1) ω = 0 ∧ curvedSmoothDelStar g k ω = 0 := by
  change curvedSmoothLaplacian g (k + 1) ω = 0 ↔ _
  rw [curvedSmoothLaplacian_eq_two_del, smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)]
  constructor
  · intro h
    have hi : curvedSmoothInner g (k + 1) (curvedSmoothDelLaplacian g (k + 1) ω) ω = 0 := by
      rw [h, curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left]
    rw [curvedSmoothDelLaplacian_succ, curvedSmoothInner_add_left] at hi
    have ht1 : curvedSmoothInner g (k + 1) (smoothDel m k (curvedSmoothDelStar g k ω)) ω =
        curvedSmoothInner g k (curvedSmoothDelStar g k ω) (curvedSmoothDelStar g k ω) :=
      curvedSmoothDelStar_adjoint g k _ ω
    have ht2 : curvedSmoothInner g (k + 1)
          (curvedSmoothDelStar g (k + 1) (smoothDel m (k + 1) ω)) ω =
        curvedSmoothInner g (k + 2) (smoothDel m (k + 1) ω) (smoothDel m (k + 1) ω) := by
      rw [← curvedSmoothInner_conj_symm, ← curvedSmoothDelStar_adjoint,
        curvedSmoothInner_conj_symm]
    rw [ht1, ht2] at hi
    exact ((curvedSmoothInner_add_eq_zero_iff g _ _).mp hi).symm
  · rintro ⟨hd, hds⟩
    rw [curvedSmoothDelLaplacian_succ, hd, hds, map_zero, map_zero, add_zero]

theorem complexSmoothForm_subsingleton_of_gt {m k : ℕ} (hk : 2 * m < k) :
    Subsingleton (ComplexSmoothForm m k) := by
  have hI : IsEmpty (FormIdx (2 * m) k) := ⟨fun I => by
    have h1 : I.val.card ≤ 2 * m := by simpa using Finset.card_le_univ I.val
    have h2 : I.val.card = k := I.prop
    omega⟩
  exact ⟨fun a b => Complexify.ext (funext fun I => isEmptyElim I)
    (funext fun I => isEmptyElim I)⟩

theorem curvedComplexHarmonic_subsingleton_of_gt {m k : ℕ} (g : SmoothKahlerMetric m)
    (hk : 2 * m < k) : Subsingleton (curvedComplexHarmonic g k) :=
  haveI := complexSmoothForm_subsingleton_of_gt hk
  inferInstance

theorem cSmoothD_eq_pair {m k : ℕ} (ω : ComplexSmoothForm m k) :
    cSmoothD m k ω = ⟨smoothD (2 * m) k ω.re, smoothD (2 * m) k ω.im⟩ :=
  complexSmoothCoeff_ext fun ν => by rw [cSmoothD_eq_complexify_smoothD]; rfl

theorem mem_curvedComplexHarmonic_iff_re_im {m : ℕ} (g : SmoothKahlerMetric m)
    (k : Fin (2 * m + 1)) (ω : ComplexSmoothForm m k.1) :
    ω ∈ curvedComplexHarmonic g k.1 ↔
      ω.re ∈ curvedSmoothHarmonic g.toSmoothMetric k ∧
      ω.im ∈ curvedSmoothHarmonic g.toSmoothMetric k := by
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    rw [mem_curvedComplexHarmonic_iff_d_zero, cSmoothD_eq_pair]
    change (⟨smoothD (2 * m) 0 ω.re, smoothD (2 * m) 0 ω.im⟩ : ComplexSmoothForm m 1) = 0 ↔ _
    constructor
    · intro h
      exact ⟨⟨LinearMap.mem_ker.mpr (congrArg Complexify.re h), rfl⟩,
        ⟨LinearMap.mem_ker.mpr (congrArg Complexify.im h), rfl⟩⟩
    · rintro ⟨⟨hr, _⟩, ⟨hi, _⟩⟩
      exact Complexify.ext (LinearMap.mem_ker.mp hr) (LinearMap.mem_ker.mp hi)
  | succ k' =>
    rw [mem_curvedComplexHarmonic_iff_d_succ, cSmoothD_eq_pair]
    change (⟨smoothD (2 * m) (k' + 1) ω.re, smoothD (2 * m) (k' + 1) ω.im⟩ :
        ComplexSmoothForm m (k' + 2)) = 0 ∧
      (⟨curvedSmoothCodiffAll g.toSmoothMetric k' ω.re,
        curvedSmoothCodiffAll g.toSmoothMetric k' ω.im⟩ : ComplexSmoothForm m k') = 0 ↔ _
    constructor
    · rintro ⟨hd, hds⟩
      exact ⟨⟨LinearMap.mem_ker.mpr (congrArg Complexify.re hd),
          LinearMap.mem_ker.mpr (congrArg Complexify.re hds)⟩,
        ⟨LinearMap.mem_ker.mpr (congrArg Complexify.im hd),
          LinearMap.mem_ker.mpr (congrArg Complexify.im hds)⟩⟩
    · rintro ⟨⟨hrd, hrds⟩, ⟨hid, hids⟩⟩
      exact ⟨Complexify.ext (LinearMap.mem_ker.mp hrd) (LinearMap.mem_ker.mp hid),
        Complexify.ext (LinearMap.mem_ker.mp hrds) (LinearMap.mem_ker.mp hids)⟩

/-- `ℂ`-linear equivalence `curvedComplexHarmonic g k ≃ₗ[ℂ] Complexify (curvedSmoothHarmonic)`. -/
def curvedComplexHarmonicEquivComplexify {m : ℕ} (g : SmoothKahlerMetric m)
    (k : Fin (2 * m + 1)) :
    curvedComplexHarmonic g k.1 ≃ₗ[ℂ] Complexify (curvedSmoothHarmonic g.toSmoothMetric k) where
  toFun ω := ⟨⟨ω.1.re, ((mem_curvedComplexHarmonic_iff_re_im g k ω.1).mp ω.2).1⟩,
    ⟨ω.1.im, ((mem_curvedComplexHarmonic_iff_re_im g k ω.1).mp ω.2).2⟩⟩
  invFun h := ⟨⟨h.re.1, h.im.1⟩,
    (mem_curvedComplexHarmonic_iff_re_im g k ⟨h.re.1, h.im.1⟩).mpr ⟨h.re.2, h.im.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem curvedSmoothHarmonic_finiteDimensional {m : ℕ} (g : SmoothKahlerMetric m)
    (k : Fin (2 * m + 1)) :
    FiniteDimensional ℝ (curvedSmoothHarmonic g.toSmoothMetric k) := by
  obtain ⟨hc0, hc1⟩ := curvedSegment_closed_ranges g.toRoughMetric k
  obtain ⟨ec⟩ := ((curvedSegment g.toRoughMetric k).thm_closed_range_hodge hc0 hc1).2.2.2.1
  obtain ⟨ef⟩ := (thm_flat_hodge_dirac_cohomology (2 * m)).1 k |>.2.2.2.2.2.2.2.1
  have : FiniteDimensional ℝ (ExtForm (2 * m) k.1) :=
    Module.Finite.of_basis (extBasis (2 * m) k.1).toBasis
  let e := (curvedSmoothHarmonicEquivL2 g.toSmoothMetric k).trans
    (ec.trans ((curvedCohomologyEquivFlat g.toRoughMetric k).trans
      (ef.trans (flatHarmonicEquivExtForm (2 * m) k).toLinearEquiv)))
  exact e.symm.finiteDimensional

theorem curvedComplexHarmonic_finiteDimensional {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    FiniteDimensional ℂ (curvedComplexHarmonic g k) := by
  by_cases hk : k ≤ 2 * m
  · have : FiniteDimensional ℝ (curvedSmoothHarmonic g.toSmoothMetric ⟨k, Nat.lt_succ_of_le hk⟩) :=
      curvedSmoothHarmonic_finiteDimensional g ⟨k, Nat.lt_succ_of_le hk⟩
    have : FiniteDimensional ℂ
        (Complexify (curvedSmoothHarmonic g.toSmoothMetric ⟨k, Nat.lt_succ_of_le hk⟩)) :=
      Complexify.finiteDimensional
    exact (curvedComplexHarmonicEquivComplexify g ⟨k, Nat.lt_succ_of_le hk⟩).symm.finiteDimensional
  · have : Subsingleton (ComplexSmoothForm m k) :=
      complexSmoothForm_subsingleton_of_gt (by omega)
    exact Module.Finite.iff_fg.mpr ⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩

/-- Canonical `ℂ`-linear de Rham isomorphism
`curvedComplexHarmonic g k ≃ₗ[ℂ] Complexify (SmoothDeRham (2 * m) k)`. -/
def curvedComplexHarmonicEquivDeRham {m : ℕ} (g : SmoothKahlerMetric m) (k : Fin (2 * m + 1)) :
    curvedComplexHarmonic g k.1 ≃ₗ[ℂ] Complexify (SmoothDeRham (2 * m) k) :=
  let eR := curvedSmoothHarmonicEquivDeRham g.toSmoothMetric k
  let eC : Complexify (curvedSmoothHarmonic g.toSmoothMetric k) ≃ₗ[ℂ]
      Complexify (SmoothDeRham (2 * m) k) :=
    { toFun := Complexify.mapLM eR.toLinearMap
      invFun := Complexify.mapLM eR.symm.toLinearMap
      left_inv := fun _ => Complexify.ext (eR.symm_apply_apply _) (eR.symm_apply_apply _)
      right_inv := fun _ => Complexify.ext (eR.apply_symm_apply _) (eR.apply_symm_apply _)
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun _ _ => map_smul _ _ _ }
  (curvedComplexHarmonicEquivComplexify g k).trans eC

/-- Complex Betti numbers of curved Kähler harmonic forms: `dim_ℂ ℌ^k_g = (2m).choose k`. -/
theorem finrank_curvedComplexHarmonic {m : ℕ} (g : SmoothKahlerMetric m) (k : Fin (2 * m + 1)) :
    Module.finrank ℂ (curvedComplexHarmonic g k.1) = (2 * m).choose k.1 := by
  have : FiniteDimensional ℝ (curvedSmoothHarmonic g.toSmoothMetric k) :=
    curvedSmoothHarmonic_finiteDimensional g k
  rw [(curvedComplexHarmonicEquivComplexify g k).finrank_eq, Complexify.finrank_complexify,
    finrank_curvedSmoothHarmonic]

/-- Smooth curved complex harmonic projection `H_g : ComplexSmoothForm m k →ₗ[ℂ] ...`. -/
def cSmoothCurvedHarmProj {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k :=
  if hk : k ≤ 2 * m then
    Complexify.mapLM ((curvedSmoothHarmonic g.toSmoothMetric ⟨k, by omega⟩).subtype.comp
      (curvedSmoothHarmProj g.toSmoothMetric ⟨k, by omega⟩))
  else 0

/-- Smooth curved complex Green's operator `G_g : ComplexSmoothForm m k →ₗ[ℂ] ...`. -/
def cSmoothCurvedGreen {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k :=
  if hk : k ≤ 2 * m then
    Complexify.mapLM (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩)
  else 0

theorem curvedSmoothLaplacian_cconj {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) :
    curvedSmoothLaplacian g k (Complexify.cconj ω) =
      Complexify.cconj (curvedSmoothLaplacian g k ω) := by
  cases k with
  | zero =>
    rw [curvedSmoothLaplacian_zero, curvedSmoothLaplacian_zero, cSmoothD_eq_pair, cSmoothD_eq_pair]
    apply Complexify.ext <;>
      simp [cSmoothCurvedCodiff, Complexify.mapLM, Complexify.cconj_re, Complexify.cconj_im]
  | succ k' =>
    rw [curvedSmoothLaplacian_succ, curvedSmoothLaplacian_succ, cSmoothD_eq_pair, cSmoothD_eq_pair,
      cSmoothD_eq_pair, cSmoothD_eq_pair]
    apply Complexify.ext <;>
      simp [cSmoothCurvedCodiff, Complexify.mapLM, Complexify.cconj_re, Complexify.cconj_im]

theorem cSmoothCurvedHodge_identity {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) :
    ω = cSmoothCurvedHarmProj g k ω + curvedSmoothLaplacian g k (cSmoothCurvedGreen g k ω) := by
  by_cases hk : k ≤ 2 * m
  · have hreal : ∀ u : AllSobolevForm (2 * m) k,
        u = (curvedSmoothHarmProj g.toSmoothMetric ⟨k, by omega⟩ u).1 +
          (match k, (show k < 2 * m + 1 by omega) with
            | 0, hlt => curvedSmoothCodiffAll g.toSmoothMetric 0
                (smoothD (2 * m) 0 (curvedSmoothGreen g.toSmoothMetric ⟨0, hlt⟩ u))
            | k' + 1, hlt =>
              smoothD (2 * m) k' (curvedSmoothCodiffAll g.toSmoothMetric k'
                  (curvedSmoothGreen g.toSmoothMetric ⟨k' + 1, hlt⟩ u)) +
                curvedSmoothCodiffAll g.toSmoothMetric (k' + 1)
                  (smoothD (2 * m) (k' + 1)
                    (curvedSmoothGreen g.toSmoothMetric ⟨k' + 1, hlt⟩ u))) := fun u => by
      have hdec := (curvedSmoothHodge_decomp g.toSmoothMetric ⟨k, by omega⟩ u).1
      cases k with
      | zero => simpa [curvedSmoothDDstarGreen, add_zero] using hdec
      | succ k' => simpa [curvedSmoothDDstarGreen, add_assoc] using hdec
    simp only [cSmoothCurvedHarmProj, cSmoothCurvedGreen, dite_eq_left hk]
    cases k with
    | zero =>
      rw [curvedSmoothLaplacian_zero, cSmoothD_eq_pair]
      exact Complexify.ext (hreal ω.re) (hreal ω.im)
    | succ k' =>
      rw [curvedSmoothLaplacian_succ, cSmoothD_eq_pair, cSmoothD_eq_pair]
      exact Complexify.ext (hreal ω.re) (hreal ω.im)
  · have := complexSmoothForm_subsingleton_of_gt (by omega : 2 * m < k)
    exact Subsingleton.elim _ _

theorem cSmoothCurvedHarmProj_mem {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) :
    cSmoothCurvedHarmProj g k ω ∈ curvedComplexHarmonic g k := by
  by_cases hk : k ≤ 2 * m
  · simp only [cSmoothCurvedHarmProj, dite_eq_left hk]
    exact (mem_curvedComplexHarmonic_iff_re_im g ⟨k, by omega⟩ _).mpr
      ⟨(curvedSmoothHarmProj g.toSmoothMetric ⟨k, by omega⟩ ω.re).2,
       (curvedSmoothHarmProj g.toSmoothMetric ⟨k, by omega⟩ ω.im).2⟩
  · have := complexSmoothForm_subsingleton_of_gt (by omega : 2 * m < k)
    exact Subsingleton.elim (curvedSmoothLaplacian g k (cSmoothCurvedHarmProj g k ω)) 0

theorem cSmoothCurvedHarmProj_of_mem {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    {ω : ComplexSmoothForm m k} (hω : ω ∈ curvedComplexHarmonic g k) :
    cSmoothCurvedHarmProj g k ω = ω := by
  by_cases hk : k ≤ 2 * m
  · let kf : Fin (2 * m + 1) := ⟨k, by omega⟩
    have ⟨hr, hi⟩ := (mem_curvedComplexHarmonic_iff_re_im g kf ω).mp hω
    have hfix : ∀ u : AllSobolevForm (2 * m) k,
        u ∈ curvedSmoothHarmonic g.toSmoothMetric kf →
        (curvedSmoothHarmProj g.toSmoothMetric kf u).1 = u := fun u hu =>
      ((curvedSmoothHodge_decomp g.toSmoothMetric kf u).2.2.2.2 ⟨u, hu⟩ 0 0
        (by simp)).1.symm
    simp only [cSmoothCurvedHarmProj, dite_eq_left hk]
    exact Complexify.ext (hfix ω.re hr) (hfix ω.im hi)
  · have := complexSmoothForm_subsingleton_of_gt (by omega : 2 * m < k)
    exact Subsingleton.elim _ _

theorem cSmoothCurvedHarmProj_laplacian {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) :
    cSmoothCurvedHarmProj g k (curvedSmoothLaplacian g k ω) = 0 := by
  refine curvedSmoothInner_eq_zero_of_forall g fun _ => ?_
  have hmem := cSmoothCurvedHarmProj_mem g k (curvedSmoothLaplacian g k ω)
  have horth : ∀ (h u : ComplexSmoothForm m k), h ∈ curvedComplexHarmonic g k →
      curvedSmoothInner g k h (curvedSmoothLaplacian g k u) = 0 := fun h u hh => by
    rw [← curvedSmoothLaplacian_selfAdjoint, hh, curvedSmoothInner_eq_curvedL2,
      map_zero, inner_zero_left]
  set p := cSmoothCurvedHarmProj g k (curvedSmoothLaplacian g k ω)
  have hself : curvedSmoothInner g k p p = 0 := by
    have hdec := cSmoothCurvedHodge_identity g k (curvedSmoothLaplacian g k ω)
    calc curvedSmoothInner g k p p
        = curvedSmoothInner g k p (p + curvedSmoothLaplacian g k
            (cSmoothCurvedGreen g k (curvedSmoothLaplacian g k ω))) := by
            rw [curvedSmoothInner_add_right, horth p _ hmem, add_zero]
      _ = curvedSmoothInner g k p (curvedSmoothLaplacian g k ω) := by rw [← hdec]
      _ = 0 := horth p ω hmem
  rw [(curvedSmoothInner_self_eq_zero_iff g k p).mp hself, curvedSmoothInner_eq_curvedL2,
    map_zero, inner_zero_left]

theorem cSmoothCurvedHarmProj_green {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) :
    cSmoothCurvedHarmProj g k (cSmoothCurvedGreen g k ω) = 0 := by
  by_cases hk : k ≤ 2 * m
  · have hz : ∀ u : AllSobolevForm (2 * m) k,
        (curvedSmoothHarmProj g.toSmoothMetric ⟨k, by omega⟩
          (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)).1 = 0 := fun u => by
      have hG := curvedSmoothGreen_L2 g.toSmoothMetric ⟨k, by omega⟩ u
      have hG_orth : ∀ q : (curvedSegment g.toSmoothMetric.toRoughMetric ⟨k, by omega⟩).harmonic,
          ⟪(⟨allSobolevFormToL2 (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)⟩ :
            CurvedL2Form g.toSmoothMetric.toRoughMetric k), q.1⟫_ℝ = 0 := fun q => by
        have heq : (⟨allSobolevFormToL2 (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)⟩ :
            CurvedL2Form g.toSmoothMetric.toRoughMetric k) =
            (curvedMixedSol g.toSmoothMetric ⟨k, by omega⟩ u).2.1.val :=
          CurvedL2Form.ext hG
        rw [heq]; exact (curvedMixedSol_spec g.toSmoothMetric ⟨k, by omega⟩ u).2.2 q
      have h1 := curvedSmoothHodge_decomp g.toSmoothMetric ⟨k, by omega⟩
        (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)
      have hmem_h : (⟨allSobolevFormToL2 (curvedSmoothHarmProj g.toSmoothMetric ⟨k, by omega⟩
            (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)).1⟩ :
          CurvedL2Form g.toSmoothMetric.toRoughMetric k) ∈
          (curvedSegment g.toSmoothMetric.toRoughMetric ⟨k, by omega⟩).harmonic :=
        (curvedSmoothHarmonicEquivL2 g.toSmoothMetric ⟨k, by omega⟩ _).2
      have hsum_L2 : (⟨allSobolevFormToL2 (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)⟩ :
          CurvedL2Form g.toSmoothMetric.toRoughMetric k) =
          ⟨allSobolevFormToL2 (curvedSmoothHarmProj g.toSmoothMetric ⟨k, by omega⟩
            (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)).1⟩ +
          ⟨allSobolevFormToL2 (curvedSmoothDDstarGreen g.toSmoothMetric ⟨k, by omega⟩
            (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u))⟩ +
          ⟨allSobolevFormToL2 (curvedSmoothCodiffAll g.toSmoothMetric k
            (smoothD (2 * m) k (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩
              (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u))))⟩ :=
        CurvedL2Form.ext (by
          change allSobolevFormToL2 _ =
            allSobolevFormToL2 _ + allSobolevFormToL2 _ + allSobolevFormToL2 _
          rw [← map_add, ← map_add, ← h1.1])
      have hhp : ⟪(⟨allSobolevFormToL2 (curvedSmoothHarmProj g.toSmoothMetric ⟨k, by omega⟩
            (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)).1⟩ :
            CurvedL2Form g.toSmoothMetric.toRoughMetric k),
          ⟨allSobolevFormToL2 (curvedSmoothHarmProj g.toSmoothMetric ⟨k, by omega⟩
            (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)).1⟩⟫_ℝ = 0 :=
        calc _ = ⟪(⟨allSobolevFormToL2 (curvedSmoothHarmProj g.toSmoothMetric ⟨k, by omega⟩
                (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)).1⟩ :
                CurvedL2Form g.toSmoothMetric.toRoughMetric k),
              ⟨allSobolevFormToL2 (curvedSmoothGreen g.toSmoothMetric ⟨k, by omega⟩ u)⟩⟫_ℝ := by
              rw [hsum_L2, inner_add_right, inner_add_right, h1.2.1, h1.2.2.1, add_zero, add_zero]
          _ = 0 := by rw [real_inner_comm]; exact hG_orth ⟨_, hmem_h⟩
      exact allSobolevFormToL2_injective (congrArg CurvedL2Form.ofFlat (inner_self_eq_zero.mp hhp))
    simp only [cSmoothCurvedHarmProj, cSmoothCurvedGreen, dite_eq_left hk]
    exact Complexify.ext (hz ω.re) (hz ω.im)
  · have := complexSmoothForm_subsingleton_of_gt (by omega : 2 * m < k)
    exact Subsingleton.elim _ _

theorem cSmoothCurvedLaplacian_green {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) :
    curvedSmoothLaplacian g k (cSmoothCurvedGreen g k ω) = ω - cSmoothCurvedHarmProj g k ω :=
  eq_sub_of_add_eq' (cSmoothCurvedHodge_identity g k ω).symm

theorem cSmoothCurvedGreen_of_mem {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    {h : ComplexSmoothForm m k} (hh : h ∈ curvedComplexHarmonic g k) :
    cSmoothCurvedGreen g k h = 0 := by
  have hmem : cSmoothCurvedGreen g k h ∈ curvedComplexHarmonic g k := by
    change curvedSmoothLaplacian g k (cSmoothCurvedGreen g k h) = 0
    rw [cSmoothCurvedLaplacian_green, cSmoothCurvedHarmProj_of_mem g k hh, sub_self]
  exact (cSmoothCurvedHarmProj_of_mem g k hmem).symm.trans (cSmoothCurvedHarmProj_green g k h)

theorem cSmoothCurvedGreen_unique {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    {u η : ComplexSmoothForm m k} (hH : cSmoothCurvedHarmProj g k u = 0)
    (hL : curvedSmoothLaplacian g k u = η) :
    u = cSmoothCurvedGreen g k η := by
  have hd : curvedSmoothLaplacian g k (u - cSmoothCurvedGreen g k η) = 0 := by
    rw [map_sub, hL, cSmoothCurvedLaplacian_green, ← hL, cSmoothCurvedHarmProj_laplacian, sub_zero,
      sub_self]
  have hmem : u - cSmoothCurvedGreen g k η ∈ curvedComplexHarmonic g k := hd
  have hfix := cSmoothCurvedHarmProj_of_mem g k hmem
  rw [map_sub, hH, cSmoothCurvedHarmProj_green, sub_self] at hfix
  exact sub_eq_zero.mp hfix.symm

/-- Universal commutation theorem: any linear operator intertwining `Δ_g` commutes with both the
harmonic projection `H_g` and the Green's operator `G_g`. -/
theorem cSmoothCurvedHarmProj_green_comm {m k₁ k₂ : ℕ} (g : SmoothKahlerMetric m)
    (T : ComplexSmoothForm m k₁ →ₗ[ℂ] ComplexSmoothForm m k₂)
    (hcomm : ∀ ω, curvedSmoothLaplacian g k₂ (T ω) = T (curvedSmoothLaplacian g k₁ ω))
    (ω : ComplexSmoothForm m k₁) :
    T (cSmoothCurvedHarmProj g k₁ ω) = cSmoothCurvedHarmProj g k₂ (T ω) ∧
    T (cSmoothCurvedGreen g k₁ ω) = cSmoothCurvedGreen g k₂ (T ω) := by
  have hTh : T (cSmoothCurvedHarmProj g k₁ ω) ∈ curvedComplexHarmonic g k₂ := by
    change curvedSmoothLaplacian g k₂ (T (cSmoothCurvedHarmProj g k₁ ω)) = 0
    rw [hcomm, cSmoothCurvedHarmProj_mem g k₁ ω, map_zero]
  have hTdec : T ω = T (cSmoothCurvedHarmProj g k₁ ω) +
      curvedSmoothLaplacian g k₂ (T (cSmoothCurvedGreen g k₁ ω)) := by
    have hd := congrArg T (cSmoothCurvedHodge_identity g k₁ ω)
    rw [map_add, ← hcomm] at hd; exact hd
  have hH_eq : cSmoothCurvedHarmProj g k₂ (T ω) = T (cSmoothCurvedHarmProj g k₁ ω) := by
    rw [hTdec, map_add, cSmoothCurvedHarmProj_of_mem g k₂ hTh,
      cSmoothCurvedHarmProj_laplacian, add_zero]
  have hH_TG : cSmoothCurvedHarmProj g k₂ (T (cSmoothCurvedGreen g k₁ ω)) = 0 := by
    have h1 := cSmoothCurvedHodge_identity g k₁ (cSmoothCurvedGreen g k₁ ω)
    rw [cSmoothCurvedHarmProj_green, zero_add] at h1
    have h2 := congrArg T h1
    rw [← hcomm] at h2
    rw [h2, cSmoothCurvedHarmProj_laplacian]
  have hG_eq : T (cSmoothCurvedGreen g k₁ ω) = cSmoothCurvedGreen g k₂ (T ω) := by
    have h1 := cSmoothCurvedGreen_unique g k₂ hH_TG rfl
    have hL : curvedSmoothLaplacian g k₂ (T (cSmoothCurvedGreen g k₁ ω)) =
        T ω - cSmoothCurvedHarmProj g k₂ (T ω) := by
      rw [hH_eq]; exact eq_sub_of_add_eq' hTdec.symm
    have hG2 : cSmoothCurvedGreen g k₂ (T ω) =
        cSmoothCurvedGreen g k₂ (curvedSmoothLaplacian g k₂ (T (cSmoothCurvedGreen g k₁ ω))) := by
      rw [hL, map_sub, cSmoothCurvedGreen_of_mem g k₂ (cSmoothCurvedHarmProj_mem g k₂ (T ω)),
        sub_zero]
    rw [hG2, ← h1]
  exact ⟨hH_eq.symm, hG_eq⟩

private theorem liftCExtSmooth_cast_refl {m a : ℕ} (x : ComplexSmoothForm m a) :
    liftCExtSmooth (cExtFormCast (rfl : a = a)).toLinearIsometry.toContinuousLinearMap x = x :=
  complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]

private theorem curvedSmoothLaplacian_liftCExtSmooth_cast {m a b : ℕ} (g : SmoothKahlerMetric m)
    (he : a = b) (x : ComplexSmoothForm m a) :
    curvedSmoothLaplacian g b
      (liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap x) =
    liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap
      (curvedSmoothLaplacian g a x) := by
  subst he; rw [liftCExtSmooth_cast_refl, liftCExtSmooth_cast_refl]

private theorem liftCExtSmooth_cast_symm_refl {m a : ℕ} (x : ComplexSmoothForm m a) :
    liftCExtSmooth (cExtFormCast (rfl : a = a)).symm.toLinearIsometry.toContinuousLinearMap x =
      x :=
  complexSmoothCoeff_ext fun ν => by
    rw [liftCExtSmooth_coeff]
    exact (cExtFormCast rfl).symm_apply_eq.mpr (cExtFormCast_refl _).symm

private theorem curvedSmoothLaplacian_liftCExtSmooth_cast_symm {m a b : ℕ}
    (g : SmoothKahlerMetric m) (he : a = b) (x : ComplexSmoothForm m b) :
    curvedSmoothLaplacian g a
      (liftCExtSmooth (cExtFormCast he).symm.toLinearIsometry.toContinuousLinearMap x) =
    liftCExtSmooth (cExtFormCast he).symm.toLinearIsometry.toContinuousLinearMap
      (curvedSmoothLaplacian g b x) := by
  subst he; rw [liftCExtSmooth_cast_symm_refl, liftCExtSmooth_cast_symm_refl]

private theorem liftCExtSmooth_cast_symm_cast {m a b : ℕ} (he : a = b)
    (x : ComplexSmoothForm m a) :
    liftCExtSmooth (cExtFormCast he).symm.toLinearIsometry.toContinuousLinearMap
      (liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap x) = x := by
  subst he; rw [liftCExtSmooth_cast_refl, liftCExtSmooth_cast_symm_refl]

theorem curvedSmoothLaplacian_comm_projPQ {m p q : ℕ} (g : SmoothKahlerMetric m)
    (η : ComplexSmoothForm m (p + q)) :
    curvedSmoothLaplacian g (p + q) (cSmoothProjPQ m p q η) =
      cSmoothProjPQ m p q (curvedSmoothLaplacian g (p + q) η) := by
  have h1 := congrArg (cSmoothProjPQ m p q)
    (congrArg (curvedSmoothLaplacian g (p + q)) (sum_cSmoothProjPQ_eq_id η))
  rw [map_sum, map_sum] at h1
  rw [← h1, Finset.sum_eq_single ⟨p, by omega⟩]
  · have hself : liftCExtSmooth (cExtFormCast (show p + (p + q - p) = p + q by omega)
          ).toLinearIsometry.toContinuousLinearMap
          (cSmoothProjPQ m p (p + q - p)
            (liftCExtSmooth (cExtFormCast (show p + (p + q - p) = p + q by omega)
              ).symm.toLinearIsometry.toContinuousLinearMap η)) =
        cSmoothProjPQ m p q η := by
      have hq : p + q - p = q := by omega
      have hcast : ∀ {a b : ℕ} (he : a = b) (x : ComplexSmoothForm m (p + a)),
          liftCExtSmooth (cExtFormCast (show p + a = p + b by omega)
            ).toLinearIsometry.toContinuousLinearMap (cSmoothProjPQ m p a x) =
          cSmoothProjPQ m p b
            (liftCExtSmooth (cExtFormCast (show p + a = p + b by omega)
              ).toLinearIsometry.toContinuousLinearMap x) := by
        intro a b he x; subst he
        rw [liftCExtSmooth_cast_refl, liftCExtSmooth_cast_refl]
      rw [hcast hq]
      refine complexSmoothCoeff_ext fun ν => ?_
      simp [liftCExtSmooth_coeff, cSmoothProjPQ_coeff]
    rw [hself]
    exact (cSmoothProjPQ_eq_self_of_mem
      (curvedSmoothLaplacian_mem_formPQ g (cSmoothProjPQ_mem_formPQ η))).symm
  · intro r _ hr
    have hne : r.1 ≠ p := fun h => hr (Fin.ext h)
    refine complexSmoothCoeff_ext fun ν => ?_
    rw [cSmoothProjPQ_coeff, complexSmoothCoeff_zero]
    have hdeg_r : r.1 + (p + q - r.1) = p + q := by omega
    have hLr := curvedSmoothLaplacian_mem_formPQ g (cSmoothProjPQ_mem_formPQ
      (liftCExtSmooth (cExtFormCast hdeg_r).symm.toLinearIsometry.toContinuousLinearMap η))
    rw [curvedSmoothLaplacian_liftCExtSmooth_cast g hdeg_r]
    have hmem_r := curvedSmooth_mem_formPQAt hdeg_r hLr ν
    generalize complexSmoothCoeff
      (liftCExtSmooth (cExtFormCast hdeg_r).toLinearIsometry.toContinuousLinearMap
        (curvedSmoothLaplacian g (r.1 + (p + q - r.1))
          (cSmoothProjPQ m r.1 (p + q - r.1)
            (liftCExtSmooth (cExtFormCast hdeg_r).symm.toLinearIsometry.toContinuousLinearMap η))))
      ν = v at hmem_r ⊢
    refine ext_inner_left ℂ fun γ => ?_
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, projPQ_adjoint]
    have hγ : projPQ m p q γ ∈ FormPQAt m p q (p + q) := by
      rw [FormPQAt, dite_eq_left rfl]; exact ⟨_, projPQ_mem m p q γ, cExtFormCast_refl _⟩
    exact formPQ_orthogonal (p := p) (q := q) (p' := r.1) (q' := p + q - r.1)
      (fun h => hne (congrArg Prod.fst h).symm) hγ hmem_r
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem cSmoothCurvedHarmProj_mem_formPQ {m p q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (p + q)} (hω : ω ∈ SmoothFormPQ m p q) :
    cSmoothCurvedHarmProj g (p + q) ω ∈ SmoothFormPQ m p q := by
  have hc := (cSmoothCurvedHarmProj_green_comm g (cSmoothProjPQ m p q)
    (curvedSmoothLaplacian_comm_projPQ g) ω).1
  rw [cSmoothProjPQ_eq_self_of_mem hω] at hc
  rw [← hc]; exact cSmoothProjPQ_mem_formPQ _

theorem cSmoothCurvedGreen_mem_formPQ {m p q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (p + q)} (hω : ω ∈ SmoothFormPQ m p q) :
    cSmoothCurvedGreen g (p + q) ω ∈ SmoothFormPQ m p q := by
  have hc := (cSmoothCurvedHarmProj_green_comm g (cSmoothProjPQ m p q)
    (curvedSmoothLaplacian_comm_projPQ g) ω).2
  rw [cSmoothProjPQ_eq_self_of_mem hω] at hc
  rw [← hc]; exact cSmoothProjPQ_mem_formPQ _

theorem cSmoothCurvedGreen_comm_del {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m k) :
    smoothDel m k (cSmoothCurvedGreen g k ω) = cSmoothCurvedGreen g (k + 1) (smoothDel m k ω) :=
  (cSmoothCurvedHarmProj_green_comm g (smoothDel m k) (curvedSmoothLaplacian_comm_del g k) ω).2

theorem cSmoothCurvedGreen_comm_delBar {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m k) :
    smoothDelBar m k (cSmoothCurvedGreen g k ω) =
      cSmoothCurvedGreen g (k + 1) (smoothDelBar m k ω) :=
  (cSmoothCurvedHarmProj_green_comm g (smoothDelBar m k)
    (curvedSmoothLaplacian_comm_delBar g k) ω).2

theorem cSmoothCurvedGreen_comm_delStar {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    curvedSmoothDelStar g k (cSmoothCurvedGreen g (k + 1) ω) =
      cSmoothCurvedGreen g k (curvedSmoothDelStar g k ω) :=
  (cSmoothCurvedHarmProj_green_comm g (curvedSmoothDelStar g k)
    (curvedSmoothLaplacian_comm_delStar g k) ω).2

theorem cSmoothCurvedGreen_comm_delBarStar {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    curvedSmoothDelBarStar g k (cSmoothCurvedGreen g (k + 1) ω) =
      cSmoothCurvedGreen g k (curvedSmoothDelBarStar g k ω) :=
  (cSmoothCurvedHarmProj_green_comm g (curvedSmoothDelBarStar g k)
    (curvedSmoothLaplacian_comm_delBarStar g k) ω).2

/-! ### Part 2: Curved Dolbeault Hodge decomposition, Hodge numbers, and Hodge symmetry -/

/-- Space of smooth `Δ_g`-harmonic `(p, q)`-forms on `(𝕋^{2m}, J₀, g)`. -/
def curvedHarmonicPQ {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ) :
    Submodule ℂ (SmoothFormPQ m p q) :=
  LinearMap.ker ((curvedSmoothLaplacian g (p + q)).comp (SmoothFormPQ m p q).subtype)

/-- The `∂̄ ∂̄*_g G_g ω` summand in smooth curved Dolbeault Hodge decomposition (`0` at `q = 0`). -/
def curvedSmoothDelBarDelBarStarGreen {m : ℕ} (g : SmoothKahlerMetric m) (p : ℕ) :
    (q : ℕ) → SmoothFormPQ m p q → SmoothFormPQ m p q
  | 0, _ => 0
  | q' + 1, ω =>
    ⟨(2 : ℂ) • smoothDelBar m (p + q')
      (curvedSmoothDelBarStar g (p + q') (cSmoothCurvedGreen g (p + (q' + 1)) ω.1)), fun ν => by
      rw [complexSmoothCoeff_smul]
      exact Submodule.smul_mem _ _ (smoothDelBar_mem_formPQ_gen
        (curvedSmoothDelBarStar_mem_formPQ g (cSmoothCurvedGreen_mem_formPQ g ω.2)) ν)⟩
where
  smoothDelBar_mem_formPQ_gen {m p q : ℕ} {η : ComplexSmoothForm m (p + q)}
      (hη : η ∈ SmoothFormPQ m p q) : smoothDelBar m (p + q) η ∈ SmoothFormPQ m p (q + 1) :=
    fun ν => by
      rw [smoothDelBar_coeff]
      exact Submodule.smul_mem _ _ (delBarSymbol_mem_formPQ _ (hη ν))

theorem harmonic_delBar_eq_zero {m k : ℕ} (g : SmoothKahlerMetric m)
    {x : ComplexSmoothForm m k} (hx : x ∈ curvedComplexHarmonic g k) :
    smoothDelBar m k x = 0 := by
  cases k with
  | zero => exact (mem_curvedComplexHarmonic_iff_delBar_zero g x).mp hx
  | succ k' => exact ((mem_curvedComplexHarmonic_iff_delBar_succ g x).mp hx).1

theorem harmonic_delBarStar_eq_zero {m k : ℕ} (g : SmoothKahlerMetric m)
    {x : ComplexSmoothForm m (k + 1)} (hx : x ∈ curvedComplexHarmonic g (k + 1)) :
    curvedSmoothDelBarStar g k x = 0 :=
  ((mem_curvedComplexHarmonic_iff_delBar_succ g x).mp hx).2

private theorem delBarLaplacian_q_zero_eq {m p k : ℕ} (g : SmoothKahlerMetric m)
    (he : k = p) (u : ComplexSmoothForm m k)
    (hu : ∀ ν, complexSmoothCoeff u ν ∈ FormPQAt m p 0 k) :
    curvedSmoothDelBarLaplacian g k u =
      curvedSmoothDelBarStar g k (smoothDelBar m k u) := by
  subst he
  cases k with
  | zero => exact curvedSmoothDelBarLaplacian_zero g u
  | succ p' =>
    have hzero : curvedSmoothDelBarStar g p' u = 0 :=
      curvedSmoothDelBarStar_eq_zero_of_q_zero g hu
    have hs := curvedSmoothDelBarLaplacian_succ g u
    rw [hzero, map_zero, zero_add] at hs
    exact hs

private theorem dolbeaultHodge_decomp_succ {m p q' : ℕ} (g : SmoothKahlerMetric m)
    (ω h u : ComplexSmoothForm m (p + (q' + 1)))
    (h1 : ω = h + (2 : ℂ) • curvedSmoothDelBarLaplacian g (p + (q' + 1)) u) :
    ω = h + (2 : ℂ) • smoothDelBar m (p + q') (curvedSmoothDelBarStar g (p + q') u) +
      (2 : ℂ) • curvedSmoothDelBarStar g (p + (q' + 1)) (smoothDelBar m (p + (q' + 1)) u) := by
  have hmain : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂ + 1) (ω' h' u' a' : ComplexSmoothForm m k₁)
      (u'' : ComplexSmoothForm m (k₂ + 1)),
      HEq u' u'' →
      HEq a' ((2 : ℂ) • smoothDelBar m k₂ (curvedSmoothDelBarStar g k₂ u'')) →
      ω' = h' + (2 : ℂ) • curvedSmoothDelBarLaplacian g k₁ u' →
      ω' = h' + a' + (2 : ℂ) • curvedSmoothDelBarStar g k₁ (smoothDelBar m k₁ u') := by
    rintro _ k rfl ω' h' u' a' _ rfl rfl h1'
    rw [curvedSmoothDelBarLaplacian_succ, smul_add, ← add_assoc] at h1'
    exact h1'
  exact hmain (p + (q' + 1)) (p + q') rfl ω h u _ u HEq.rfl HEq.rfl h1

private theorem curvedSmoothInner_harmonic_delBar_zero {m k₁ k : ℕ}
    (g : SmoothKahlerMetric m) (he : k₁ = k + 1)
    (h : ComplexSmoothForm m k₁) (hh : h ∈ curvedComplexHarmonic g k₁)
    (u : ComplexSmoothForm m k) :
    curvedSmoothInner g k₁ h (he ▸ ((2 : ℂ) • smoothDelBar m k u)) = 0 := by
  subst he
  have hdbs0 : curvedSmoothDelBarStar g k h = 0 :=
    harmonic_delBarStar_eq_zero g hh
  rw [curvedSmoothInner_smul_right, ← curvedSmoothInner_conj_symm,
    curvedSmoothDelBarStar_adjoint, hdbs0, curvedSmoothInner_eq_curvedL2,
    map_zero, inner_zero_right, map_zero, mul_zero]

private theorem curvedSmoothInner_harmonic_delBar_zero' {m k₁ k : ℕ}
    (g : SmoothKahlerMetric m) (he : k₁ = k + 1)
    (h : ComplexSmoothForm m k₁) (hh : h ∈ curvedComplexHarmonic g k₁)
    (u : ComplexSmoothForm m k) :
    curvedSmoothInner g k₁ h (he.symm ▸ smoothDelBar m k u) = 0 := by
  subst he
  have hdbs0 : curvedSmoothDelBarStar g k h = 0 := harmonic_delBarStar_eq_zero g hh
  rw [← curvedSmoothInner_conj_symm, curvedSmoothDelBarStar_adjoint, hdbs0,
    curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_right, map_zero]

private theorem curvedSmoothInner_delBar_delBarStar_zero {m k₁ k : ℕ}
    (g : SmoothKahlerMetric m) (he : k₁ = k + 1)
    (u : ComplexSmoothForm m k) (v : ComplexSmoothForm m (k₁ + 1)) :
    curvedSmoothInner g k₁ (he.symm ▸ smoothDelBar m k u)
      (curvedSmoothDelBarStar g k₁ v) = 0 := by
  subst he
  rw [← curvedSmoothDelBarStar_adjoint, smoothDelBar_sq,
    curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left]

private theorem curvedSmoothInner_harmonic_delBarStar_zero {m k : ℕ} (g : SmoothKahlerMetric m)
    (h : ComplexSmoothForm m k) (hh : h ∈ curvedComplexHarmonic g k)
    (w : ComplexSmoothForm m (k + 1)) :
    curvedSmoothInner g k h (curvedSmoothDelBarStar g k w) = 0 := by
  rw [← curvedSmoothDelBarStar_adjoint, harmonic_delBar_eq_zero g hh,
    curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left]

private theorem curvedSmoothDolbeaultHodge_unique_aux {m p q : ℕ} (g : SmoothKahlerMetric m)
    {dh da db : ComplexSmoothForm m (p + q)}
    (hdiff : dh + da + db = 0)
    (ho1 : curvedSmoothInner g (p + q) dh da = 0)
    (ho2 : curvedSmoothInner g (p + q) dh db = 0)
    (ho3 : curvedSmoothInner g (p + q) da db = 0) :
    dh = 0 ∧ da = 0 ∧ db = 0 := by
  have hsum0 : curvedSmoothInner g (p + q) dh dh +
      (curvedSmoothInner g (p + q) da da + curvedSmoothInner g (p + q) db db) = 0 := by
    have h0 : curvedSmoothInner g (p + q) (dh + da + db) (dh + da + db) = 0 := by
      rw [hdiff, curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left]
    have ho1' : curvedSmoothInner g (p + q) da dh = 0 := by
      rw [← curvedSmoothInner_conj_symm, ho1, map_zero]
    have ho2' : curvedSmoothInner g (p + q) db dh = 0 := by
      rw [← curvedSmoothInner_conj_symm, ho2, map_zero]
    have ho3' : curvedSmoothInner g (p + q) db da = 0 := by
      rw [← curvedSmoothInner_conj_symm, ho3, map_zero]
    simp only [curvedSmoothInner_add_left, curvedSmoothInner_add_right,
      ho1, ho2, ho3, ho1', ho2', ho3', add_zero, zero_add] at h0
    simpa [add_assoc] using h0
  have hda_db : curvedSmoothInner g (p + q) da da + curvedSmoothInner g (p + q) db db = 0 := by
    have hre := congrArg Complex.re hsum0
    rw [Complex.add_re, Complex.add_re, Complex.zero_re] at hre
    have hr : (curvedSmoothInner g (p + q) dh dh).re = 0 := by
      linarith [curvedSmoothInner_re_nonneg g dh, curvedSmoothInner_re_nonneg g da,
        curvedSmoothInner_re_nonneg g db]
    have hdh_i : curvedSmoothInner g (p + q) dh dh = 0 :=
      curvedSmoothInner_self_eq_zero_of_re g dh hr
    rw [hdh_i, zero_add] at hsum0; exact hsum0
  have ⟨hda0, hdb0⟩ := (curvedSmoothInner_add_eq_zero_iff g da db).mp hda_db
  have hdh_z : dh = 0 := by
    have hre : (curvedSmoothInner g (p + q) dh dh).re = 0 := by
      rw [hda0, hdb0] at hsum0
      simpa [curvedSmoothInner_eq_curvedL2] using congrArg Complex.re hsum0
    exact (curvedSmoothInner_self_eq_zero_iff g (p + q) dh).mp
      (curvedSmoothInner_self_eq_zero_of_re g dh hre)
  exact ⟨hdh_z, hda0, hdb0⟩

private theorem curvedSmoothDolbeaultHodge_uniq {m p q : ℕ} (g : SmoothKahlerMetric m)
    (ω h a b : SmoothFormPQ m p q)
    (hdec_val : ω.1 = h.1 + a.1 + b.1)
    (hh_mem : h ∈ curvedHarmonicPQ g p q)
    (ha_zero : q = 0 → a.1 = 0)
    (ha_succ : ∀ q', (hq : q = q' + 1) →
      ∃ u : ComplexSmoothForm m (p + q'), HEq a.1 (smoothDelBar m (p + q') u))
    (hb_ex : ∃ v : ComplexSmoothForm m (p + q + 1), b.1 = curvedSmoothDelBarStar g (p + q) v)
    (h' : curvedHarmonicPQ g p q) (α' : SmoothFormPQPrev m p q)
    (β' : SmoothFormPQ m p (q + 1))
    (hdec' : ω = h'.1 + smoothDelBarPQIn m p q α' +
      ⟨curvedSmoothDelBarStar g (p + q) β'.1, curvedSmoothDelBarStar_mem_formPQ g β'.2⟩) :
    h'.1 = h ∧ smoothDelBarPQIn m p q α' = a ∧
    (⟨curvedSmoothDelBarStar g (p + q) β'.1,
      curvedSmoothDelBarStar_mem_formPQ g β'.2⟩ : SmoothFormPQ m p q) = b := by
  have hdiff : (h'.1.1 - h.1) + ((smoothDelBarPQIn m p q α').1 - a.1) +
      (curvedSmoothDelBarStar g (p + q) β'.1 - b.1) = 0 := by
    have := congrArg Subtype.val hdec'
    simp only [Submodule.coe_add] at this
    calc _ = (h'.1.1 + (smoothDelBarPQIn m p q α').1 + curvedSmoothDelBarStar g (p + q) β'.1) -
          (h.1 + a.1 + b.1) := by abel
      _ = ω.1 - ω.1 := by rw [← this, ← hdec_val]
      _ = 0 := sub_self _
  set dh := h'.1.1 - h.1
  set da := (smoothDelBarPQIn m p q α').1 - a.1
  set db := curvedSmoothDelBarStar g (p + q) β'.1 - b.1
  have hdh_mem : dh ∈ curvedComplexHarmonic g (p + q) := sub_mem h'.2 hh_mem
  rcases hb_ex with ⟨v, hv⟩
  have hdb_eq : db = curvedSmoothDelBarStar g (p + q) (β'.1 - v) := by
    change curvedSmoothDelBarStar g (p + q) β'.1 - b.1 = _
    rw [hv, map_sub]
  have ho1 : curvedSmoothInner g (p + q) dh da = 0 := by
    cases q with
    | zero =>
      have : da = 0 := by
        change (smoothDelBarPQIn m p 0 α').1 - a.1 = 0
        rw [ha_zero rfl]; simp [smoothDelBarPQIn]
      rw [this, curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_right]
    | succ q' =>
      rcases ha_succ q' rfl with ⟨u, hu⟩
      have hau : a.1 = smoothDelBar m (p + q') u := eq_of_heq hu
      have hda_eq : da = smoothDelBar m (p + q') (α'.1 - u) := by
        change smoothDelBar m (p + q') α'.1 - a.1 = _
        rw [hau, map_sub]
      rw [hda_eq]
      exact curvedSmoothInner_harmonic_delBar_zero' g (k₁ := p + (q' + 1)) (k := p + q') rfl
        dh hdh_mem _
  have ho2 : curvedSmoothInner g (p + q) dh db = 0 := by
    rw [hdb_eq]
    exact curvedSmoothInner_harmonic_delBarStar_zero g dh hdh_mem _
  have ho3 : curvedSmoothInner g (p + q) da db = 0 := by
    cases q with
    | zero =>
      have : da = 0 := by
        change (smoothDelBarPQIn m p 0 α').1 - a.1 = 0
        rw [ha_zero rfl]; simp [smoothDelBarPQIn]
      rw [this, curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left]
    | succ q' =>
      rcases ha_succ q' rfl with ⟨u, hu⟩
      have hau : a.1 = smoothDelBar m (p + q') u := eq_of_heq hu
      have hda_eq : da = smoothDelBar m (p + q') (α'.1 - u) := by
        change smoothDelBar m (p + q') α'.1 - a.1 = _
        rw [hau, map_sub]
      rw [hda_eq, hdb_eq]
      exact curvedSmoothInner_delBar_delBarStar_zero g (k₁ := p + (q' + 1)) (k := p + q') rfl
        _ _
  have ⟨hdh_z, hda0, hdb0⟩ := curvedSmoothDolbeaultHodge_unique_aux g hdiff ho1 ho2 ho3
  exact ⟨Subtype.ext (sub_eq_zero.mp hdh_z), Subtype.ext (sub_eq_zero.mp hda0),
    Subtype.ext (sub_eq_zero.mp hdb0)⟩

/-- Exact unique `L²_g`-orthogonal smooth curved Dolbeault Hodge decomposition in
`SmoothFormPQ m p q`. -/
theorem curvedSmoothDolbeaultHodge_decomp {m p q : ℕ} (g : SmoothKahlerMetric m)
    (ω : SmoothFormPQ m p q) :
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
    curvedSmoothInner g (p + q) a.1 b.1 = 0 ∧
    (∀ (h' : curvedHarmonicPQ g p q) (α' : SmoothFormPQPrev m p q)
      (β' : SmoothFormPQ m p (q + 1)),
      ω = h'.1 + smoothDelBarPQIn m p q α' +
        ⟨curvedSmoothDelBarStar g (p + q) β'.1, curvedSmoothDelBarStar_mem_formPQ g β'.2⟩ →
      h'.1 = h ∧ smoothDelBarPQIn m p q α' = a ∧
      (⟨curvedSmoothDelBarStar g (p + q) β'.1,
        curvedSmoothDelBarStar_mem_formPQ g β'.2⟩ : SmoothFormPQ m p q) = b) := by
  intro h a b
  have hdec_val : ω.1 = h.1 + a.1 + b.1 := by
    have h1 : ω.1 = h.1 + (2 : ℂ) • curvedSmoothDelBarLaplacian g (p + q)
        (cSmoothCurvedGreen g (p + q) ω.1) := by
      have hid := cSmoothCurvedHodge_identity g (p + q) ω.1
      rw [curvedSmoothLaplacian_eq_two_delBar] at hid
      exact hid
    cases q with
    | zero =>
      have hu' : ∀ ν, complexSmoothCoeff (cSmoothCurvedGreen g (p + 0) ω.1) ν ∈
          FormPQAt m p 0 (p + 0) := fun ν => by
        rw [FormPQAt, dite_eq_left rfl]
        exact ⟨_, cSmoothCurvedGreen_mem_formPQ g ω.2 ν, cExtFormCast_refl _⟩
      rw [delBarLaplacian_q_zero_eq g (Nat.add_zero p) _ hu'] at h1
      dsimp only [a, b, curvedSmoothDelBarDelBarStarGreen]
      rw [Submodule.coe_zero, add_zero h.1]; exact h1
    | succ q' =>
      dsimp only [a, b, curvedSmoothDelBarDelBarStarGreen]
      exact dolbeaultHodge_decomp_succ g ω.1 h.1 (cSmoothCurvedGreen g (p + (q' + 1)) ω.1) h1
  have hsum : ω = h + a + b := Subtype.ext hdec_val
  have hh_mem : h ∈ curvedHarmonicPQ g p q := cSmoothCurvedHarmProj_mem g (p + q) ω.1
  have ho_ha : curvedSmoothInner g (p + q) h.1 a.1 = 0 := by
    cases q with
    | zero => simp [a, curvedSmoothDelBarDelBarStarGreen, curvedSmoothInner_eq_curvedL2]
    | succ q' =>
      dsimp only [a, curvedSmoothDelBarDelBarStarGreen]
      exact curvedSmoothInner_harmonic_delBar_zero g (k₁ := p + (q' + 1)) (k := p + q') rfl h.1
        hh_mem (curvedSmoothDelBarStar g (p + q') (cSmoothCurvedGreen g (p + (q' + 1)) ω.1))
  have ho_hb : curvedSmoothInner g (p + q) h.1 b.1 = 0 := by
    have hhc : h.1 ∈ curvedComplexHarmonic g (p + q) :=
      cSmoothCurvedHarmProj_mem g (p + q) ω.1
    have hdb0 : smoothDelBar m (p + q) h.1 = 0 := harmonic_delBar_eq_zero g hhc
    change curvedSmoothInner g (p + q) h.1 ((2 : ℂ) • curvedSmoothDelBarStar g (p + q) _) = 0
    rw [curvedSmoothInner_smul_right, ← curvedSmoothDelBarStar_adjoint, hdb0,
      curvedSmoothInner_eq_curvedL2, map_zero, inner_zero_left, mul_zero]
  have ho_ab : curvedSmoothInner g (p + q) a.1 b.1 = 0 := by
    cases q with
    | zero => simp [a, curvedSmoothDelBarDelBarStarGreen, curvedSmoothInner_eq_curvedL2]
    | succ q' =>
      dsimp only [a, b, curvedSmoothDelBarDelBarStarGreen]
      rw [curvedSmoothInner_smul_left, curvedSmoothInner_smul_right,
        curvedSmoothInner_delBar_delBarStar_zero g (k₁ := p + (q' + 1)) (k := p + q') rfl
          (curvedSmoothDelBarStar g (p + q') (cSmoothCurvedGreen g (p + (q' + 1)) ω.1))
          (smoothDelBar m (p + (q' + 1)) (cSmoothCurvedGreen g (p + (q' + 1)) ω.1)),
        mul_zero, mul_zero]
  refine ⟨hsum, hh_mem, ho_ha, ho_hb, ho_ab, fun h' α' β' hdec' =>
    curvedSmoothDolbeaultHodge_uniq g ω h a b hdec_val hh_mem
      (fun hq => by subst hq; rfl)
      (fun q' hq => by
        subst hq
        exact ⟨(2 : ℂ) • curvedSmoothDelBarStar g (p + q')
          (cSmoothCurvedGreen g (p + (q' + 1)) ω.1), by
          dsimp only [a, curvedSmoothDelBarDelBarStarGreen]
          rw [map_smul]⟩)
      ⟨(2 : ℂ) • smoothDelBar m (p + q) (cSmoothCurvedGreen g (p + q) ω.1), by
        dsimp only [b]; rw [map_smul]⟩
      h' α' β' hdec'⟩

/-- Canonical `ℂ`-linear isomorphism `SmoothDolbeault m p q ≃ₗ[ℂ] curvedHarmonicPQ g p q`. -/
def curvedDolbeaultEquivHarmonic {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ) :
    SmoothDolbeault m p q ≃ₗ[ℂ] curvedHarmonicPQ g p q :=
  let imDB := (LinearMap.range (smoothDelBarPQIn m p q)).comap
    (LinearMap.ker (smoothDelBarPQ m p q)).subtype
  let fwd : curvedHarmonicPQ g p q →ₗ[ℂ] SmoothDolbeault m p q :=
    { toFun := fun h => Submodule.Quotient.mk ⟨h.1, Subtype.ext (harmonic_delBar_eq_zero g h.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bwdKer : LinearMap.ker (smoothDelBarPQ m p q) →ₗ[ℂ] curvedHarmonicPQ g p q :=
    { toFun := fun ω =>
        ⟨⟨cSmoothCurvedHarmProj g (p + q) ω.1.1, cSmoothCurvedHarmProj_mem_formPQ g ω.1.2⟩,
          cSmoothCurvedHarmProj_mem g (p + q) ω.1.1⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (map_smul _ _ _)) }
  have hvanish : imDB ≤ LinearMap.ker bwdKer := fun ω hω => by
    rcases hω with ⟨α, hα⟩
    refine LinearMap.mem_ker.mpr (Subtype.ext (Subtype.ext ?_))
    have hu := (curvedSmoothDolbeaultHodge_decomp g ω.1).2.2.2.2.2 0 α 0 (by simp [hα])
    exact congrArg Subtype.val hu.1.symm
  let bwd : SmoothDolbeault m p q →ₗ[ℂ] curvedHarmonicPQ g p q :=
    Submodule.liftQ imDB bwdKer hvanish
  LinearEquiv.ofLinearMap bwd fwd
    (LinearMap.ext fun h => Subtype.ext (Subtype.ext
      (cSmoothCurvedHarmProj_of_mem g (p + q) h.2)))
    (LinearMap.ext fun c => by
      obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      refine (Submodule.Quotient.eq imDB).mpr ?_
      have hdec := curvedSmoothDolbeaultHodge_decomp g ω.1
      have hdb0 : smoothDelBar m (p + q) ω.1.1 = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp ω.2)
      have hb0 : curvedSmoothDelBarStar g (p + q)
          (smoothDelBar m (p + q) (cSmoothCurvedGreen g (p + q) ω.1.1)) = 0 := by
        rw [cSmoothCurvedGreen_comm_delBar, hdb0, map_zero, map_zero]
      have h1 : ω.1 = (bwd (Submodule.Quotient.mk ω)).1 +
          curvedSmoothDelBarDelBarStarGreen g p q ω.1 := by
        have hd := hdec.1
        change ω.1 = (bwd (Submodule.Quotient.mk ω)).1 +
          curvedSmoothDelBarDelBarStarGreen g p q ω.1 + _ at hd
        have hd_val : ω.1.1 = (bwd (Submodule.Quotient.mk ω)).1.1 +
            (curvedSmoothDelBarDelBarStarGreen g p q ω.1).1 := by
          have := congrArg Subtype.val hd
          simpa [hb0] using this
        exact Subtype.ext hd_val
      have hdiff : (bwd (Submodule.Quotient.mk ω)).1 - ω.1 =
          -curvedSmoothDelBarDelBarStarGreen g p q ω.1 :=
        calc (bwd (Submodule.Quotient.mk ω)).1 - ω.1
            = (bwd (Submodule.Quotient.mk ω)).1 -
                ((bwd (Submodule.Quotient.mk ω)).1 +
                  curvedSmoothDelBarDelBarStarGreen g p q ω.1) :=
              congrArg ((bwd (Submodule.Quotient.mk ω)).1 - ·) h1
          _ = -curvedSmoothDelBarDelBarStarGreen g p q ω.1 := by abel
      change (bwd (Submodule.Quotient.mk ω)).1 - ω.1 ∈ LinearMap.range (smoothDelBarPQIn m p q)
      rw [hdiff]
      cases q with
      | zero =>
        exact ⟨PUnit.unit, by simp [smoothDelBarPQIn, curvedSmoothDelBarDelBarStarGreen]; rfl⟩
      | succ q' =>
        refine ⟨⟨-((2 : ℂ) • curvedSmoothDelBarStar g (p + q')
          (cSmoothCurvedGreen g (p + (q' + 1)) ω.1.1)), ?_⟩, Subtype.ext ?_⟩
        · exact neg_mem (Submodule.smul_mem _ _
            (curvedSmoothDelBarStar_mem_formPQ g (cSmoothCurvedGreen_mem_formPQ g ω.1.2)))
        · change smoothDelBar m (p + q') (-((2 : ℂ) • _)) = -((2 : ℂ) • smoothDelBar m (p + q') _)
          rw [map_neg, map_smul])

/-- Metric-independent curved Hodge numbers: `h^{p,q}_g(𝕋^{2m}) = m.choose p * m.choose q`. -/
theorem finrank_curvedHarmonicPQ {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ) :
    Module.finrank ℂ (curvedHarmonicPQ g p q) = m.choose p * m.choose q := by
  rw [(curvedDolbeaultEquivHarmonic g p q).symm.finrank_eq,
    (smoothDolbeaultEquivHarmonic m p q).finrank_eq, finrank_dolbeaultHarmonic]

theorem curvedHarmonicPQ_finiteDimensional {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ) :
    FiniteDimensional ℂ (curvedHarmonicPQ g p q) := by
  have : FiniteDimensional ℂ (CExtForm m (p + q)) :=
    Module.Finite.of_basis (cExtBasis m (p + q)).toBasis
  have : FiniteDimensional ℂ (FormPQ m p q) := inferInstance
  have e1 := (curvedDolbeaultEquivHarmonic g p q).symm.trans (smoothDolbeaultEquivHarmonic m p q)
  have e2 := e1.trans (dolbeaultHarmonicEquivFormPQ m p q).toLinearEquiv
  exact e2.symm.finiteDimensional

private theorem cSmoothProjPQ_lift_cast_eq_zero {m k p q r s : ℕ}
    (hp : p + q = k) (hr : r + s = k) (hne : r ≠ p)
    {x : ComplexSmoothForm m (r + s)} (hx : x ∈ SmoothFormPQ m r s) :
    cSmoothProjPQ m p q
      (liftCExtSmooth (cExtFormCast hp).symm.toLinearIsometry.toContinuousLinearMap
        (liftCExtSmooth (cExtFormCast hr).toLinearIsometry.toContinuousLinearMap x)) = 0 := by
  refine complexSmoothCoeff_ext fun ν => ?_
  rw [cSmoothProjPQ_coeff, liftCExtSmooth_coeff, liftCExtSmooth_coeff, complexSmoothCoeff_zero]
  have heq : ∀ y : CExtForm m k, (cExtFormCast hp).symm y = cExtFormCast hp.symm y := by
    intro y; subst hp
    exact ((cExtFormCast rfl).symm_apply_eq.mpr (cExtFormCast_refl y).symm).trans
      (cExtFormCast_refl y).symm
  change projPQ m p q ((cExtFormCast hp).symm ((cExtFormCast hr) (complexSmoothCoeff x ν))) = 0
  rw [heq]
  have hmem_r : cExtFormCast hp.symm (cExtFormCast hr (complexSmoothCoeff x ν)) ∈
      FormPQAt m r s (p + q) := by
    rw [FormPQAt, dite_eq_left (hr.trans hp.symm)]
    exact ⟨_, hx ν, by
      change cExtFormCast _ _ = cExtFormCast _ (cExtFormCast _ _)
      exact (cExtFormCast_cExtFormCast _ _ _).symm⟩
  refine ext_inner_left ℂ fun γ => ?_
  rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, projPQ_adjoint]
  have hγ : projPQ m p q γ ∈ FormPQAt m p q (p + q) := by
    rw [FormPQAt, dite_eq_left rfl]; exact ⟨_, projPQ_mem _ _ _ _, cExtFormCast_refl _⟩
  exact formPQ_orthogonal (p := p) (q := q) (p' := r) (q' := s)
    (fun h => hne (congrArg Prod.fst h).symm) hγ hmem_r

theorem curvedHodgeDecomp_proj_mem {m k : ℕ} (g : SmoothKahlerMetric m)
    (h : curvedComplexHarmonic g k) (p : Fin (k + 1)) :
    (⟨cSmoothProjPQ m p.1 (k - p.1)
        (liftCExtSmooth (cExtFormCast (show p.1 + (k - p.1) = k by omega)
          ).symm.toLinearIsometry.toContinuousLinearMap h.1),
      cSmoothProjPQ_mem_formPQ _⟩ : SmoothFormPQ m p.1 (k - p.1)) ∈
      curvedHarmonicPQ g p.1 (k - p.1) := by
  set hdeg : p.1 + (k - p.1) = k := by omega
  change curvedSmoothLaplacian g (p.1 + (k - p.1))
    (cSmoothProjPQ m p.1 (k - p.1)
      (liftCExtSmooth (cExtFormCast hdeg).symm.toLinearIsometry.toContinuousLinearMap h.1)) = 0
  rw [curvedSmoothLaplacian_comm_projPQ]
  have hh : curvedSmoothLaplacian g k h.1 = 0 := h.2
  rw [curvedSmoothLaplacian_liftCExtSmooth_cast_symm g hdeg, hh, map_zero, map_zero]

theorem curvedHodgeDecomp_sum_mem {m k : ℕ} (g : SmoothKahlerMetric m)
    (f : (p : Fin (k + 1)) → curvedHarmonicPQ g p.1 (k - p.1)) :
    (∑ p : Fin (k + 1),
      liftCExtSmooth (cExtFormCast (show p.1 + (k - p.1) = k by omega)
        ).toLinearIsometry.toContinuousLinearMap (f p).1.1) ∈
      curvedComplexHarmonic g k := by
  change curvedSmoothLaplacian g k _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hfp : curvedSmoothLaplacian g (p.1 + (k - p.1)) (f p).1.1 = 0 := (f p).2
  rw [curvedSmoothLaplacian_liftCExtSmooth_cast g (show p.1 + (k - p.1) = k by omega),
    hfp, map_zero]

theorem curvedHodgeDecomp_right_inv {m k : ℕ} (g : SmoothKahlerMetric m)
    (f : (p : Fin (k + 1)) → curvedHarmonicPQ g p.1 (k - p.1)) (p : Fin (k + 1)) :
    cSmoothProjPQ m p.1 (k - p.1)
      (liftCExtSmooth (cExtFormCast (show p.1 + (k - p.1) = k by omega)
        ).symm.toLinearIsometry.toContinuousLinearMap
        (∑ r : Fin (k + 1),
          liftCExtSmooth (cExtFormCast (show r.1 + (k - r.1) = k by omega)
            ).toLinearIsometry.toContinuousLinearMap (f r).1.1)) = (f p).1.1 := by
  rw [map_sum, map_sum, Finset.sum_eq_single p]
  · rw [liftCExtSmooth_cast_symm_cast]
    exact cSmoothProjPQ_eq_self_of_mem (f p).1.2
  · intro r _ hr
    exact cSmoothProjPQ_lift_cast_eq_zero _ _ (fun h => hr (Fin.ext h)) (f r).1.2
  · intro hm; exact absurd (Finset.mem_univ p) hm

/-- Hodge `(p, q)`-decomposition of curved complex harmonic `k`-forms. -/
def curvedHodgeDecompHarmonicEquiv {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    curvedComplexHarmonic g k ≃ₗ[ℂ]
      ((p : Fin (k + 1)) → curvedHarmonicPQ g p.1 (k - p.1)) where
  toFun h p :=
    ⟨⟨cSmoothProjPQ m p.1 (k - p.1)
        (liftCExtSmooth (cExtFormCast (show p.1 + (k - p.1) = k by omega)
          ).symm.toLinearIsometry.toContinuousLinearMap h.1),
      cSmoothProjPQ_mem_formPQ _⟩, curvedHodgeDecomp_proj_mem g h p⟩
  invFun f :=
    ⟨∑ p : Fin (k + 1),
      liftCExtSmooth (cExtFormCast (show p.1 + (k - p.1) = k by omega)
        ).toLinearIsometry.toContinuousLinearMap (f p).1.1,
      curvedHodgeDecomp_sum_mem g f⟩
  left_inv h := Subtype.ext (sum_cSmoothProjPQ_eq_id h.1)
  right_inv f := funext fun p => Subtype.ext (Subtype.ext (curvedHodgeDecomp_right_inv g f p))
  map_add' _ _ := funext fun _ => Subtype.ext (Subtype.ext (by
    change cSmoothProjPQ m _ _ (liftCExtSmooth _ (_ + _)) =
      cSmoothProjPQ m _ _ (liftCExtSmooth _ _) + cSmoothProjPQ m _ _ (liftCExtSmooth _ _)
    rw [map_add, map_add]))
  map_smul' _ _ := funext fun _ => Subtype.ext (Subtype.ext (by
    change cSmoothProjPQ m _ _ (liftCExtSmooth _ (_ • _)) =
      _ • cSmoothProjPQ m _ _ (liftCExtSmooth _ _)
    rw [map_smul, map_smul]; rfl))

/-- Curved Hodge `(p, q)`-decomposition of complexified smooth de Rham cohomology:
`Complexify (SmoothDeRham (2 * m) k) ≃ₗ[ℂ] ∏_{p=0}^k ℌ^{p, k-p}_g`. -/
def curvedHodgeDecompEquiv {m : ℕ} (g : SmoothKahlerMetric m) (k : Fin (2 * m + 1)) :
    Complexify (SmoothDeRham (2 * m) k) ≃ₗ[ℂ]
      ((p : Fin (k.1 + 1)) → curvedHarmonicPQ g p.1 (k.1 - p.1)) :=
  (curvedComplexHarmonicEquivDeRham g k).symm.trans (curvedHodgeDecompHarmonicEquiv g k.1)

/-- Betti–Hodge dimension sum formula: `b_k = ∑_{p=0}^k h^{p, k-p}_g`. -/
theorem finrank_curvedHodgeDecomp {m : ℕ} (g : SmoothKahlerMetric m) (k : Fin (2 * m + 1)) :
    Module.finrank ℂ (curvedComplexHarmonic g k.1) =
      ∑ p : Fin (k.1 + 1), Module.finrank ℂ (curvedHarmonicPQ g p.1 (k.1 - p.1)) := by
  have : ∀ p : Fin (k.1 + 1), FiniteDimensional ℂ (curvedHarmonicPQ g p.1 (k.1 - p.1)) :=
    fun p => curvedHarmonicPQ_finiteDimensional g p.1 (k.1 - p.1)
  rw [(curvedHodgeDecompHarmonicEquiv g k.1).finrank_eq, Module.finrank_pi_fintype]

theorem complexSmoothCoeff_cconj {m k : ℕ} (ω : ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (Complexify.cconj ω) ν = Complexify.cconj (complexSmoothCoeff ω (-ν)) := by
  apply (cExtBasis m k).repr.injective; ext I
  have hcc : (cExtBasis m k).repr (Complexify.cconj (complexSmoothCoeff ω (-ν))) I =
      conj ((cExtBasis m k).repr (complexSmoothCoeff ω (-ν)) I) := by
    rw [cExtBasis_repr_eq, cExtBasis_repr_eq]
    apply Complex.ext <;> simp [Complexify.cconj_re, Complexify.cconj_im]
  rw [hcc, complexSmoothCoeff, complexSobolevCoeff_repr, complexSmoothCoeff,
    complexSobolevCoeff_repr]
  have hr : ((ω.re I).atLevel 0).coeff ν = conj (((ω.re I).atLevel 0).coeff (-ν)) := by
    have := ((ω.re I).atLevel 0).herm (-ν); simpa using this
  have hi : ((ω.im I).atLevel 0).coeff ν = conj (((ω.im I).atLevel 0).coeff (-ν)) := by
    have := ((ω.im I).atLevel 0).herm (-ν); simpa using this
  simp only [complexSmoothAtLevel, Complexify.cconj_re, Complexify.cconj_im, Pi.neg_apply]
  change ((ω.re I).atLevel 0).coeff ν + Complex.I * (-((ω.im I).atLevel 0)).coeff ν =
    conj (((ω.re I).atLevel 0).coeff (-ν) + Complex.I * ((ω.im I).atLevel 0).coeff (-ν))
  rw [SobolevScalar.neg_coeff, map_add, map_mul, Complex.conj_I, hr, hi]; ring

private theorem liftCExtSmooth_cast_cast {m a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (x : ComplexSmoothForm m a) :
    liftCExtSmooth (cExtFormCast h2).toLinearIsometry.toContinuousLinearMap
      (liftCExtSmooth (cExtFormCast h1).toLinearIsometry.toContinuousLinearMap x) =
    liftCExtSmooth (cExtFormCast (h1.trans h2)).toLinearIsometry.toContinuousLinearMap x := by
  subst h1; subst h2; rw [liftCExtSmooth_cast_refl, liftCExtSmooth_cast_refl]

/-- Conjugate-linear curved Hodge symmetry isometry:
`curvedHarmonicPQ g p q ≃ₗ⋆[ℂ] curvedHarmonicPQ g q p`. -/
def curvedHodgeSymmetryEquiv {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ) :
    curvedHarmonicPQ g p q ≃ₗ⋆[ℂ] curvedHarmonicPQ g q p :=
  have hmap : ∀ {a b : ℕ} (h : curvedHarmonicPQ g a b),
      liftCExtSmooth (cExtFormCast (Nat.add_comm a b)).toLinearIsometry.toContinuousLinearMap
        (Complexify.cconj h.1.1) ∈ SmoothFormPQ m b a := fun h ν => by
    rw [liftCExtSmooth_coeff, complexSmoothCoeff_cconj]
    exact cconj_mem_formPQ (h.1.2 (-ν))
  have hharm : ∀ {a b : ℕ} (h : curvedHarmonicPQ g a b),
      curvedSmoothLaplacian g (b + a)
        (liftCExtSmooth (cExtFormCast (Nat.add_comm a b)).toLinearIsometry.toContinuousLinearMap
          (Complexify.cconj h.1.1)) = 0 := fun {a b} h => by
    have h0 : curvedSmoothLaplacian g (a + b) h.1.1 = 0 := h.2
    rw [curvedSmoothLaplacian_liftCExtSmooth_cast g (Nat.add_comm a b),
      curvedSmoothLaplacian_cconj, h0, map_zero, map_zero]
  have hc : ∀ {u v : ℕ} (he : u = v) (x : ComplexSmoothForm m u),
      Complexify.cconj (liftCExtSmooth (cExtFormCast he
        ).toLinearIsometry.toContinuousLinearMap x) =
      liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap
        (Complexify.cconj x) := by
    intro u v he x; subst he
    rw [liftCExtSmooth_cast_refl, liftCExtSmooth_cast_refl]
  { toFun := fun h => ⟨⟨_, hmap h⟩, hharm h⟩
    invFun := fun h => ⟨⟨_, hmap h⟩, hharm h⟩
    left_inv := fun h => Subtype.ext (Subtype.ext (by
      dsimp only
      rw [hc, Complexify.cconj_cconj, liftCExtSmooth_cast_cast, liftCExtSmooth_cast_refl]))
    right_inv := fun h => Subtype.ext (Subtype.ext (by
      dsimp only
      rw [hc, Complexify.cconj_cconj, liftCExtSmooth_cast_cast, liftCExtSmooth_cast_refl]))
    map_add' := fun h₁ h₂ => Subtype.ext (Subtype.ext (by
      have hadd : Complexify.cconj (h₁.1.1 + h₂.1.1) =
          Complexify.cconj h₁.1.1 + Complexify.cconj h₂.1.1 := map_add _ _ _
      change liftCExtSmooth _ (Complexify.cconj (h₁.1.1 + h₂.1.1)) =
        liftCExtSmooth _ (Complexify.cconj h₁.1.1) + liftCExtSmooth _ (Complexify.cconj h₂.1.1)
      rw [hadd, map_add]))
    map_smul' := fun z h => Subtype.ext (Subtype.ext (by
      change liftCExtSmooth _ (Complexify.cconj (z • h.1.1)) =
        conj z • liftCExtSmooth _ (Complexify.cconj h.1.1)
      rw [Complexify.cconj_smul_complex, map_smul])) }

/-- Curved Hodge symmetry dimension equality: `h^{p,q}_g = h^{q,p}_g`. -/
theorem curvedHodgeSymmetry_finrank {m : ℕ} (g : SmoothKahlerMetric m) (p q : ℕ) :
    Module.finrank ℂ (curvedHarmonicPQ g p q) = Module.finrank ℂ (curvedHarmonicPQ g q p) := by
  rw [finrank_curvedHarmonicPQ, finrank_curvedHarmonicPQ, mul_comm]

end BotgeAnalysis2Lean.Kahler
