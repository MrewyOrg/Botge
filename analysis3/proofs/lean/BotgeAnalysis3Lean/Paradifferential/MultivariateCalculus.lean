/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multivariate Calculus Engines for Paradifferential Calculus

This module provides the three pure multivariate calculus engines consumed by
`Paralinearization.lean` (Theorem 4.2) and `SymbolicCalculus.lean` (Theorem 4.3):

1. **Multivariate iterated Fréchet Leibniz rules** (`norm_iteratedFDeriv_mul_le_leibniz`,
   `norm_iteratedFDeriv_smul_le_leibniz`, `norm_iteratedFDeriv_bilinear_le_leibniz`, and open-set
   `ContDiffOn` counterparts).
2. **Symmetry of `iteratedFDeriv ℝ k` and Banach-valued multivariate Taylor expansion with
   integral remainder** (`iteratedFDeriv_comp_perm`, `iteratedFDeriv_apply_const_eq_multiIndex`,
   `mvTaylor_integral_remainder`, `mvTaylor_multiIndex_integral_remainder`, and
   `norm_mvTaylorRemainder_le`).
3. **Faà di Bruno and dyadic chain-rule derivative bounds**
   (`norm_iteratedFDeriv_comp_faaDiBruno_le`, `closedBallDerivBound`,
   `faaDiBruno_uniform_scale_le`, and `faaDiBruno_regularity_gain_le`) for `C^k` compositions
   `F ∘ u` with both uniform `Λ^m` and regularity-gain `Λ^{(m-r)_+}` derivative scales.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Nat Topology ContDiff
open Set Filter

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Multivariate iterated Fréchet Leibniz rules -/

section Leibniz

/-- Multivariate iterated Fréchet Leibniz rule for multiplication in a normed `ℝ`-algebra. -/
theorem norm_iteratedFDeriv_mul_le_leibniz {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A]
    {g h : E → A} {N : ℕ∞ω} (hg : ContDiff ℝ N g) (hh : ContDiff ℝ N h)
    (x : E) {k : ℕ} (hk : (k : ℕ∞ω) ≤ N) :
    ‖iteratedFDeriv ℝ k (fun y => g y * h y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (k - i) h x‖ :=
  norm_iteratedFDeriv_mul_le hg hh x hk

/-- Multivariate iterated Fréchet Leibniz rule for scalar multiplication `g y • h y`. -/
theorem norm_iteratedFDeriv_smul_le_leibniz {E 𝕜' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜' F] [IsScalarTower ℝ 𝕜' F]
    {g : E → 𝕜'} {h : E → F} {N : ℕ∞ω} (hg : ContDiff ℝ N g) (hh : ContDiff ℝ N h)
    (x : E) {k : ℕ} (hk : (k : ℕ∞ω) ≤ N) :
    ‖iteratedFDeriv ℝ k (fun y => g y • h y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (k - i) h x‖ :=
  norm_iteratedFDeriv_smul_le hg hh x hk

/-- Multivariate iterated Fréchet Leibniz rule for a continuous bilinear map `B`. -/
theorem norm_iteratedFDeriv_bilinear_le_leibniz {D E F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {g : D → E} {h : D → F} {N : ℕ∞ω}
    (hg : ContDiff ℝ N g) (hh : ContDiff ℝ N h) (x : D) {k : ℕ} (hk : (k : ℕ∞ω) ≤ N) :
    ‖iteratedFDeriv ℝ k (fun y => B (g y) (h y)) x‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (k - i) h x‖ :=
  B.norm_iteratedFDeriv_le_of_bilinear hg hh x hk

/-- Multivariate iterated Fréchet Leibniz rule for multiplication on an open set `s`. -/
theorem norm_iteratedFDerivWithin_mul_le_leibniz {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A]
    {g h : E → A} {N : ℕ∞ω} {s : Set E} (hs : IsOpen s)
    (hg : ContDiffOn ℝ N g s) (hh : ContDiffOn ℝ N h s)
    {x : E} (hx : x ∈ s) {k : ℕ} (hk : (k : ℕ∞ω) ≤ N) :
    ‖iteratedFDeriv ℝ k (fun y => g y * h y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (k - i) h x‖ := by
  have hle := norm_iteratedFDerivWithin_mul_le hg hh hs.uniqueDiffOn hx hk
  rw [iteratedFDerivWithin_of_isOpen k hs hx] at hle
  refine hle.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (k - i) hs hx]

/-- Multivariate iterated Fréchet Leibniz rule for scalar multiplication on an open set `s`. -/
theorem norm_iteratedFDerivWithin_smul_le_leibniz {E 𝕜' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜' F] [IsScalarTower ℝ 𝕜' F]
    {g : E → 𝕜'} {h : E → F} {N : ℕ∞ω} {s : Set E} (hs : IsOpen s)
    (hg : ContDiffOn ℝ N g s) (hh : ContDiffOn ℝ N h s)
    {x : E} (hx : x ∈ s) {k : ℕ} (hk : (k : ℕ∞ω) ≤ N) :
    ‖iteratedFDeriv ℝ k (fun y => g y • h y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (k - i) h x‖ := by
  have hle := norm_iteratedFDerivWithin_smul_le hg hh hs.uniqueDiffOn hx hk
  rw [iteratedFDerivWithin_of_isOpen k hs hx] at hle
  refine hle.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (k - i) hs hx]

end Leibniz

/-! ### 2. Symmetry of `iteratedFDeriv ℝ k` and multi-index expansion -/

section MultiIndex

/-- **Full permutation symmetry of `iteratedFDeriv ℝ k`** for `C^k` maps from `ℝⁿ` into any
real normed space `E`: for every `σ : Equiv.Perm (Fin k)` and `v : Fin k → ℝⁿ`,
`iteratedFDeriv ℝ k f x (v ∘ σ) = iteratedFDeriv ℝ k f x v`. -/
theorem iteratedFDeriv_comp_perm {n : ℕ} :
    ∀ (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : EuclideanSpace ℝ (Fin n) → E}, ContDiff ℝ k f →
      ∀ (x : EuclideanSpace ℝ (Fin n)) (v : Fin k → EuclideanSpace ℝ (Fin n))
        (σ : Equiv.Perm (Fin k)),
        iteratedFDeriv ℝ k f x (v ∘ σ) = iteratedFDeriv ℝ k f x v
  | 0, _, _, _, _, _, _, _, σ => by
    have h1 : σ = 1 := Subsingleton.elim _ _
    subst h1; rfl
  | 1, _, _, _, _, _, _, _, σ => by
    have h1 : σ = 1 := Subsingleton.elim _ _
    subst h1; rfl
  | k + 2, E, _, _, f, hf, x, v, σ => by
    -- Step A: permutations fixing `0` preserve `iteratedFDeriv ℝ (k + 2) f x` via IH on `k + 1`.
    have hfix0 : ∀ (τ : Equiv.Perm (Fin (k + 1))) (w : Fin (k + 2) → EuclideanSpace ℝ (Fin n)),
        iteratedFDeriv ℝ (k + 2) f x (Fin.cons (w 0) (Fin.tail w ∘ τ)) =
          iteratedFDeriv ℝ (k + 2) f x w := by
      intro τ w
      let L : (EuclideanSpace ℝ (Fin n) [×k + 1]→L[ℝ] E) →L[ℝ]
          (EuclideanSpace ℝ (Fin n) [×k + 1]→L[ℝ] E) :=
        LinearMap.mkContinuous
          { toFun := fun M => M.domDomCongr τ
            map_add' := fun x y => by ext u; simp [ContinuousMultilinearMap.domDomCongr_apply]
            map_smul' := fun c x => by ext u; simp [ContinuousMultilinearMap.domDomCongr_apply] } 1
          (fun M => by
            rw [one_mul]
            exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg M) fun u => by
              change ‖(M.domDomCongr τ) u‖ ≤ ‖M‖ * ∏ i, ‖u i‖
              rw [ContinuousMultilinearMap.domDomCongr_apply]
              have h := M.le_opNorm (fun i => u (τ i))
              simpa [Equiv.prod_comp τ (fun i => ‖u i‖)] using h)
      have hL_apply : ∀ (M : EuclideanSpace ℝ (Fin n) [×k + 1]→L[ℝ] E)
          (u : Fin (k + 1) → EuclideanSpace ℝ (Fin n)), (L M) u = M (u ∘ τ) := fun M u => by
        change (M.domDomCongr τ) u = M (u ∘ τ)
        rw [ContinuousMultilinearMap.domDomCongr_apply]
        rfl
      have hf1 : ContDiff ℝ (k + 1 : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ (k + 1))
      have hfun_eq : (fun y => L (iteratedFDeriv ℝ (k + 1) f y)) = iteratedFDeriv ℝ (k + 1) f := by
        ext y u
        rw [hL_apply]
        exact iteratedFDeriv_comp_perm (k + 1) hf1 y u τ
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) f) x :=
        (hf.differentiable_iteratedFDeriv (m := k + 1) (by exact_mod_cast Nat.lt_succ_self (k + 1)))
          x
      have hfderiv : fderiv ℝ (fun y => L (iteratedFDeriv ℝ (k + 1) f y)) x =
          L.comp (fderiv ℝ (iteratedFDeriv ℝ (k + 1) f) x) :=
        (L.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      have heq_fderiv :
          L (fderiv ℝ (iteratedFDeriv ℝ (k + 1) f) x (w 0)) =
            fderiv ℝ (iteratedFDeriv ℝ (k + 1) f) x (w 0) := by
        have h := congrArg (fun g => fderiv ℝ g x (w 0)) hfun_eq
        rw [hfderiv] at h
        exact h
      have hstep := congrArg (fun M => M (Fin.tail w)) heq_fderiv
      rw [hL_apply] at hstep
      have hcur1 : iteratedFDeriv ℝ (k + 2) f x (Fin.cons (w 0) (Fin.tail w ∘ τ)) =
          (fderiv ℝ (iteratedFDeriv ℝ (k + 1) f) x (w 0)) (Fin.tail w ∘ τ) := by
        rw [iteratedFDeriv_succ_apply_left]
        simp [Fin.cons_zero, Fin.tail_cons]
      have hcur2 : iteratedFDeriv ℝ (k + 2) f x w =
          (fderiv ℝ (iteratedFDeriv ℝ (k + 1) f) x (w 0)) (Fin.tail w) := by
        rw [iteratedFDeriv_succ_apply_left]
      rw [hcur1, hcur2, hstep]
    -- Step B: swapping positions `0` and `1` preserves `iteratedFDeriv ℝ (k + 2) f x` via Schwarz.
    have hswap01 : ∀ (w : Fin (k + 2) → EuclideanSpace ℝ (Fin n)),
        iteratedFDeriv ℝ (k + 2) f x (w ∘ Equiv.swap 0 1) =
          iteratedFDeriv ℝ (k + 2) f x w := by
      intro w
      have hgk : ContDiff ℝ (2 : ℕ) (iteratedFDeriv ℝ k f) :=
        hf.iteratedFDeriv_right (i := k) (m := (2 : ℕ)) (by
          norm_cast
          omega)
      have hsymm : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ k f) x :=
        hgk.contDiffAt.isSymmSndFDerivAt (by simp)
      have h2eq : iteratedFDeriv ℝ 2 (iteratedFDeriv ℝ k f) x ![w 1, w 0] =
          iteratedFDeriv ℝ 2 (iteratedFDeriv ℝ k f) x ![w 0, w 1] :=
        hsymm.iteratedFDeriv_cons
      have h_eval : ∀ u : Fin (k + 2) → EuclideanSpace ℝ (Fin n),
          iteratedFDeriv ℝ (k + 2) f x u =
            iteratedFDeriv ℝ 2 (iteratedFDeriv ℝ k f) x ![u 0, u 1] (Fin.tail (Fin.tail u)) := by
        intro u
        rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_two_apply]
        have hfd : fderiv ℝ (iteratedFDeriv ℝ (k + 1) f) x (u 0) =
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin n))
              E).symm (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k f)) x (u 0)) := by
          let eL := (continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin n)) E).symm.toContinuousLinearEquiv
            |>.toContinuousLinearMap
          have hcur : iteratedFDeriv ℝ (k + 1) f = eL ∘ fderiv ℝ (iteratedFDeriv ℝ k f) := by
            ext y m
            simp [eL, iteratedFDeriv_succ_apply_left]
          have hgk11 : ContDiff ℝ ((1 : ℕ∞ω) + 1) (iteratedFDeriv ℝ k f) := by
            simpa [one_add_one_eq_two] using hgk
          have hd : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ k f)) x :=
            ((contDiff_succ_iff_fderiv.mp hgk11).2.2.differentiable (by simp)) x
          rw [hcur, (eL.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
          rfl
        rw [hfd]
        rfl
      rw [h_eval (w ∘ Equiv.swap 0 1), h_eval w]
      have htail : Fin.tail (Fin.tail (w ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail w) := by
        ext i
        simp only [Fin.tail, Function.comp_apply]
        have hne0 : i.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
        have hne1 : i.succ.succ ≠ (1 : Fin (k + 2)) := by
          intro h
          have : (i.succ.succ : ℕ) = 1 := congrArg Fin.val h
          simp at this
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      have h01 : ![(w ∘ Equiv.swap 0 1) 0, (w ∘ Equiv.swap 0 1) 1] = ![w 1, w 0] := by
        ext i; fin_cases i <;> simp
      rw [htail, h01, h2eq]
    -- Step C: any transposition `Equiv.swap i j` preserves `iteratedFDeriv ℝ (k + 2) f x`.
    have hfix0_perm : ∀ (ρ : Equiv.Perm (Fin (k + 2))), ρ 0 = 0 →
        ∀ w : Fin (k + 2) → EuclideanSpace ℝ (Fin n),
          iteratedFDeriv ℝ (k + 2) f x (w ∘ ρ) = iteratedFDeriv ℝ (k + 2) f x w := by
      intro ρ hρ0 w
      have hsucc : ∀ i : Fin (k + 1), ρ i.succ ≠ 0 := fun i h =>
        Fin.succ_ne_zero i (ρ.injective (h.trans hρ0.symm))
      have hsucc_inv : ∀ i : Fin (k + 1), ρ.symm i.succ ≠ 0 := fun i h =>
        Fin.succ_ne_zero i (ρ.symm.injective (h.trans (ρ.symm_apply_eq.mpr hρ0.symm).symm))
      let τ : Equiv.Perm (Fin (k + 1)) :=
        { toFun := fun i => (ρ i.succ).pred (hsucc i)
          invFun := fun i => (ρ.symm i.succ).pred (hsucc_inv i)
          left_inv := fun i => by
            apply Fin.succ_injective
            dsimp only
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.symm_apply_apply]
          right_inv := fun i => by
            apply Fin.succ_injective
            dsimp only
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.apply_symm_apply] }
      have hcons : w ∘ ρ = Fin.cons (w 0) (Fin.tail w ∘ τ) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [hρ0]
        · simp [Fin.tail, τ]
      rw [hcons]
      exact hfix0 τ w
    have hswap : ∀ (i j : Fin (k + 2)) (w : Fin (k + 2) → EuclideanSpace ℝ (Fin n)),
        iteratedFDeriv ℝ (k + 2) f x (w ∘ Equiv.swap i j) =
          iteratedFDeriv ℝ (k + 2) f x w := by
      intro i j w
      have h10 : (1 : Fin (k + 2)) ≠ 0 := by
        intro h
        have hv : ((1 : Fin (k + 2)) : ℕ) = 0 := congrArg Fin.val h
        simp at hv
      by_cases hij : i = j
      · subst hij; simp
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : j ≠ 0 := Ne.symm hij
        have hconj : Equiv.swap (0 : Fin (k + 2)) j =
            Equiv.swap 1 j * Equiv.swap 0 1 * Equiv.swap 1 j := by
          ext a
          simp only [Equiv.Perm.mul_apply]
          by_cases ha0 : a = 0
          · subst ha0
            rw [Equiv.swap_apply_of_ne_of_ne h10.symm hj0.symm, Equiv.swap_apply_left,
              Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases haj : a = j
            · subst haj
              rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne h10.symm hj0.symm]
            · by_cases ha1 : a = 1
              · subst ha1
                rw [Equiv.swap_apply_of_ne_of_ne ha0 haj, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne hj0 (Ne.symm haj), Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne ha0 haj, Equiv.swap_apply_of_ne_of_ne ha1 haj,
                  Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_of_ne_of_ne ha1 haj]
        have h1j0 : Equiv.swap (1 : Fin (k + 2)) j 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne h10.symm hj0.symm
        rw [hconj]
        change iteratedFDeriv ℝ (k + 2) f x
          (((w ∘ Equiv.swap 1 j) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 j) = _
        rw [hfix0_perm _ h1j0, hswap01, hfix0_perm _ h1j0]
      · by_cases hj0 : j = 0
        · subst hj0
          rw [Equiv.swap_comm]
          have hconj : Equiv.swap (0 : Fin (k + 2)) i =
              Equiv.swap 1 i * Equiv.swap 0 1 * Equiv.swap 1 i := by
            ext a
            simp only [Equiv.Perm.mul_apply]
            by_cases ha0 : a = 0
            · subst ha0
              rw [Equiv.swap_apply_of_ne_of_ne h10.symm (Ne.symm hi0), Equiv.swap_apply_left,
                Equiv.swap_apply_left, Equiv.swap_apply_left]
            · by_cases hai : a = i
              · subst hai
                rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne h10.symm (Ne.symm hi0)]
              · by_cases ha1 : a = 1
                · subst ha1
                  rw [Equiv.swap_apply_of_ne_of_ne ha0 hai, Equiv.swap_apply_left,
                    Equiv.swap_apply_of_ne_of_ne hi0 (Ne.symm hai), Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne ha0 hai, Equiv.swap_apply_of_ne_of_ne ha1 hai,
                    Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_of_ne_of_ne ha1 hai]
          have h1i0 : Equiv.swap (1 : Fin (k + 2)) i 0 = 0 :=
            Equiv.swap_apply_of_ne_of_ne h10.symm (Ne.symm hi0)
          rw [hconj]
          change iteratedFDeriv ℝ (k + 2) f x
            (((w ∘ Equiv.swap 1 i) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 i) = _
          rw [hfix0_perm _ h1i0, hswap01, hfix0_perm _ h1i0]
        · exact hfix0_perm (Equiv.swap i j)
            (Equiv.swap_apply_of_ne_of_ne (Ne.symm hi0) (Ne.symm hj0)) w
    -- Step D: induct on `σ` via `Equiv.Perm.swap_induction_on`.
    induction σ using Equiv.Perm.swap_induction_on generalizing v with
    | one => rfl
    | swap_mul τ a b _ ih =>
      change iteratedFDeriv ℝ (k + 2) f x ((v ∘ Equiv.swap a b) ∘ τ) = _
      rw [ih (v ∘ Equiv.swap a b), hswap a b v]

/-- Order `|α| = ∑ i, α i` of a multi-index `α : Fin n → ℕ`. -/
def multiIndexAbs {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, α i

/-- Multi-index factorial `α! = ∏ i, (α i)!`. -/
def multiIndexFact {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, (α i)!

theorem multiIndexFact_pos {n : ℕ} (α : Fin n → ℕ) : 0 < multiIndexFact α :=
  Finset.prod_pos fun i _ => Nat.factorial_pos (α i)

/-- Monomial `η^α = ∏ i, (η i)^(α i)` for `α : Fin n → ℕ` and `η ∈ ℝⁿ`. -/
def multiIndexMonomial {n : ℕ} (α : Fin n → ℕ) (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, (η i) ^ (α i)

/-- Multi-index `α i = #{j : Fin k | σ j = i}` recording coordinate multiplicities of `σ`. -/
def multiIndexOfFun {n k : ℕ} (σ : Fin k → Fin n) : Fin n → ℕ :=
  fun i => (Finset.univ.filter (fun j : Fin k => σ j = i)).card

theorem multiIndexAbs_ofFun {n k : ℕ} (σ : Fin k → Fin n) :
    multiIndexAbs (multiIndexOfFun σ) = k := by
  unfold multiIndexAbs multiIndexOfFun
  have h := Finset.card_eq_sum_card_fiberwise (f := σ) (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

/-- Finite shell of all multi-indices `α : Fin n → ℕ` with `|α| = k`. -/
def multiIndexShell (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter
    (fun α => multiIndexAbs α = k)

theorem mem_multiIndexShell_iff {n k : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndexShell n k ↔ multiIndexAbs α = k := by
  simp only [multiIndexShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ multiIndexAbs α :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Finite ball of all multi-indices `α : Fin n → ℕ` with `|α| < N`. -/
def multiIndexBall (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range N).filter
    (fun α => multiIndexAbs α < N)

theorem mem_multiIndexBall_iff {n N : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndexBall n N ↔ multiIndexAbs α < N := by
  simp only [multiIndexBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ multiIndexAbs α :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Every multi-index `α : Fin n → ℕ` is realized as `multiIndexOfFun σ` for some
`σ : Fin (multiIndexAbs α) → Fin n`. -/
theorem exists_fun_with_multiIndex {n : ℕ} (α : Fin n → ℕ) :
    ∃ σ : Fin (multiIndexAbs α) → Fin n, multiIndexOfFun σ = α := by
  have hcard : Fintype.card (Σ i : Fin n, Fin (α i)) = Fintype.card (Fin (multiIndexAbs α)) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin, multiIndexAbs]
  let e : Fin (multiIndexAbs α) ≃ Σ i : Fin n, Fin (α i) :=
    (Fintype.equivOfCardEq hcard).symm
  refine ⟨fun j => (e j).1, ?_⟩
  ext i
  unfold multiIndexOfFun
  have hfib : Fintype.card {j : Fin (multiIndexAbs α) // (e j).1 = i} =
      Fintype.card (Fin (α i)) := by
    refine Fintype.card_congr
      { toFun := fun ⟨j, hj⟩ => (e j).2.cast (congrArg α hj)
        invFun := fun m => ⟨e.symm ⟨i, m⟩, by simp⟩
        left_inv := fun ⟨j, hj⟩ => by
          apply Subtype.ext
          simp only
          have hpair : (⟨i, (e j).2.cast (congrArg α hj)⟩ : Σ r : Fin n, Fin (α r)) = e j := by
            cases hj
            rfl
          rw [hpair, Equiv.symm_apply_apply]
        right_inv := fun m => by
          apply Fin.ext
          simp only [Fin.val_cast]
          rw [Equiv.apply_symm_apply] }
  rw [← Fintype.card_subtype, hfib, Fintype.card_fin]

/-- Canonical coordinate tuple realizing a multi-index `α : Fin n → ℕ`. -/
def multiIndexTuple {n : ℕ} (α : Fin n → ℕ) : Fin (multiIndexAbs α) → Fin n :=
  Classical.choose (exists_fun_with_multiIndex α)

theorem multiIndexOfFun_tuple {n : ℕ} (α : Fin n → ℕ) :
    multiIndexOfFun (multiIndexTuple α) = α :=
  Classical.choose_spec (exists_fun_with_multiIndex α)

/-- Coordinate partial derivative `∂^α f(ξ)` obtained by evaluating `iteratedFDeriv ℝ |α| f ξ`
on the canonical standard basis tuple of multi-index `α`. -/
def partialDerivMulti {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → E)
    (ξ : EuclideanSpace ℝ (Fin n)) : E :=
  iteratedFDeriv ℝ (multiIndexAbs α) f ξ
    (fun j => EuclideanSpace.single (multiIndexTuple α j) (1 : ℝ))

/-- Two tuples `σ₁, σ₂ : Fin k → Fin n` have the same multi-index iff they differ by a
permutation of `Fin k`. -/
theorem exists_perm_of_multiIndexOfFun_eq {n k : ℕ} {σ₁ σ₂ : Fin k → Fin n}
    (h : multiIndexOfFun σ₁ = multiIndexOfFun σ₂) :
    ∃ π : Equiv.Perm (Fin k), σ₁ = σ₂ ∘ π := by
  have hfib : ∀ i : Fin n,
      Fintype.card {j : Fin k // σ₁ j = i} = Fintype.card {j : Fin k // σ₂ j = i} := fun i => by
    have hi := congrFun h i
    simpa only [multiIndexOfFun, Fintype.card_subtype] using hi
  let e_fib : ∀ i : Fin n, {j : Fin k // σ₁ j = i} ≃ {j : Fin k // σ₂ j = i} :=
    fun i => Fintype.equivOfCardEq (hfib i)
  let π : Equiv.Perm (Fin k) :=
    (Equiv.sigmaFiberEquiv σ₁).symm.trans
      ((Equiv.sigmaCongrRight e_fib).trans (Equiv.sigmaFiberEquiv σ₂))
  refine ⟨π, ?_⟩
  funext j
  change σ₁ j = σ₂ ((e_fib (σ₁ j) ⟨j, rfl⟩).1)
  exact (e_fib (σ₁ j) ⟨j, rfl⟩).2.symm

/-- Exact multinomial counting identity: for `|α| = k`,
`#{σ : Fin k → Fin n | multiIndexOfFun σ = α} * α! = k!`. -/
theorem card_multiIndexFiber_mul_fact {n k : ℕ} {α : Fin n → ℕ} (hα : multiIndexAbs α = k) :
    (Finset.univ.filter (fun σ : Fin k → Fin n => multiIndexOfFun σ = α)).card *
        multiIndexFact α = k ! := by
  have hex : ∃ σ₀ : Fin k → Fin n, multiIndexOfFun σ₀ = α := by
    subst hα
    exact exists_fun_with_multiIndex α
  rcases hex with ⟨σ₀, hσ₀⟩
  let S : Finset (Fin k → Fin n) := Finset.univ.filter (fun σ => multiIndexOfFun σ = α)
  let H := ∀ i : Fin n, Equiv.Perm {j : Fin k // σ₀ j = i}
  have hcardH : Fintype.card H = multiIndexFact α := by
    rw [Fintype.card_pi]
    unfold multiIndexFact
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_perm]
    have hi := congrFun hσ₀ i
    simpa only [multiIndexOfFun, Fintype.card_subtype] using congrArg Nat.factorial hi
  let Φ : Equiv.Perm (Fin k) → Fin k → Fin n := fun π => σ₀ ∘ π
  have hmaps : ∀ π : Equiv.Perm (Fin k), Φ π ∈ S := fun π => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hσ₀]
    ext i
    simp only [multiIndexOfFun, Φ, Function.comp_apply]
    have hcard_eq : Fintype.card {j : Fin k // σ₀ (π j) = i} =
        Fintype.card {j : Fin k // σ₀ j = i} :=
      Fintype.card_congr
        { toFun := fun ⟨j, hj⟩ => ⟨π j, hj⟩
          invFun := fun ⟨j, hj⟩ => ⟨π.symm j, by simpa using hj⟩
          left_inv := fun ⟨j, _⟩ => by simp
          right_inv := fun ⟨j, _⟩ => by simp }
    simpa only [Fintype.card_subtype] using hcard_eq
  have hfib_card : ∀ σ ∈ S, (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => Φ π = σ)).card =
      Fintype.card H := by
    intro σ hσ
    have hσ_eq : multiIndexOfFun σ = multiIndexOfFun σ₀ := by
      rw [hσ₀]
      exact (Finset.mem_filter.mp hσ).2
    rcases exists_perm_of_multiIndexOfFun_eq hσ_eq with ⟨π₀, hπ₀⟩
    have hfib_equiv : {π : Equiv.Perm (Fin k) // Φ π = σ} ≃ H := by
      -- Map `π` to the fiberwise permutation `π * π₀⁻¹` stabilizing `σ₀`.
      let e1 : {π : Equiv.Perm (Fin k) // Φ π = σ} ≃
          {τ : Equiv.Perm (Fin k) // σ₀ ∘ τ = σ₀} :=
        { toFun := fun ⟨π, hπ⟩ => ⟨π * π₀⁻¹, by
            ext j
            have h1 := congrFun hπ (π₀⁻¹ j)
            have h2 := congrFun hπ₀ (π₀⁻¹ j)
            simp only [Φ, Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
            rw [h1, h2]
            simp⟩
          invFun := fun ⟨τ, hτ⟩ => ⟨τ * π₀, by
            ext j
            have h1 := congrFun hτ (π₀ j)
            have h2 := congrFun hπ₀ j
            simp only [Φ, Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
            rw [h1, ← h2]⟩
          left_inv := fun ⟨π, _⟩ => by ext j; simp
          right_inv := fun ⟨τ, _⟩ => by ext j; simp }
      let e2 : {τ : Equiv.Perm (Fin k) // σ₀ ∘ τ = σ₀} ≃ H :=
        { toFun := fun ⟨τ, hτ⟩ i =>
            { toFun := fun ⟨j, hj⟩ => ⟨τ j, by
                have := congrFun hτ j
                simpa [Function.comp_apply, hj] using this⟩
              invFun := fun ⟨j, hj⟩ => ⟨τ.symm j, by
                have := congrFun hτ (τ.symm j)
                simpa [Function.comp_apply, hj] using this.symm⟩
              left_inv := fun ⟨j, _⟩ => by simp
              right_inv := fun ⟨j, _⟩ => by simp }
          invFun := fun g =>
            ⟨(Equiv.sigmaFiberEquiv σ₀).symm.trans
              ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv σ₀)), by
              funext j
              change σ₀ ((g (σ₀ j) ⟨j, rfl⟩).1) = σ₀ j
              exact (g (σ₀ j) ⟨j, rfl⟩).2⟩
          left_inv := fun ⟨τ, hτ⟩ => by
            ext j
            rfl
          right_inv := fun g => by
            ext i ⟨j, hj⟩
            subst hj
            rfl }
      exact e1.trans e2
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr hfib_equiv
  have hsum := Finset.card_eq_sum_card_fiberwise (f := Φ)
    (s := (Finset.univ : Finset (Equiv.Perm (Fin k)))) (t := S) (fun π _ => hmaps π)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  have hconst : ∑ σ ∈ S, (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => Φ π = σ)).card =
      S.card * Fintype.card H := by
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
  rw [hconst, hcardH] at hsum
  exact hsum.symm

/-- **Multi-index expansion of the `k`-th Fréchet directional derivative**:
for `ContDiff ℝ k f` (`f : ℝⁿ → E`),
`(k!)⁻¹ • iteratedFDeriv ℝ k f ξ (fun _ => η) =
∑_{|α| = k} ((α!)⁻¹ * η^α) • ∂^α f(ξ)`. -/
theorem iteratedFDeriv_apply_const_eq_multiIndex {n k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : ContDiff ℝ k f)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    ((k ! : ℝ)⁻¹) • iteratedFDeriv ℝ k f ξ (fun _ => η) =
      ∑ α ∈ multiIndexShell n k,
        ((multiIndexFact α : ℝ)⁻¹ * multiIndexMonomial α η) • partialDerivMulti α f ξ := by
  -- Expand `η = ∑ i, η i • e_i` and apply multilinearity of `iteratedFDeriv ℝ k f ξ`.
  have hη_eq : η = ∑ i : Fin n, (η i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  have hmul_sum : iteratedFDeriv ℝ k f ξ (fun _ : Fin k => η) =
      ∑ σ : Fin k → Fin n, (∏ j : Fin k, η (σ j)) •
        iteratedFDeriv ℝ k f ξ (fun j => EuclideanSpace.single (σ j) (1 : ℝ)) := by
    conv_lhs => rw [hη_eq]
    rw [ContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ]
  -- Group `σ : Fin k → Fin n` by `multiIndexOfFun σ ∈ multiIndexShell n k`.
  have hgroup :
      ∑ σ : Fin k → Fin n, (∏ j : Fin k, η (σ j)) •
          iteratedFDeriv ℝ k f ξ (fun j => EuclideanSpace.single (σ j) (1 : ℝ)) =
        ∑ α ∈ multiIndexShell n k,
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin n => multiIndexOfFun σ = α),
            (∏ j : Fin k, η (σ j)) •
              iteratedFDeriv ℝ k f ξ (fun j => EuclideanSpace.single (σ j) (1 : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : Fin k → Fin n => multiIndexOfFun σ)
      (fun σ _ => mem_multiIndexShell_iff.mpr (multiIndexAbs_ofFun σ))]
  rw [hmul_sum, hgroup, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα_abs : multiIndexAbs α = k := mem_multiIndexShell_iff.mp hα
  -- Every `σ` in the `α`-fiber gives the same monomial `η^α` and the same derivative `∂^α f(ξ)`.
  have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin n => multiIndexOfFun σ = α),
      (∏ j : Fin k, η (σ j)) •
        iteratedFDeriv ℝ k f ξ (fun j => EuclideanSpace.single (σ j) (1 : ℝ)) =
        (multiIndexMonomial α η) • partialDerivMulti α f ξ := by
    intro σ hσ
    have hσ_eq : multiIndexOfFun σ = α := (Finset.mem_filter.mp hσ).2
    have hmon : ∏ j : Fin k, η (σ j) = multiIndexMonomial α η := by
      unfold multiIndexMonomial
      rw [← Finset.prod_fiberwise_of_maps_to (g := σ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcon : ∏ j ∈ Finset.univ.filter (fun j : Fin k => σ j = i), η (σ j) =
          ∏ _j ∈ Finset.univ.filter (fun j : Fin k => σ j = i), η i :=
        Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hcon, Finset.prod_const]
      have hi := congrFun hσ_eq i
      simpa only [multiIndexOfFun] using congrArg (fun m => (η i) ^ m) hi
    have hderiv : iteratedFDeriv ℝ k f ξ (fun j => EuclideanSpace.single (σ j) (1 : ℝ)) =
        partialDerivMulti α f ξ := by
      unfold partialDerivMulti
      subst hα_abs
      have hσ_tup : multiIndexOfFun σ = multiIndexOfFun (multiIndexTuple α) := by
        rw [hσ_eq, multiIndexOfFun_tuple]
      rcases exists_perm_of_multiIndexOfFun_eq hσ_tup with ⟨π, hπ⟩
      rw [hπ]
      exact iteratedFDeriv_comp_perm (multiIndexAbs α) hf ξ
        (fun j => EuclideanSpace.single (multiIndexTuple α j) (1 : ℝ)) π
    rw [hmon, hderiv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul]
  congr 1
  have hcard := card_multiIndexFiber_mul_fact hα_abs
  have hcardR :
      ((Finset.univ.filter (fun σ : Fin k → Fin n => multiIndexOfFun σ = α)).card : ℝ) *
        (multiIndexFact α : ℝ) = (k ! : ℝ) := by
    exact_mod_cast hcard
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have haf : (multiIndexFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiIndexFact_pos α).ne'
  have hcoef : ((k ! : ℝ)⁻¹) *
      ((Finset.univ.filter (fun σ : Fin k → Fin n => multiIndexOfFun σ = α)).card : ℝ) =
      (multiIndexFact α : ℝ)⁻¹ := by
    field_simp [hkf, haf]
    linarith
  rw [hcoef]

end MultiIndex

/-! ### 3. Banach-valued multivariate Taylor expansion with integral remainder -/

section Taylor

/-- Along the affine line `τ ↦ ξ + τ • η`, the `k`-th scalar iterated derivative equals
`iteratedFDeriv ℝ k f (ξ + τ • η) (fun _ => η)`. -/
theorem iteratedDeriv_comp_line {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} {N : ℕ} (hf : ContDiff ℝ N f)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    ∀ k ≤ N, ∀ τ : ℝ,
      iteratedDeriv k (fun t : ℝ => f (ξ + t • η)) τ =
        iteratedFDeriv ℝ k f (ξ + τ • η) (fun _ => η) := by
  intro k
  induction k with
  | zero =>
    intro _ τ
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro hk τ
    have hk_le : k ≤ N := (Nat.le_succ k).trans hk
    have hfun : iteratedDeriv k (fun t : ℝ => f (ξ + t • η)) =
        fun t : ℝ => iteratedFDeriv ℝ k f (ξ + t • η) (fun _ => η) :=
      funext fun t => ih hk_le t
    rw [iteratedDeriv_succ, hfun]
    have hline : HasDerivAt (fun t : ℝ => ξ + t • η) η τ := by
      simpa using (hasDerivAt_id τ).smul_const η |>.const_add ξ
    have hfd : HasFDerivAt (iteratedFDeriv ℝ k f)
        (fderiv ℝ (iteratedFDeriv ℝ k f) (ξ + τ • η)) (ξ + τ • η) :=
      (hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast hk) (ξ + τ • η)).hasFDerivAt
    let evalη : (EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] E) →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) E (fun _ => η)
    have hcomp_fderiv : HasFDerivAt (fun y => evalη (iteratedFDeriv ℝ k f y))
        (evalη.comp (fderiv ℝ (iteratedFDeriv ℝ k f) (ξ + τ • η))) (ξ + τ • η) :=
      evalη.hasFDerivAt.comp (ξ + τ • η) hfd
    have hcomp : HasDerivAt ((fun y => evalη (iteratedFDeriv ℝ k f y)) ∘ fun t : ℝ => ξ + t • η)
        (evalη (fderiv ℝ (iteratedFDeriv ℝ k f) (ξ + τ • η) η)) τ :=
      hcomp_fderiv.comp_hasDerivAt τ hline
    have hderiv := hcomp.deriv
    have hcur : evalη (fderiv ℝ (iteratedFDeriv ℝ k f) (ξ + τ • η) η) =
        iteratedFDeriv ℝ (k + 1) f (ξ + τ • η) (fun _ => η) := by
      rw [iteratedFDeriv_succ_apply_left]
      rfl
    exact hderiv.trans hcur

/-- Integral remainder of order `N` in the Banach-valued multivariate Taylor expansion:
`∫ τ in 0..1, ((1 - τ)^(N - 1) / (N - 1)!) • D^N f(ξ + τ η)[η, ..., η]`. -/
def mvTaylorRemainder {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin n) → E) (N : ℕ) (ξ η : EuclideanSpace ℝ (Fin n)) : E :=
  ∫ τ in (0 : ℝ)..1,
    (((1 - τ) ^ (N - 1) / ((N - 1)! : ℝ))) • iteratedFDeriv ℝ N f (ξ + τ • η) (fun _ => η)

/-- **Banach-valued multivariate Taylor expansion with integral remainder** (Fréchet form):
for `1 ≤ N`, `ContDiff ℝ N f` (`f : ℝⁿ → E`, `E` complete), and any `ξ, η ∈ ℝⁿ`,
`f (ξ + η) = ∑_{k < N} (k!)⁻¹ • D^k f(ξ)[η, ..., η] + mvTaylorRemainder f N ξ η`. -/
theorem mvTaylor_integral_remainder {n N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hN : 1 ≤ N) (hf : ContDiff ℝ N f)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    f (ξ + η) =
      (∑ k ∈ Finset.range N, ((k ! : ℝ)⁻¹) • iteratedFDeriv ℝ k f ξ (fun _ => η)) +
        mvTaylorRemainder f N ξ η := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  let g : ℝ → E := fun t => f (ξ + t • η)
  have hline_cd : ContDiff ℝ (m + 1 : ℕ) (fun t : ℝ => ξ + t • η) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_cd : ContDiff ℝ (m + 1 : ℕ) g := hf.comp hline_cd
  have htay := taylor_integral_remainder (f := g) (x₀ := (0 : ℝ)) (x := (1 : ℝ)) (n := m)
    hg_cd.contDiffOn
  have hpoly : taylorWithinEval g m (uIcc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (m + 1), ((k ! : ℝ)⁻¹) • iteratedFDeriv ℝ k f ξ (fun _ => η) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
    have h0mem : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by simp [uIcc_of_le]
    have hderiv_within : iteratedDerivWithin k g (uIcc (0 : ℝ) 1) 0 = iteratedDeriv k g 0 := by
      have h1 := iteratedDerivWithin_eq_iteratedFDerivWithin (𝕜 := ℝ) (f := g) (n := k)
        (s := uIcc (0 : ℝ) 1) (x := 0)
      have h2 := iteratedDeriv_eq_iteratedFDeriv (𝕜 := ℝ) (f := g) (n := k) (x := 0)
      rw [h1, h2]
      have h3 := iteratedFDerivWithin_eq_iteratedFDeriv (n := k) huniq
        (hg_cd.contDiffAt.of_le (by exact_mod_cast hkm)) h0mem
      rw [h3]
    rw [hderiv_within, iteratedDeriv_comp_line hf ξ η k hkm 0]
    simp [sub_zero, one_pow]
  have hrem :
      (∫ τ in (0 : ℝ)..1,
        ((1 - τ) ^ m / (m ! : ℝ)) • iteratedDerivWithin (m + 1) g (uIcc (0 : ℝ) 1) τ) =
        mvTaylorRemainder f (m + 1) ξ η := by
    unfold mvTaylorRemainder
    simp only [Nat.add_sub_cancel]
    refine intervalIntegral.integral_congr_ae ?_
    have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
    refine Eventually.of_forall fun τ hτ => ?_
    have hτ' : τ ∈ uIcc (0 : ℝ) 1 := Set.uIoc_subset_uIcc hτ
    have hdw : iteratedDerivWithin (m + 1) g (uIcc (0 : ℝ) 1) τ = iteratedDeriv (m + 1) g τ := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv (n := m + 1) huniq hg_cd.contDiffAt hτ']
    rw [hdw, iteratedDeriv_comp_line hf ξ η (m + 1) le_rfl τ]
  have hg1 : g 1 = f (ξ + η) := by simp [g]
  rw [hg1, hpoly, hrem] at htay
  exact eq_add_of_sub_eq' htay

/-- **Banach-valued multivariate Taylor expansion with integral remainder** (multi-index form):
for `1 ≤ N`, `ContDiff ℝ N f` (`f : ℝⁿ → E`, `E` complete), and any `ξ, η ∈ ℝⁿ`,
`f (ξ + η) = ∑_{|α| < N} ((α!)⁻¹ * η^α) • ∂^α f(ξ) + mvTaylorRemainder f N ξ η`. -/
theorem mvTaylor_multiIndex_integral_remainder {n N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hN : 1 ≤ N) (hf : ContDiff ℝ N f)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    f (ξ + η) =
      (∑ α ∈ multiIndexBall n N,
        ((multiIndexFact α : ℝ)⁻¹ * multiIndexMonomial α η) • partialDerivMulti α f ξ) +
        mvTaylorRemainder f N ξ η := by
  rw [mvTaylor_integral_remainder hN hf ξ η]
  congr 1
  have hsum :
      ∑ k ∈ Finset.range N, ((k ! : ℝ)⁻¹) • iteratedFDeriv ℝ k f ξ (fun _ => η) =
        ∑ k ∈ Finset.range N, ∑ α ∈ multiIndexShell n k,
          ((multiIndexFact α : ℝ)⁻¹ * multiIndexMonomial α η) • partialDerivMulti α f ξ := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := (Finset.mem_range.mp hk).le
    exact iteratedFDeriv_apply_const_eq_multiIndex (hf.of_le (by exact_mod_cast hkN)) ξ η
  rw [hsum]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α : Fin n → ℕ => multiIndexAbs α)
    (t := Finset.range N) (fun α hα => Finset.mem_range.mpr (mem_multiIndexBall_iff.mp hα))]
  refine Finset.sum_congr rfl fun k hk => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext α
  simp only [Finset.mem_filter, mem_multiIndexBall_iff, mem_multiIndexShell_iff]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.mem_range.mp hk, h⟩⟩

/-- **Norm bound on the order-`N` multivariate Taylor integral remainder**:
if `‖iteratedFDeriv ℝ N f (ξ + τ • η)‖ ≤ M` for all `τ ∈ [0, 1]`, then
`‖mvTaylorRemainder f N ξ η‖ ≤ M * ‖η‖^N / N!`. -/
theorem norm_mvTaylorRemainder_le {n N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hN : 1 ≤ N)
    {ξ η : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hbd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ N f (ξ + τ • η)‖ ≤ M) :
    ‖mvTaylorRemainder f N ξ η‖ ≤ M * ‖η‖ ^ N / (N ! : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  unfold mvTaylorRemainder
  have hsub1 : m.succ - 1 = m := Nat.succ_sub_one m
  rw [hsub1]
  have hpt : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      ‖((1 - τ) ^ m / (m ! : ℝ)) • iteratedFDeriv ℝ (m + 1) f (ξ + τ • η) (fun _ => η)‖ ≤
        ((1 - τ) ^ m / (m ! : ℝ)) * (M * ‖η‖ ^ (m + 1)) := fun τ hτ => by
    have h1m : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
    have hfac : 0 ≤ (1 - τ) ^ m / (m ! : ℝ) := by positivity
    rw [norm_smul, Real.norm_of_nonneg hfac]
    refine mul_le_mul_of_nonneg_left ?_ hfac
    have hop := (iteratedFDeriv ℝ (m + 1) f (ξ + τ • η)).le_opNorm (fun _ => η)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right (hbd τ ⟨hτ.1.le, hτ.2⟩) (by positivity))
  have hint_rhs : IntervalIntegrable
      (fun τ : ℝ => ((1 - τ) ^ m / (m ! : ℝ)) * (M * ‖η‖ ^ (m + 1)))
      MeasureTheory.volume (0 : ℝ) 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := (1 : ℝ))
    (by norm_num) (Eventually.of_forall hpt) hint_rhs
  have hint_val : ∫ τ in (0 : ℝ)..1, (1 - τ) ^ m = ((m + 1 : ℕ) : ℝ)⁻¹ := by
    have hsub : ∫ τ in (0 : ℝ)..1, (1 - τ) ^ m = ∫ u in (0 : ℝ)..1, u ^ m := by
      have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ m) (1 : ℝ)
        (a := (0 : ℝ)) (b := (1 : ℝ))
      simpa using h
    rw [hsub]
    have hpow_deriv : ∀ (k : ℕ) (u : ℝ),
        HasDerivAt (fun x : ℝ => x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * u ^ k) u := by
      intro k
      induction k with
      | zero => intro u; simpa using hasDerivAt_id' u
      | succ k ih =>
        intro u
        have h := (ih u).mul (hasDerivAt_id' u)
        have heq : ((fun x : ℝ => x ^ (k + 1)) * fun x : ℝ => x) = fun x : ℝ => x ^ (k + 2) :=
          funext fun x => by simp [Pi.mul_apply, pow_succ]
        rw [heq] at h
        convert h using 1
        push_cast
        ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => u ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (f' := fun u : ℝ => u ^ m)
      (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun u _ => by
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have h2 := (hpow_deriv m u).div_const ((m + 1 : ℕ) : ℝ)
        rw [mul_div_cancel_left₀ (u ^ m) hne] at h2
        exact h2)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [hftc]
    simp [one_div]
  have hcalc : ∫ τ in (0 : ℝ)..1, ((1 - τ) ^ m / (m ! : ℝ)) * (M * ‖η‖ ^ (m + 1)) =
      M * ‖η‖ ^ (m + 1) / ((m + 1)! : ℝ) := by
    simp_rw [div_eq_mul_inv, mul_assoc]
    rw [intervalIntegral.integral_mul_const, hint_val]
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  exact hnorm_le.trans_eq hcalc

end Taylor

/-! ### 4. Faà di Bruno and dyadic chain-rule derivative bounds -/

section FaaDiBruno

/-- **Banach-valued Faà di Bruno norm inequality** (exact sum over `OrderedFinpartition k`):
for `ContDiff ℝ k F` and `ContDiff ℝ k u`,
`‖D^k (F ∘ u)(x)‖ ≤ ∑ c : OrderedFinpartition k,
‖D^{c.length} F(u x)‖ * ∏ i, ‖D^{c.partSize i} u(x)‖`. -/
theorem norm_iteratedFDeriv_comp_faaDiBruno_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {k : ℕ}
    (hg : ContDiff ℝ k g) (hf : ContDiff ℝ k f) (x : E) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤
      ∑ c : OrderedFinpartition k,
        ‖iteratedFDeriv ℝ c.length g (f x)‖ *
          ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ := by
  have hg_ser : HasFTaylorSeriesUpToOn k g (ftaylorSeriesWithin ℝ g Set.univ) Set.univ :=
    hg.contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ
  have hf_ser : HasFTaylorSeriesUpToOn k f (ftaylorSeriesWithin ℝ f Set.univ) Set.univ :=
    hf.contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ
  have hcomp := hg_ser.comp hf_ser (mapsTo_univ f Set.univ)
  have heq : iteratedFDeriv ℝ k (g ∘ f) x =
      ((ftaylorSeriesWithin ℝ g Set.univ (f x)).taylorComp
        (ftaylorSeriesWithin ℝ f Set.univ x)) k := by
    rw [← iteratedFDerivWithin_univ]
    exact (hcomp.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl uniqueDiffOn_univ (mem_univ x)).symm
  rw [heq, FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun c _ => ?_
  have hnorm := c.norm_compAlongOrderedFinpartition_le
    (ftaylorSeriesWithin ℝ g Set.univ (f x) c.length)
    (fun i => ftaylorSeriesWithin ℝ f Set.univ x (c.partSize i))
  simpa only [FormalMultilinearSeries.compAlongOrderedFinpartition,
    ftaylorSeriesWithin_univ, ftaylorSeries] using hnorm

/-- Explicit uniform derivative bound of `F` up to order `k` on `Metric.closedBall 0 R`. -/
def closedBallDerivBound {d : ℕ} (F : (Fin d → ℝ) → ℝ) (k : ℕ) (R : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    sSup ((fun y : Fin d → ℝ => ‖iteratedFDeriv ℝ i F y‖) '' Metric.closedBall 0 R)

theorem closedBallDerivBound_nonneg {d : ℕ} {F : (Fin d → ℝ) → ℝ} {k : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hF : ContDiff ℝ k F) :
    0 ≤ closedBallDerivBound F k R := by
  unfold closedBallDerivBound
  refine Finset.sum_nonneg fun i hi => ?_
  have h0mem : (0 : Fin d → ℝ) ∈ Metric.closedBall (0 : Fin d → ℝ) R := by simp [hR]
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcont : Continuous (fun y : Fin d → ℝ => ‖iteratedFDeriv ℝ i F y‖) :=
    (hF.continuous_iteratedFDeriv (by exact_mod_cast hik)).norm
  have hbdd : BddAbove ((fun y : Fin d → ℝ => ‖iteratedFDeriv ℝ i F y‖) ''
      Metric.closedBall (0 : Fin d → ℝ) R) :=
    ((isCompact_closedBall (0 : Fin d → ℝ) R).image hcont).bddAbove
  exact (norm_nonneg _).trans (le_csSup hbdd ⟨0, h0mem, rfl⟩)

theorem norm_iteratedFDeriv_le_closedBallDerivBound {d : ℕ} {F : (Fin d → ℝ) → ℝ} {k : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hF : ContDiff ℝ k F) {i : ℕ} (hi : i ≤ k) {y : Fin d → ℝ} (hy : ‖y‖ ≤ R) :
    ‖iteratedFDeriv ℝ i F y‖ ≤ closedBallDerivBound F k R := by
  have hy_mem : y ∈ Metric.closedBall (0 : Fin d → ℝ) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hcont : ∀ j ∈ Finset.range (k + 1),
      Continuous (fun z : Fin d → ℝ => ‖iteratedFDeriv ℝ j F z‖) := fun j hj => by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (hF.continuous_iteratedFDeriv (by exact_mod_cast hjk)).norm
  have hnonneg : ∀ j ∈ Finset.range (k + 1),
      0 ≤ sSup ((fun z : Fin d → ℝ => ‖iteratedFDeriv ℝ j F z‖) ''
        Metric.closedBall (0 : Fin d → ℝ) R) := fun j hj => by
    have h0mem : (0 : Fin d → ℝ) ∈ Metric.closedBall (0 : Fin d → ℝ) R := by simp [hR]
    have hbdd := ((isCompact_closedBall (0 : Fin d → ℝ) R).image (hcont j hj)).bddAbove
    exact (norm_nonneg _).trans (le_csSup hbdd ⟨0, h0mem, rfl⟩)
  have hbdd_i : BddAbove ((fun z : Fin d → ℝ => ‖iteratedFDeriv ℝ i F z‖) ''
      Metric.closedBall (0 : Fin d → ℝ) R) :=
    ((isCompact_closedBall (0 : Fin d → ℝ) R).image
      (hcont i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))).bddAbove
  calc
    ‖iteratedFDeriv ℝ i F y‖
        ≤ sSup ((fun z : Fin d → ℝ => ‖iteratedFDeriv ℝ i F z‖) ''
            Metric.closedBall (0 : Fin d → ℝ) R) := le_csSup hbdd_i ⟨y, hy_mem, rfl⟩
    _ ≤ closedBallDerivBound F k R :=
          Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- **Uniform-scale Faà di Bruno chain-rule bound (explicit `M_F` form)**:
if `‖D^i F(u x)‖ ≤ M_F` for `i ≤ k` and `‖D^m u(x)‖ ≤ B * Λ^m` for `1 ≤ m ≤ k` (`Λ ≥ 1`, `B ≥ 0`),
then `‖D^k (F ∘ u)(x)‖ ≤ (k! * M_F * (max 1 B)^k) * Λ^k`. -/
theorem faaDiBruno_uniform_scale_le_of_bound {n d k : ℕ}
    {F : (Fin d → ℝ) → ℝ} {u : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ)}
    (hF : ContDiff ℝ k F) (hu : ContDiff ℝ k u)
    {x : EuclideanSpace ℝ (Fin n)} {M_F B Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hF_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i F (u x)‖ ≤ M_F)
    (hu_bd : ∀ m, 1 ≤ m → m ≤ k → ‖iteratedFDeriv ℝ m u x‖ ≤ B * Λ ^ m) :
    ‖iteratedFDeriv ℝ k (F ∘ u) x‖ ≤
      ((k ! : ℝ) * M_F * (max 1 B) ^ k) * Λ ^ k := by
  have hD_bd : ∀ m, 1 ≤ m → m ≤ k → ‖iteratedFDeriv ℝ m u x‖ ≤ (max 1 B * Λ) ^ m := by
    intro m hm1 hmk
    have hB_le : B ≤ (max 1 B) ^ m := by
      calc
        B ≤ max 1 B := le_max_right 1 B
        _ = (max 1 B) ^ 1 := (pow_one _).symm
        _ ≤ (max 1 B) ^ m := pow_le_pow_right₀ (le_max_left 1 B) hm1
    calc
      ‖iteratedFDeriv ℝ m u x‖ ≤ B * Λ ^ m := hu_bd m hm1 hmk
      _ ≤ (max 1 B) ^ m * Λ ^ m := mul_le_mul_of_nonneg_right hB_le (by positivity)
      _ = (max 1 B * Λ) ^ m := (mul_pow _ _ _).symm
  have hcomp := norm_iteratedFDeriv_comp_le hF hu le_rfl x hF_bd hD_bd
  refine hcomp.trans_eq ?_
  rw [mul_pow]
  ring

/-- **Uniform-scale Faà di Bruno chain-rule bound**:
if `F : (Fin d → ℝ) → ℝ` is `C^k`, `u : ℝⁿ → (Fin d → ℝ)` is `C^k`, `‖u x‖ ≤ R` (`R ≥ 0`),
and `‖D^m u(x)‖ ≤ B * Λ^m` for `1 ≤ m ≤ k` (`Λ ≥ 1`), then
`‖D^k (F ∘ u)(x)‖ ≤ (k! * closedBallDerivBound F k R * (max 1 B)^k) * Λ^k`. -/
theorem faaDiBruno_uniform_scale_le {n d k : ℕ}
    {F : (Fin d → ℝ) → ℝ} {u : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ)}
    (hF : ContDiff ℝ k F) (hu : ContDiff ℝ k u)
    {x : EuclideanSpace ℝ (Fin n)} {R B Λ : ℝ}
    (hR : 0 ≤ R) (hΛ : 1 ≤ Λ) (hu_R : ‖u x‖ ≤ R)
    (hu_bd : ∀ m, 1 ≤ m → m ≤ k → ‖iteratedFDeriv ℝ m u x‖ ≤ B * Λ ^ m) :
    ‖iteratedFDeriv ℝ k (F ∘ u) x‖ ≤
      ((k ! : ℝ) * closedBallDerivBound F k R * (max 1 B) ^ k) * Λ ^ k :=
  faaDiBruno_uniform_scale_le_of_bound hF hu hΛ
    (fun _ hi => norm_iteratedFDeriv_le_closedBallDerivBound hR hF hi hu_R) hu_bd

/-- Key subadditivity of the truncated regularity-gain exponent `m ↦ max 0 (m - r)`:
for any finite family of nonnegative reals with sum `≤ k` and any `r ≥ 0`,
`∑ i, max 0 (m i - r) ≤ max 0 (k - r)`. -/
theorem sum_max_zero_sub_le {ι : Type*} (s : Finset ι) {m : ι → ℝ} {k r : ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (hr : 0 ≤ r) (hsum : ∑ i ∈ s, m i ≤ k) :
    ∑ i ∈ s, max 0 (m i - r) ≤ max 0 (k - r) := by
  classical
  let posSet := s.filter (fun i => r < m i)
  have hrewrite : ∑ i ∈ s, max 0 (m i - r) = ∑ i ∈ posSet, (m i - r) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : r < m i
    · simp only [h, ↓reduceIte, max_eq_right (sub_nonneg.mpr h.le)]
    · simp only [h, ↓reduceIte, max_eq_left (sub_nonpos.mpr (not_lt.mp h))]
  rw [hrewrite]
  by_cases hemp : posSet = ∅
  · rw [hemp, Finset.sum_empty]
    exact le_max_left 0 (k - r)
  · have hcard : (1 : ℝ) ≤ (posSet.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp))
    have hsub_sum : ∑ i ∈ posSet, m i ≤ ∑ i ∈ s, m i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => hm i hi)
    calc
      ∑ i ∈ posSet, (m i - r)
          = (∑ i ∈ posSet, m i) - (posSet.card : ℝ) * r := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ k - 1 * r := by nlinarith
      _ = k - r := by ring
      _ ≤ max 0 (k - r) := le_max_right 0 (k - r)

/-- **Regularity-gain Faà di Bruno chain-rule bound (explicit `M_F` form)**:
for `1 ≤ k`, `0 ≤ r` (in particular `r > 0`), `Λ ≥ 1`, `0 ≤ B`, `0 ≤ M_F`,
if `‖D^i F(u x)‖ ≤ M_F` for `i ≤ k` and `‖D^m u(x)‖ ≤ B * Λ^(max 0 (m - r))` for `1 ≤ m ≤ k`,
then `‖D^k (F ∘ u)(x)‖ ≤ (card(OrderedFinpartition k) * M_F * (max 1 B)^k) * Λ^(max 0 (k - r))`. -/
theorem faaDiBruno_regularity_gain_le_of_bound {n d k : ℕ}
    {F : (Fin d → ℝ) → ℝ} {u : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ)}
    (hF : ContDiff ℝ k F) (hu : ContDiff ℝ k u)
    {x : EuclideanSpace ℝ (Fin n)} {M_F B r Λ : ℝ}
    (hM_F : 0 ≤ M_F) (hr : 0 ≤ r) (hΛ : 1 ≤ Λ)
    (hF_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i F (u x)‖ ≤ M_F)
    (hu_bd : ∀ m, 1 ≤ m → m ≤ k →
      ‖iteratedFDeriv ℝ m u x‖ ≤ B * Λ ^ (max 0 ((m : ℝ) - r))) :
    ‖iteratedFDeriv ℝ k (F ∘ u) x‖ ≤
      ((Fintype.card (OrderedFinpartition k) : ℝ) * M_F * (max 1 B) ^ k) *
        Λ ^ (max 0 ((k : ℝ) - r)) := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hB1 : 1 ≤ max 1 B := le_max_left 1 B
  have hB_le : B ≤ max 1 B := le_max_right 1 B
  have hfaa := norm_iteratedFDeriv_comp_faaDiBruno_le hF hu x
  refine hfaa.trans ?_
  calc
    ∑ c : OrderedFinpartition k,
        ‖iteratedFDeriv ℝ c.length F (u x)‖ *
          ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) u x‖
        ≤ ∑ _c : OrderedFinpartition k,
            M_F * ((max 1 B) ^ k * Λ ^ (max 0 ((k : ℝ) - r))) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hclen : c.length ≤ k := c.length_le
          have hF_c : ‖iteratedFDeriv ℝ c.length F (u x)‖ ≤ M_F := hF_bd c.length hclen
          have hsum_parts : ∑ i : Fin c.length, (c.partSize i : ℝ) ≤ (k : ℝ) := by
            have hnat : ∑ i : Fin c.length, c.partSize i ≤ k := by
              have hcard := Fintype.card_le_of_injective _ c.emb_injective
              simpa [Fintype.card_sigma, Fintype.card_fin] using hcard
            exact_mod_cast hnat
          have hexp_le : ∑ i : Fin c.length, max 0 ((c.partSize i : ℝ) - r) ≤
              max 0 ((k : ℝ) - r) :=
            sum_max_zero_sub_le Finset.univ (fun i _ => Nat.cast_nonneg _) hr hsum_parts
          have hprod_c :
              ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) u x‖ ≤
                (max 1 B) ^ k * Λ ^ (max 0 ((k : ℝ) - r)) := by
            calc
              ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) u x‖
                  ≤ ∏ i : Fin c.length,
                      (max 1 B * Λ ^ (max 0 ((c.partSize i : ℝ) - r))) := by
                    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
                    have hpos : 1 ≤ c.partSize i := Nat.pos_of_ne_zero (c.neZero_partSize i).ne
                    have hle : c.partSize i ≤ k := c.partSize_le i
                    exact (hu_bd (c.partSize i) hpos hle).trans
                      (mul_le_mul_of_nonneg_right hB_le (Real.rpow_pos_of_pos hΛ_pos _).le)
              _ = (max 1 B) ^ c.length *
                    ∏ i : Fin c.length, Λ ^ (max 0 ((c.partSize i : ℝ) - r)) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                      Fintype.card_fin]
              _ = (max 1 B) ^ c.length *
                    Λ ^ (∑ i : Fin c.length, max 0 ((c.partSize i : ℝ) - r)) := by
                    congr 1
                    exact (Real.rpow_sum_of_pos hΛ_pos _ _).symm
              _ ≤ (max 1 B) ^ k * Λ ^ (max 0 ((k : ℝ) - r)) :=
                    mul_le_mul (pow_le_pow_right₀ hB1 hclen)
                      (Real.rpow_le_rpow_of_exponent_le hΛ hexp_le)
                      (Real.rpow_pos_of_pos hΛ_pos _).le (by positivity)
          exact mul_le_mul hF_c hprod_c
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM_F
    _ = ((Fintype.card (OrderedFinpartition k) : ℝ) * M_F * (max 1 B) ^ k) *
          Λ ^ (max 0 ((k : ℝ) - r)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

/-- **Regularity-gain Faà di Bruno chain-rule bound** (used in `Paralinearization.lean`):
for `1 ≤ k`, `0 < r` (or `0 ≤ r`), `0 ≤ R`, `1 ≤ Λ`, `F : (Fin d → ℝ) → ℝ` (`C^k`),
`u : ℝⁿ → (Fin d → ℝ)` (`C^k`) with `‖u x‖ ≤ R` and
`‖D^m u(x)‖ ≤ B * Λ^(max 0 (m - r))` for `1 ≤ m ≤ k`,
`‖D^k (F ∘ u)(x)‖ ≤ (card(OrderedFinpartition k) * closedBallDerivBound F k R * (max 1 B)^k) *
Λ^(max 0 (k - r))`. -/
theorem faaDiBruno_regularity_gain_le {n d k : ℕ}
    {F : (Fin d → ℝ) → ℝ} {u : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ)}
    (hF : ContDiff ℝ k F) (hu : ContDiff ℝ k u)
    {x : EuclideanSpace ℝ (Fin n)} {R B r Λ : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hΛ : 1 ≤ Λ) (hu_R : ‖u x‖ ≤ R)
    (hu_bd : ∀ m, 1 ≤ m → m ≤ k →
      ‖iteratedFDeriv ℝ m u x‖ ≤ B * Λ ^ (max 0 ((m : ℝ) - r))) :
    ‖iteratedFDeriv ℝ k (F ∘ u) x‖ ≤
      ((Fintype.card (OrderedFinpartition k) : ℝ) * closedBallDerivBound F k R * (max 1 B) ^ k) *
        Λ ^ (max 0 ((k : ℝ) - r)) :=
  faaDiBruno_regularity_gain_le_of_bound hF hu (closedBallDerivBound_nonneg hR hF) hr hΛ
    (fun _ hi => norm_iteratedFDeriv_le_closedBallDerivBound hR hF hi hu_R) hu_bd

end FaaDiBruno

end BotgeAnalysis3Lean.Paradifferential
