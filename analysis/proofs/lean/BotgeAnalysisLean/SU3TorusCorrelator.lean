/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3MigdalDerivation
public import BotgeAnalysisLean.SU3MigdalTorus

/-!
# Exact Genus-1 Torus Fundamental Polyakov 2-Point Correlator

Derives the exact genus-1 periodic torus Polyakov 2-point correlator from lattice Haar
integration (`su3HaarTorusFundCorr_eq_su3TorusFundCorr` and
`su3HaarTorusWilsonFundCorr_eq_su3TorusFundCorr`) for all temporal separations `0 ≤ R < T`,
lifting the character Pieri rule `su3Char_pieri_fund` to `SU3`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped BigOperators

private theorem continuous_su3Trace : Continuous (fun U : SU3 => U.mat.trace) := by
  have hfn : (fun U : SU3 => U.mat.trace) = fun U => su3MatChar 1 0 U := by
    funext U; exact (su3MatChar_one_zero U).symm
  rw [hfn]
  exact continuous_su3MatChar 1 0

private theorem continuous_sliceKernel_c {L : ℕ} (β : ℝ) {X : Type} [TopologicalSpace X]
    {f g : X → Fin L → SU3} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (su3SliceTransferKernel β (f x) (g x) : ℂ)) := by
  have hc : Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) =>
      (su3SliceTransferKernel β p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_su3SliceTransferKernel β)
  simpa only [Function.comp_def] using Continuous.comp hc (hf.prodMk hg)

private theorem continuous_iterKernel_c {L n : ℕ} (β : ℝ) {X : Type} [TopologicalSpace X]
    {f g : X → Fin L → SU3} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (su3IterKernel L n β (f x) (g x) : ℂ)) := by
  have hc : Continuous (fun p : (Fin L → SU3) × (Fin L → SU3) =>
      (su3IterKernel L n β p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_su3IterKernel L n β)
  simpa only [Function.comp_def] using Continuous.comp hc (hf.prodMk hg)

/-- Matrix Pieri identity on `SU(3)` for fundamental tensor multiplication:
`Tr(U) · χ_{p,q}(U) = χ_{p+1,q}(U) + [p>0] χ_{p-1,q+1}(U) + [q>0] χ_{p,q-1}(U)`. -/
theorem su3MatChar_pieri_fund (p q : ℕ) (U : SU3) :
    U.mat.trace * su3MatChar p q U =
      su3MatChar (p + 1) q U +
        (if 0 < p then su3MatChar (p - 1) (q + 1) U else 0) +
        (if 0 < q then su3MatChar p (q - 1) U else 0) := by
  rcases SU3.exists_conj_su3Diag U with ⟨Q, θ₁, θ₂, hU⟩
  have htr : U.mat.trace = su3Char 1 0 θ₁ θ₂ := by
    rw [← su3MatChar_one_zero, ← su3MatChar_conj 1 0 Q U, hU, su3MatChar_su3Diag]
  have hconj : ∀ a b : ℕ, su3MatChar a b U = su3Char a b θ₁ θ₂ := fun a b => by
    rw [← su3MatChar_conj a b Q U, hU, su3MatChar_su3Diag]
  rw [htr, hconj p q, hconj (p + 1) q]
  by_cases hp : 0 < p <;> by_cases hq : 0 < q <;> simp [hp, hq, hconj, su3Char_pieri_fund]

private noncomputable def pieriSel (r s : ℕ × ℕ) : ℂ :=
  (if s = (r.1 + 1, r.2) then (1 : ℂ) else 0) +
    (if 0 < r.1 then (if s = (r.1 - 1, r.2 + 1) then (1 : ℂ) else 0) else 0) +
    (if 0 < r.2 then (if s = (r.1, r.2 - 1) then (1 : ℂ) else 0) else 0)

private theorem integral_su3Haar_pieri_pair (r s : ℕ × ℕ) :
    ∫ U : SU3, (U.mat.trace * su3MatChar r.1 r.2 U) * star (su3MatChar s.1 s.2 U) ∂su3Haar =
      pieriSel r s := by
  let t1 : SU3 → ℂ := fun U => su3MatChar (r.1 + 1) r.2 U * star (su3MatChar s.1 s.2 U)
  let t2 : SU3 → ℂ := fun U =>
    if 0 < r.1 then su3MatChar (r.1 - 1) (r.2 + 1) U * star (su3MatChar s.1 s.2 U) else 0
  let t3 : SU3 → ℂ := fun U =>
    if 0 < r.2 then su3MatChar r.1 (r.2 - 1) U * star (su3MatChar s.1 s.2 U) else 0
  have hfn :
      (fun U : SU3 => (U.mat.trace * su3MatChar r.1 r.2 U) * star (su3MatChar s.1 s.2 U)) =
        fun U => t1 U + (t2 U + t3 U) := by
    funext U; dsimp [t1, t2, t3]; rw [su3MatChar_pieri_fund r.1 r.2 U]; split_ifs <;> ring
  have hint : ∀ a b : ℕ, Integrable
      (fun U : SU3 => su3MatChar a b U * star (su3MatChar s.1 s.2 U)) su3Haar := fun a b =>
    ((continuous_su3MatChar a b).mul
      (continuous_star.comp (continuous_su3MatChar s.1 s.2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht1 : Integrable t1 su3Haar := hint (r.1 + 1) r.2
  have ht2 : Integrable t2 su3Haar := by
    dsimp [t2]
    by_cases hp : 0 < r.1
    · simp only [hp, ↓reduceIte]; exact hint (r.1 - 1) (r.2 + 1)
    · simp only [hp, ↓reduceIte]; exact integrable_zero _ _ _
  have ht3 : Integrable t3 su3Haar := by
    dsimp [t3]
    by_cases hq : 0 < r.2
    · simp only [hq, ↓reduceIte]; exact hint r.1 (r.2 - 1)
    · simp only [hq, ↓reduceIte]; exact integrable_zero _ _ _
  rw [hfn, integral_add (f := t1) (g := fun U => t2 U + t3 U) ht1 (ht2.add ht3),
    integral_add (f := t2) (g := t3) ht2 ht3]
  have horth : ∀ a b : ℕ,
      ∫ U : SU3, su3MatChar a b U * star (su3MatChar s.1 s.2 U) ∂su3Haar =
        if s = (a, b) then (1 : ℂ) else 0 := fun a b => by
    have hsw : (fun U : SU3 => su3MatChar a b U * star (su3MatChar s.1 s.2 U)) =
        fun U => star (su3MatChar s.1 s.2 U) * su3MatChar a b U := by
      funext U; ring
    rw [hsw, su3Haar_matChar_orthonormal s.1 s.2 a b]
    cases s; simp
  have h1 : ∫ U : SU3, t1 U ∂su3Haar = if s = (r.1 + 1, r.2) then (1 : ℂ) else 0 :=
    horth (r.1 + 1) r.2
  have h2 : ∫ U : SU3, t2 U ∂su3Haar =
      if 0 < r.1 then (if s = (r.1 - 1, r.2 + 1) then (1 : ℂ) else 0) else 0 := by
    by_cases hp : 0 < r.1
    · have hrew :
          t2 = fun U => su3MatChar (r.1 - 1) (r.2 + 1) U * star (su3MatChar s.1 s.2 U) := by
        funext U; simp [t2, hp]
      rw [hrew, horth (r.1 - 1) (r.2 + 1)]; simp only [hp, ↓reduceIte]
    · have hrew : t2 = fun _ => (0 : ℂ) := by funext U; simp [t2, hp]
      rw [hrew, integral_zero]; simp only [hp, ↓reduceIte]
  have h3 : ∫ U : SU3, t3 U ∂su3Haar =
      if 0 < r.2 then (if s = (r.1, r.2 - 1) then (1 : ℂ) else 0) else 0 := by
    by_cases hq : 0 < r.2
    · have hrew : t3 = fun U => su3MatChar r.1 (r.2 - 1) U * star (su3MatChar s.1 s.2 U) := by
        funext U; simp [t3, hq]
      rw [hrew, horth r.1 (r.2 - 1)]; simp only [hq, ↓reduceIte]
    · have hrew : t3 = fun _ => (0 : ℂ) := by funext U; simp [t3, hq]
      rw [hrew, integral_zero]; simp only [hq, ↓reduceIte]
  rw [h1, h2, h3, pieriSel, add_assoc]

private theorem pieriSel_diag_1 (r : ℕ × ℕ) : pieriSel r (r.1 + 1, r.2) = 1 := by
  have hd1 : ((r.1 + 1, r.2) : ℕ × ℕ) ≠ (r.1 - 1, r.2 + 1) := by
    intro h; have hs := congrArg Prod.snd h; simp at hs
  have hd2 : ((r.1 + 1, r.2) : ℕ × ℕ) ≠ (r.1, r.2 - 1) := by
    intro h; have hf := congrArg Prod.fst h; simp at hf
  simp [pieriSel, hd1, hd2]

private theorem pieriSel_diag_2 {r : ℕ × ℕ} (hp : 0 < r.1) :
    pieriSel r (r.1 - 1, r.2 + 1) = 1 := by
  have ha1 : ((r.1 - 1, r.2 + 1) : ℕ × ℕ) ≠ (r.1 + 1, r.2) := by
    intro h; have hs := congrArg Prod.snd h; simp at hs
  have ha2 : ((r.1 - 1, r.2 + 1) : ℕ × ℕ) ≠ (r.1, r.2 - 1) := by
    intro h; have hf := congrArg Prod.fst h; dsimp at hf; omega
  simp [pieriSel, hp, ha1, ha2]

private theorem pieriSel_diag_3 {r : ℕ × ℕ} (hq : 0 < r.2) :
    pieriSel r (r.1, r.2 - 1) = 1 := by
  have hb1 : ((r.1, r.2 - 1) : ℕ × ℕ) ≠ (r.1 + 1, r.2) := by
    intro h; have hf := congrArg Prod.fst h; simp at hf
  have hb2 : ((r.1, r.2 - 1) : ℕ × ℕ) ≠ (r.1 - 1, r.2 + 1) := by
    intro h; have hs := congrArg Prod.snd h; dsimp at hs; omega
  simp [pieriSel, hq, hb1, hb2]

private theorem integral_su3Haar_pieri_normSq (r : ℕ × ℕ) :
    ∫ U : SU3,
        (U.mat.trace * su3MatChar r.1 r.2 U) * star (U.mat.trace * su3MatChar r.1 r.2 U)
        ∂su3Haar =
      1 + (if 0 < r.1 then (1 : ℂ) else 0) + (if 0 < r.2 then (1 : ℂ) else 0) := by
  let t1 : SU3 → ℂ := fun U =>
    (U.mat.trace * su3MatChar r.1 r.2 U) * star (su3MatChar (r.1 + 1) r.2 U)
  let t2 : SU3 → ℂ := fun U =>
    if 0 < r.1 then
      (U.mat.trace * su3MatChar r.1 r.2 U) * star (su3MatChar (r.1 - 1) (r.2 + 1) U)
    else 0
  let t3 : SU3 → ℂ := fun U =>
    if 0 < r.2 then
      (U.mat.trace * su3MatChar r.1 r.2 U) * star (su3MatChar r.1 (r.2 - 1) U)
    else 0
  have hfn :
      (fun U : SU3 =>
        (U.mat.trace * su3MatChar r.1 r.2 U) * star (U.mat.trace * su3MatChar r.1 r.2 U)) =
        fun U => t1 U + (t2 U + t3 U) := by
    funext U
    dsimp [t1, t2, t3]
    simp only [← Complex.star_def]
    rw [congrArg star (su3MatChar_pieri_fund r.1 r.2 U)]
    simp only [star_add]
    by_cases hp : 0 < r.1 <;> by_cases hq : 0 < r.2 <;> simp [hp, hq] <;> ring
  have hcTr : Continuous (fun U : SU3 => U.mat.trace * su3MatChar r.1 r.2 U) :=
    continuous_su3Trace.mul (continuous_su3MatChar r.1 r.2)
  have hint : ∀ a b : ℕ, Integrable
      (fun U : SU3 => (U.mat.trace * su3MatChar r.1 r.2 U) * star (su3MatChar a b U)) su3Haar :=
    fun a b =>
      (hcTr.mul (continuous_star.comp (continuous_su3MatChar a b))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have ht1 : Integrable t1 su3Haar := hint (r.1 + 1) r.2
  have ht2 : Integrable t2 su3Haar := by
    dsimp [t2]
    by_cases hp : 0 < r.1
    · simp only [hp, ↓reduceIte]; exact hint (r.1 - 1) (r.2 + 1)
    · simp only [hp, ↓reduceIte]; exact integrable_zero _ _ _
  have ht3 : Integrable t3 su3Haar := by
    dsimp [t3]
    by_cases hq : 0 < r.2
    · simp only [hq, ↓reduceIte]; exact hint r.1 (r.2 - 1)
    · simp only [hq, ↓reduceIte]; exact integrable_zero _ _ _
  rw [hfn, integral_add (f := t1) (g := fun U => t2 U + t3 U) ht1 (ht2.add ht3),
    integral_add (f := t2) (g := t3) ht2 ht3]
  have h1 : ∫ U : SU3, t1 U ∂su3Haar = 1 :=
    (integral_su3Haar_pieri_pair r (r.1 + 1, r.2)).trans (pieriSel_diag_1 r)
  have h2 : ∫ U : SU3, t2 U ∂su3Haar = if 0 < r.1 then (1 : ℂ) else 0 := by
    dsimp [t2]
    by_cases hp : 0 < r.1
    · simp only [hp, ↓reduceIte]
      exact (integral_su3Haar_pieri_pair r (r.1 - 1, r.2 + 1)).trans (pieriSel_diag_2 hp)
    · simp [hp]
  have h3 : ∫ U : SU3, t3 U ∂su3Haar = if 0 < r.2 then (1 : ℂ) else 0 := by
    dsimp [t3]
    by_cases hq : 0 < r.2
    · simp only [hq, ↓reduceIte]
      exact (integral_su3Haar_pieri_pair r (r.1, r.2 - 1)).trans (pieriSel_diag_3 hq)
    · simp [hq]
  rw [h1, h2, h3, add_assoc]

private theorem integral_rowHaar_iterKernel_pieri {L M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (r : ℕ × ℕ) (β : ℝ) (u₀ : Fin L → SU3) :
    ∫ uR : Fin L → SU3,
        star ((slicePolyakov uR).mat.trace * su3MatChar r.1 r.2 (slicePolyakov uR)) *
          (su3IterKernel L M β uR u₀ : ℂ) ∂rowHaar L =
      (((su3PlaqZ β * su3CharRatio (r.1 + 1) r.2 β) ^ (L * M) : ℝ) : ℂ) *
          star (su3MatChar (r.1 + 1) r.2 (slicePolyakov u₀)) +
        (if 0 < r.1 then
          (((su3PlaqZ β * su3CharRatio (r.1 - 1) (r.2 + 1) β) ^ (L * M) : ℝ) : ℂ) *
            star (su3MatChar (r.1 - 1) (r.2 + 1) (slicePolyakov u₀))
        else 0) +
        (if 0 < r.2 then
          (((su3PlaqZ β * su3CharRatio r.1 (r.2 - 1) β) ^ (L * M) : ℝ) : ℂ) *
            star (su3MatChar r.1 (r.2 - 1) (slicePolyakov u₀))
        else 0) := by
  let F : ℕ × ℕ → (Fin L → SU3) → ℂ := fun s uR =>
    (((su3PlaqZ β * su3CharRatio s.1 s.2 β) ^ (L * M) : ℝ) : ℂ) *
      star ((slicePolyakov uR).mat.trace * su3MatChar r.1 r.2 (slicePolyakov uR)) *
      su3MatChar s.1 s.2 (slicePolyakov uR) *
      star (su3MatChar s.1 s.2 (slicePolyakov u₀))
  have hexp :
      (fun uR : Fin L → SU3 =>
        star ((slicePolyakov uR).mat.trace * su3MatChar r.1 r.2 (slicePolyakov uR)) *
          (su3IterKernel L M β uR u₀ : ℂ)) =
        fun uR => ∑' s : ℕ × ℕ, F s uR := by
    funext uR
    rw [su3IterKernel_spectral_expansion hL M hM β uR u₀, ← tsum_mul_left]
    refine tsum_congr fun s => ?_
    dsimp [F]
    ring
  let b : ℕ × ℕ → ℝ := fun s =>
    (3 * (irrepDim r.1 r.2 : ℝ)) *
      (|(su3PlaqZ β * su3CharRatio s.1 s.2 β) ^ (L * M)| * (irrepDim s.1 s.2 : ℝ) ^ 2)
  have hb : Summable b :=
    (summable_su3SliceKernel_bound (Nat.mul_pos hL hM) β).mul_left (3 * (irrepDim r.1 r.2 : ℝ))
  have hmeas : ∀ s : ℕ × ℕ, AEStronglyMeasurable (F s) (rowHaar L) := fun s => by
    have hTrP : Continuous (fun uR : Fin L → SU3 => (slicePolyakov uR).mat.trace) :=
      continuous_su3Trace.comp continuous_slicePolyakov
    exact (((continuous_const.mul
      (continuous_star.comp (hTrP.mul ((continuous_su3MatChar r.1 r.2).comp
        continuous_slicePolyakov)))).mul
      ((continuous_su3MatChar s.1 s.2).comp continuous_slicePolyakov)).mul
      continuous_const).aestronglyMeasurable
  have hbd : ∀ s : ℕ × ℕ, ∀ uR : Fin L → SU3, ‖F s uR‖ ≤ b s := fun s uR => by
    dsimp [F, b]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
      RCLike.norm_conj, norm_mul]
    have htr : ‖(slicePolyakov uR).mat.trace‖ ≤ 3 := by
      simpa [su3MatChar_one_zero] using norm_su3MatChar_le 1 0 (slicePolyakov uR)
    have hr1 := norm_su3MatChar_le r.1 r.2 (slicePolyakov uR)
    have hs1 := norm_su3MatChar_le s.1 s.2 (slicePolyakov uR)
    have hs2 := norm_su3MatChar_le s.1 s.2 (slicePolyakov u₀)
    have h12 : ‖(slicePolyakov uR).mat.trace‖ * ‖su3MatChar r.1 r.2 (slicePolyakov uR)‖ ≤
        3 * (irrepDim r.1 r.2 : ℝ) := by gcongr
    have h34 :
        ‖su3MatChar s.1 s.2 (slicePolyakov uR)‖ *
          ‖su3MatChar s.1 s.2 (slicePolyakov u₀)‖ ≤
        (irrepDim s.1 s.2 : ℝ) ^ 2 := by rw [sq]; gcongr
    calc |(su3PlaqZ β * su3CharRatio s.1 s.2 β) ^ (L * M)| *
          (‖(slicePolyakov uR).mat.trace‖ * ‖su3MatChar r.1 r.2 (slicePolyakov uR)‖) *
          ‖su3MatChar s.1 s.2 (slicePolyakov uR)‖ *
          ‖su3MatChar s.1 s.2 (slicePolyakov u₀)‖
        = (‖(slicePolyakov uR).mat.trace‖ * ‖su3MatChar r.1 r.2 (slicePolyakov uR)‖) *
            (|(su3PlaqZ β * su3CharRatio s.1 s.2 β) ^ (L * M)| *
              (‖su3MatChar s.1 s.2 (slicePolyakov uR)‖ *
                ‖su3MatChar s.1 s.2 (slicePolyakov u₀)‖)) := by ring
      _ ≤ (3 * (irrepDim r.1 r.2 : ℝ)) *
            (|(su3PlaqZ β * su3CharRatio s.1 s.2 β) ^ (L * M)| *
              (irrepDim s.1 s.2 : ℝ) ^ 2) := by
          gcongr
  rw [hexp, integral_tsum_of_bound (rowHaar L) F b hb hmeas hbd]
  have hterm : ∀ s : ℕ × ℕ,
      ∫ uR : Fin L → SU3, F s uR ∂rowHaar L =
        (((su3PlaqZ β * su3CharRatio s.1 s.2 β) ^ (L * M) : ℝ) : ℂ) *
          star (su3MatChar s.1 s.2 (slicePolyakov u₀)) * pieriSel r s := by
    intro s
    have hFrew : (fun uR : Fin L → SU3 => F s uR) = fun uR =>
        ((((su3PlaqZ β * su3CharRatio s.1 s.2 β) ^ (L * M) : ℝ) : ℂ) *
          star (su3MatChar s.1 s.2 (slicePolyakov u₀))) *
          star ((slicePolyakov uR).mat.trace * su3MatChar r.1 r.2 (slicePolyakov uR) *
            star (su3MatChar s.1 s.2 (slicePolyakov uR))) := by
      funext uR; dsimp [F]; simp only [map_mul, Complex.conj_conj]; ring
    rw [hFrew, integral_const_mul]; congr 1
    have hmap := (measurePreserving_slicePolyakov hL).map_eq
    have hmg : AEStronglyMeasurable (fun P : SU3 =>
        star (P.mat.trace * su3MatChar r.1 r.2 P * star (su3MatChar s.1 s.2 P)))
        ((rowHaar L).map slicePolyakov) := by
      rw [hmap]
      exact (continuous_star.comp (((continuous_su3Trace.mul (continuous_su3MatChar r.1 r.2)).mul
        (continuous_star.comp (continuous_su3MatChar s.1 s.2))))).aestronglyMeasurable
    have him := integral_map continuous_slicePolyakov.aemeasurable hmg
    rw [hmap] at him
    have hconj : ∫ P : SU3,
        star (P.mat.trace * su3MatChar r.1 r.2 P * star (su3MatChar s.1 s.2 P)) ∂su3Haar =
        star (∫ P : SU3,
          P.mat.trace * su3MatChar r.1 r.2 P * star (su3MatChar s.1 s.2 P) ∂su3Haar) :=
      integral_conj
    rw [← him, hconj, integral_su3Haar_pieri_pair r s]
    simp only [pieriSel]; split_ifs <;> simp
  simp_rw [hterm]
  have hcollapse : ∀ (g : ℕ × ℕ → ℂ),
      (∑' s : ℕ × ℕ, g s * pieriSel r s) =
        g (r.1 + 1, r.2) +
          (if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0) +
          (if 0 < r.2 then g (r.1, r.2 - 1) else 0) := by
    intro g
    have h1 : Summable (fun s : ℕ × ℕ =>
        g s * (if s = (r.1 + 1, r.2) then (1 : ℂ) else 0)) := by
      refine summable_of_ne_finset_zero (s := {(r.1 + 1, r.2)}) fun s hs => ?_
      simp only [Finset.mem_singleton] at hs
      simp [hs]
    have h2 : Summable (fun s : ℕ × ℕ =>
        g s * (if 0 < r.1 then (if s = (r.1 - 1, r.2 + 1) then (1 : ℂ) else 0) else 0)) := by
      refine summable_of_ne_finset_zero (s := {(r.1 - 1, r.2 + 1)}) fun s hs => ?_
      simp only [Finset.mem_singleton] at hs
      by_cases hp : 0 < r.1 <;> simp [hp, hs]
    have h3 : Summable (fun s : ℕ × ℕ =>
        g s * (if 0 < r.2 then (if s = (r.1, r.2 - 1) then (1 : ℂ) else 0) else 0)) := by
      refine summable_of_ne_finset_zero (s := {(r.1, r.2 - 1)}) fun s hs => ?_
      simp only [Finset.mem_singleton] at hs
      by_cases hq : 0 < r.2 <;> simp [hq, hs]
    have hadd : (fun s : ℕ × ℕ => g s * pieriSel r s) =
        fun s : ℕ × ℕ =>
          g s * (if s = (r.1 + 1, r.2) then (1 : ℂ) else 0) +
          (g s * (if 0 < r.1 then (if s = (r.1 - 1, r.2 + 1) then (1 : ℂ) else 0) else 0) +
           g s * (if 0 < r.2 then (if s = (r.1, r.2 - 1) then (1 : ℂ) else 0) else 0)) := by
      funext s; simp only [pieriSel]; ring
    rw [hadd, Summable.tsum_add h1 (h2.add h3), Summable.tsum_add h2 h3]
    have hs1 : (∑' s : ℕ × ℕ, g s * (if s = (r.1 + 1, r.2) then (1 : ℂ) else 0)) =
        g (r.1 + 1, r.2) := by
      have : (fun s : ℕ × ℕ => g s * (if s = (r.1 + 1, r.2) then (1 : ℂ) else 0)) =
          fun s => if s = (r.1 + 1, r.2) then g s else 0 := funext fun s => by split_ifs <;> simp
      rw [this, tsum_ite_eq]
    have hs2 : (∑' s : ℕ × ℕ,
        g s * (if 0 < r.1 then (if s = (r.1 - 1, r.2 + 1) then (1 : ℂ) else 0) else 0)) =
        if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0 := by
      by_cases hp : 0 < r.1
      · simp only [hp, ↓reduceIte]
        have : (fun s : ℕ × ℕ => g s * (if s = (r.1 - 1, r.2 + 1) then (1 : ℂ) else 0)) =
            fun s => if s = (r.1 - 1, r.2 + 1) then g s else 0 :=
          funext fun s => by split_ifs <;> simp
        rw [this, tsum_ite_eq]
      · simp [hp]
    have hs3 : (∑' s : ℕ × ℕ,
        g s * (if 0 < r.2 then (if s = (r.1, r.2 - 1) then (1 : ℂ) else 0) else 0)) =
        if 0 < r.2 then g (r.1, r.2 - 1) else 0 := by
      by_cases hq : 0 < r.2
      · simp only [hq, ↓reduceIte]
        have : (fun s : ℕ × ℕ => g s * (if s = (r.1, r.2 - 1) then (1 : ℂ) else 0)) =
            fun s => if s = (r.1, r.2 - 1) then g s else 0 :=
          funext fun s => by split_ifs <;> simp
        rw [this, tsum_ite_eq]
      · simp [hq]
    rw [hs1, hs2, hs3, add_assoc]
  exact hcollapse (fun s =>
    (((su3PlaqZ β * su3CharRatio s.1 s.2 β) ^ (L * M) : ℝ) : ℂ) *
      star (su3MatChar s.1 s.2 (slicePolyakov u₀)))

private def torusTwoPtIdx (R T : ℕ) (hR : 0 < R) (hRT : R < T) :
    ((Unit ⊕ Fin (R - 1)) ⊕ (Unit ⊕ Fin (T - R - 1))) ≃ Fin T where
  toFun
    | .inl (.inl ()) => ⟨0, Nat.lt_trans hR hRT⟩
    | .inl (.inr i) => ⟨i.1 + 1, by omega⟩
    | .inr (.inl ()) => ⟨R, hRT⟩
    | .inr (.inr j) => ⟨R + 1 + j.1, by omega⟩
  invFun t :=
    if ht0 : t.1 = 0 then .inl (.inl ())
    else if htR : t.1 < R then .inl (.inr ⟨t.1 - 1, by omega⟩)
    else if htReq : t.1 = R then .inr (.inl ())
    else .inr (.inr ⟨t.1 - (R + 1), by omega⟩)
  left_inv x := by
    rcases x with (⟨⟨⟩ | i⟩ | ⟨⟨⟩ | j⟩)
    · simp
    · have h2 : i.1 + 1 < R := by omega
      simp [h2]
    · simp [hR.ne']
    · have h2 : ¬ (R + 1 + j.1 < R) := by omega
      have h3 : R + 1 + j.1 ≠ R := by omega
      simp [h2, h3]
  right_inv t := by
    by_cases ht0 : t.1 = 0
    · ext; simp [ht0]
    · by_cases htR : t.1 < R
      · ext; simp [ht0, htR]; omega
      · by_cases htReq : t.1 = R
        · ext; simp [hR.ne', htReq]
        · ext; simp [ht0, htR, htReq]; omega

private noncomputable def torusTwoPtMeasEquiv (L R T : ℕ) (hR : 0 < R) (hRT : R < T) :
    (Fin T → Fin L → SU3) ≃ᵐ
      ((Fin L → SU3) × (Fin (R - 1) → Fin L → SU3)) ×
        ((Fin L → SU3) × (Fin (T - R - 1) → Fin L → SU3)) :=
  let e0 := MeasurableEquiv.piCongrLeft (fun _ : Fin T => Fin L → SU3)
    (torusTwoPtIdx R T hR hRT)
  let e1 := MeasurableEquiv.sumPiEquivProdPi
    (fun _ : (Unit ⊕ Fin (R - 1)) ⊕ (Unit ⊕ Fin (T - R - 1)) => Fin L → SU3)
  let eL := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Unit ⊕ Fin (R - 1) => Fin L → SU3)).trans
    ((MeasurableEquiv.piUnique (fun _ : Unit => Fin L → SU3)).prodCongr
      (MeasurableEquiv.refl (Fin (R - 1) → Fin L → SU3)))
  let eR := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Unit ⊕ Fin (T - R - 1) => Fin L → SU3)).trans
    ((MeasurableEquiv.piUnique (fun _ : Unit => Fin L → SU3)).prodCongr
      (MeasurableEquiv.refl (Fin (T - R - 1) → Fin L → SU3)))
  (e0.symm.trans e1).trans (eL.prodCongr eR)

private theorem measurePreserving_torusTwoPtMeasEquiv (L R T : ℕ) (hR : 0 < R) (hRT : R < T) :
    MeasurePreserving (torusTwoPtMeasEquiv L R T hR hRT) (gridHaar T L)
      (((rowHaar L).prod (gridHaar (R - 1) L)).prod
        ((rowHaar L).prod (gridHaar (T - R - 1) L))) := by
  have hmp0 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin T => Fin L → SU3)
        (torusTwoPtIdx R T hR hRT)).symm
      (gridHaar T L)
      (Measure.pi fun _ : (Unit ⊕ Fin (R - 1)) ⊕ (Unit ⊕ Fin (T - R - 1)) => rowHaar L) :=
    (measurePreserving_piCongrLeft (fun _ : Fin T => rowHaar L)
      (torusTwoPtIdx R T hR hRT)).symm
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (Unit ⊕ Fin (R - 1)) ⊕ (Unit ⊕ Fin (T - R - 1)) => Fin L → SU3))
      (Measure.pi fun _ : (Unit ⊕ Fin (R - 1)) ⊕ (Unit ⊕ Fin (T - R - 1)) => rowHaar L)
      ((Measure.pi fun _ : Unit ⊕ Fin (R - 1) => rowHaar L).prod
        (Measure.pi fun _ : Unit ⊕ Fin (T - R - 1) => rowHaar L)) :=
    measurePreserving_sumPiEquivProdPi _
  have hmpL : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin (R - 1) => Fin L → SU3)).trans
        ((MeasurableEquiv.piUnique (fun _ : Unit => Fin L → SU3)).prodCongr
          (MeasurableEquiv.refl (Fin (R - 1) → Fin L → SU3))))
      (Measure.pi fun _ : Unit ⊕ Fin (R - 1) => rowHaar L)
      ((rowHaar L).prod (gridHaar (R - 1) L)) :=
    ((measurePreserving_piUnique (fun _ : Unit => rowHaar L)).prod
      (MeasurePreserving.id _)).comp (measurePreserving_sumPiEquivProdPi _)
  have hmpR : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin (T - R - 1) => Fin L → SU3)).trans
        ((MeasurableEquiv.piUnique (fun _ : Unit => Fin L → SU3)).prodCongr
          (MeasurableEquiv.refl (Fin (T - R - 1) → Fin L → SU3))))
      (Measure.pi fun _ : Unit ⊕ Fin (T - R - 1) => rowHaar L)
      ((rowHaar L).prod (gridHaar (T - R - 1) L)) :=
    ((measurePreserving_piUnique (fun _ : Unit => rowHaar L)).prod
      (MeasurePreserving.id _)).comp (measurePreserving_sumPiEquivProdPi _)
  exact (hmpL.prod hmpR).comp (hmp1.comp hmp0)

private theorem summable_charRatio_pow {L T : ℕ} (hL : 0 < L) (hT : 0 < T) (β : ℝ) :
    Summable (fun r : ℕ × ℕ => su3CharRatio r.1 r.2 β ^ (L * T)) := by
  have hb0 := summable_su3SliceKernel_bound (Nat.mul_pos hL hT) β
  have hz : 0 < su3PlaqZ β := by rw [← su3HaarPlaqZ_eq_su3PlaqZ]; exact su3HaarPlaqZ_pos β
  have hpz : 0 < su3PlaqZ β ^ (L * T) := pow_pos hz _
  have hs1 :
      Summable fun r : ℕ × ℕ => |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * T)| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_) hb0
    have hd : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
      nlinarith
    exact le_mul_of_one_le_right (abs_nonneg _) hd
  refine ((hs1.div_const (su3PlaqZ β ^ (L * T))).of_norm_bounded fun r => ?_).of_abs
  rw [Real.norm_eq_abs, abs_abs, abs_pow, mul_pow, abs_mul, abs_pow, abs_of_pos hz,
    mul_div_cancel_left₀ _ hpz.ne', ← abs_pow]

private theorem summable_and_tsum_shift_A (g : ℕ × ℕ → ℝ) (hg : Summable g) :
    Summable (fun r : ℕ × ℕ => g (r.1 + 1, r.2)) ∧
      (∑' r : ℕ × ℕ, g (r.1 + 1, r.2)) =
        ∑' r : ℕ × ℕ, if 0 < r.1 then g r else 0 := by
  have hinj : Function.Injective (fun r : ℕ × ℕ => (r.1 + 1, r.2)) :=
    fun _ _ h => by injection h with h1 h2; exact Prod.ext (Nat.succ.inj h1) h2
  refine ⟨hg.comp_injective hinj, ?_⟩
  let sA : Set (ℕ × ℕ) := { r : ℕ × ℕ | 0 < r.1 }
  let eA : ℕ × ℕ ≃ sA :=
    { toFun := fun r => ⟨(r.1 + 1, r.2), Nat.succ_pos _⟩
      invFun := fun ⟨r', _⟩ => (r'.1 - 1, r'.2)
      left_inv := fun _ => by ext <;> simp
      right_inv := fun ⟨r', hr'⟩ => by
        change 0 < r'.1 at hr'
        exact Subtype.ext (Prod.ext (by dsimp; omega) rfl) }
  have hind : (∑' r' : sA, g r'.1) = ∑' r' : ℕ × ℕ, if 0 < r'.1 then g r' else 0 := by
    rw [tsum_subtype sA g]
    refine tsum_congr fun r' => ?_
    by_cases hp : 0 < r'.1 <;> simp [sA, Set.indicator, hp]
  exact (eA.tsum_eq (fun r' : sA => g r'.1)).trans hind

private theorem summable_and_tsum_shift_B (g : ℕ × ℕ → ℝ) (hg : Summable g) :
    Summable (fun r : ℕ × ℕ => if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0) ∧
      (∑' r : ℕ × ℕ, if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0) =
        ∑' r : ℕ × ℕ, if 0 < r.2 then g r else 0 := by
  let sA : Set (ℕ × ℕ) := { r : ℕ × ℕ | 0 < r.1 }
  let sB : Set (ℕ × ℕ) := { r : ℕ × ℕ | 0 < r.2 }
  let eB : sA ≃ sB :=
    { toFun := fun ⟨r, _⟩ => ⟨(r.1 - 1, r.2 + 1), Nat.succ_pos _⟩
      invFun := fun ⟨r', _⟩ => ⟨(r'.1 + 1, r'.2 - 1), Nat.succ_pos _⟩
      left_inv := fun ⟨r, hr⟩ => by
        change 0 < r.1 at hr
        exact Subtype.ext (Prod.ext (by dsimp; omega) rfl)
      right_inv := fun ⟨r', hr'⟩ => by
        change 0 < r'.2 at hr'
        exact Subtype.ext (Prod.ext rfl (by dsimp; omega)) }
  have hs_r2 : Summable (fun r' : sB => g r'.1) := hg.subtype (fun r' => 0 < r'.2)
  have hs_sub : Summable (fun r : sA => g (r.1.1 - 1, r.1.2 + 1)) :=
    (Equiv.summable_iff eB).mpr hs_r2
  have hs_ind : Summable (Set.indicator sA (fun r => g (r.1 - 1, r.2 + 1))) :=
    (@summable_subtype_iff_indicator ℝ (ℕ × ℕ) _ _
      (fun r => g (r.1 - 1, r.2 + 1)) sA).mp hs_sub
  have hsum : Summable (fun r : ℕ × ℕ => if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0) :=
    hs_ind.congr fun r => by by_cases hp : 0 < r.1 <;> simp [sA, Set.indicator, hp]
  refine ⟨hsum, ?_⟩
  have hL : (∑' r : ℕ × ℕ, if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0) =
      ∑' r : sA, g (r.1.1 - 1, r.1.2 + 1) := by
    refine (tsum_congr fun r => ?_).trans (tsum_subtype sA (fun r => g (r.1 - 1, r.2 + 1))).symm
    by_cases hp : 0 < r.1 <;> simp [sA, Set.indicator, hp]
  have hR : (∑' r : ℕ × ℕ, if 0 < r.2 then g r else 0) = ∑' r' : sB, g r'.1 := by
    refine (tsum_congr fun r' => ?_).trans (tsum_subtype sB g).symm
    by_cases hq : 0 < r'.2 <;> simp [sB, Set.indicator, hq]
  rw [hL, hR]
  exact eB.tsum_eq (fun r' : sB => g r'.1)

private theorem summable_and_tsum_shift_C (g : ℕ × ℕ → ℝ) (hg : Summable g) :
    Summable (fun r : ℕ × ℕ => if 0 < r.2 then g (r.1, r.2 - 1) else 0) ∧
      (∑' r : ℕ × ℕ, if 0 < r.2 then g (r.1, r.2 - 1) else 0) =
        ∑' r : ℕ × ℕ, g r := by
  let sB : Set (ℕ × ℕ) := { r : ℕ × ℕ | 0 < r.2 }
  let eC : sB ≃ ℕ × ℕ :=
    { toFun := fun ⟨r, _⟩ => (r.1, r.2 - 1)
      invFun := fun r' => ⟨(r'.1, r'.2 + 1), Nat.succ_pos _⟩
      left_inv := fun ⟨r, hr⟩ => by
        change 0 < r.2 at hr
        exact Subtype.ext (Prod.ext rfl (by dsimp; omega))
      right_inv := fun _ => by ext <;> simp }
  have hs_sub : Summable (fun r : sB => g (r.1.1, r.1.2 - 1)) :=
    (Equiv.summable_iff eC).mpr hg
  have hs_ind : Summable (Set.indicator sB (fun r => g (r.1, r.2 - 1))) :=
    (@summable_subtype_iff_indicator ℝ (ℕ × ℕ) _ _ (fun r => g (r.1, r.2 - 1)) sB).mp hs_sub
  have hsum : Summable (fun r : ℕ × ℕ => if 0 < r.2 then g (r.1, r.2 - 1) else 0) :=
    hs_ind.congr fun r => by by_cases hq : 0 < r.2 <;> simp [sB, Set.indicator, hq]
  refine ⟨hsum, ?_⟩
  have hL : (∑' r : ℕ × ℕ, if 0 < r.2 then g (r.1, r.2 - 1) else 0) =
      ∑' r : sB, g (r.1.1, r.1.2 - 1) := by
    refine (tsum_congr fun r => ?_).trans (tsum_subtype sB (fun r => g (r.1, r.2 - 1))).symm
    by_cases hq : 0 < r.2 <;> simp [sB, Set.indicator, hq]
  rw [hL]
  exact eC.tsum_eq g

private theorem su3HaarTorusFundCorr_sum_R_zero {L T : ℕ} (hL : 0 < L) (hT : 0 < T) (β : ℝ) :
    (∑' r : ℕ × ℕ,
        (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * T) : ℝ) : ℂ) *
          (1 + (if 0 < r.1 then (1 : ℂ) else 0) + (if 0 < r.2 then (1 : ℂ) else 0))) =
      (((su3PlaqZ β ^ (L * T) : ℝ) : ℂ)) *
        ∑' r : ℕ × ℕ, (((su3CharRatio (r.1 + 1) r.2 β ^ (L * T) +
          (if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * T) else 0) +
          (if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ (L * T) else 0) : ℝ) : ℂ)) := by
  let g : ℕ × ℕ → ℝ := fun r => su3CharRatio r.1 r.2 β ^ (L * T)
  have hs0 : Summable g := summable_charRatio_pow hL hT β
  obtain ⟨hsA, heqA⟩ := summable_and_tsum_shift_A g hs0
  obtain ⟨hsB, heqB⟩ := summable_and_tsum_shift_B g hs0
  obtain ⟨hsC, heqC⟩ := summable_and_tsum_shift_C g hs0
  have hsA' : Summable (fun r : ℕ × ℕ => if 0 < r.1 then g r else 0) :=
    (hs0.indicator { r | 0 < r.1 }).congr fun r => by
      by_cases hp : 0 < r.1 <;> simp [Set.indicator, hp]
  have hsB' : Summable (fun r : ℕ × ℕ => if 0 < r.2 then g r else 0) :=
    (hs0.indicator { r | 0 < r.2 }).congr fun r => by
      by_cases hq : 0 < r.2 <;> simp [Set.indicator, hq]
  have hre_lhs :
      (∑' r : ℕ × ℕ,
          g r * (1 + (if 0 < r.1 then (1 : ℝ) else 0) + (if 0 < r.2 then (1 : ℝ) else 0))) =
        (∑' r : ℕ × ℕ, g r) + (∑' r : ℕ × ℕ, if 0 < r.1 then g r else 0) +
          (∑' r : ℕ × ℕ, if 0 < r.2 then g r else 0) := by
    have hrew : (fun r : ℕ × ℕ => g r *
        (1 + (if 0 < r.1 then (1 : ℝ) else 0) + (if 0 < r.2 then (1 : ℝ) else 0))) =
        fun r => g r + ((if 0 < r.1 then g r else 0) + (if 0 < r.2 then g r else 0)) := by
      funext r; split_ifs <;> ring
    rw [hrew, hs0.tsum_add (hsA'.add hsB'), hsA'.tsum_add hsB', add_assoc]
  have hre_rhs :
      (∑' r : ℕ × ℕ, (g (r.1 + 1, r.2) +
          (if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0) +
          (if 0 < r.2 then g (r.1, r.2 - 1) else 0))) =
        (∑' r : ℕ × ℕ, g (r.1 + 1, r.2)) +
          (∑' r : ℕ × ℕ, if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0) +
          (∑' r : ℕ × ℕ, if 0 < r.2 then g (r.1, r.2 - 1) else 0) := by
    have hrew : (fun r : ℕ × ℕ => g (r.1 + 1, r.2) +
          (if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0) +
          (if 0 < r.2 then g (r.1, r.2 - 1) else 0)) =
        fun r => g (r.1 + 1, r.2) +
          ((if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0) +
           (if 0 < r.2 then g (r.1, r.2 - 1) else 0)) := by
      funext r; ring
    rw [hrew, hsA.tsum_add (hsB.add hsC), hsB.tsum_add hsC, add_assoc]
  have hreal :
      (∑' r : ℕ × ℕ,
          g r * (1 + (if 0 < r.1 then (1 : ℝ) else 0) + (if 0 < r.2 then (1 : ℝ) else 0))) =
        ∑' r : ℕ × ℕ, (g (r.1 + 1, r.2) +
          (if 0 < r.1 then g (r.1 - 1, r.2 + 1) else 0) +
          (if 0 < r.2 then g (r.1, r.2 - 1) else 0)) := by
    rw [hre_lhs, hre_rhs, heqA, heqB, heqC]; ring
  have hL_cast :
      (∑' r : ℕ × ℕ,
        (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * T) : ℝ) : ℂ) *
          (1 + (if 0 < r.1 then (1 : ℂ) else 0) + (if 0 < r.2 then (1 : ℂ) else 0))) =
        (((su3PlaqZ β ^ (L * T) : ℝ) : ℂ)) *
          ((∑' r : ℕ × ℕ, g r *
            (1 + (if 0 < r.1 then (1 : ℝ) else 0) +
              (if 0 < r.2 then (1 : ℝ) else 0)) : ℝ) : ℂ) := by
    have hmul : ∀ r : ℕ × ℕ,
        (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * T) : ℝ) : ℂ) *
          (1 + (if 0 < r.1 then (1 : ℂ) else 0) + (if 0 < r.2 then (1 : ℂ) else 0)) =
          (((su3PlaqZ β ^ (L * T) : ℝ) : ℂ)) *
            (((g r * (1 + (if 0 < r.1 then (1 : ℝ) else 0) +
              (if 0 < r.2 then (1 : ℝ) else 0)) : ℝ) : ℂ)) := by
      intro r; dsimp [g]; rw [mul_pow]; push_cast; split_ifs <;> norm_num <;> ring
    simp_rw [hmul, tsum_mul_left, ← Complex.ofReal_tsum]
  rw [hL_cast, hreal, Complex.ofReal_tsum]

/-- Exact genus-1 torus fundamental Polyakov 2-point correlator (unshifted Boltzmann weight):
`⟨Tr P₀ Tr P_R^*⟩_T / Z_T = su3TorusFundCorr L R T β` for all `0 ≤ R < T`. -/
theorem su3HaarTorusFundCorr_eq_su3TorusFundCorr {L R T : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hRT : R < T) (β : ℝ) :
    (∫ U : TorusLinkConfig L T, (torusPolyakov U ⟨0, hT⟩).mat.trace *
        star ((torusPolyakov U ⟨R, hRT⟩).mat.trace) * (Real.exp ((β / 3) *
          ∑ r : Fin L, ∑ t : Fin T, (torusPlaquette U r t).mat.trace.re) : ℂ)
        ∂torusHaar L T) / (su3HaarTorusZ L T β : ℂ) =
      (su3TorusFundCorr L R T β : ℂ) := by
  let f : (Fin T → Fin L → SU3) → ℂ := fun u =>
    (slicePolyakov (u ⟨0, hT⟩)).mat.trace * star ((slicePolyakov (u ⟨R, hRT⟩)).mat.trace)
  have hf : Continuous f :=
    (continuous_su3Trace.comp (continuous_slicePolyakov.comp
      (continuous_apply (⟨0, hT⟩ : Fin T)))).mul (continuous_star.comp (continuous_su3Trace.comp
        (continuous_slicePolyakov.comp (continuous_apply (⟨R, hRT⟩ : Fin T)))))
  have hnum_rew :
      (∫ U : TorusLinkConfig L T, (torusPolyakov U ⟨0, hT⟩).mat.trace *
          star ((torusPolyakov U ⟨R, hRT⟩).mat.trace) * (Real.exp ((β / 3) *
            ∑ r : Fin L, ∑ t : Fin T, (torusPlaquette U r t).mat.trace.re) : ℂ)
          ∂torusHaar L T) =
        ∫ u : Fin T → Fin L → SU3,
          f u * (∏ t : Fin T, (su3SliceTransferKernel β (u t) (u (finWrapSucc t)) : ℂ))
          ∂gridHaar T L :=
    integral_torusHaar_horiz_obs β f hf
  have hnum_eq :
      (∫ u : Fin T → Fin L → SU3, f u *
          (∏ t : Fin T, (su3SliceTransferKernel β (u t) (u (finWrapSucc t)) : ℂ))
          ∂gridHaar T L) =
        (((su3PlaqZ β ^ (L * T) : ℝ) : ℂ)) *
          ∑' r : ℕ × ℕ, (((su3CharRatio r.1 r.2 β ^ (L * R) *
            (su3CharRatio (r.1 + 1) r.2 β ^ (L * (T - R)) +
              (if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (T - R)) else 0) +
              (if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ (L * (T - R)) else 0)) : ℝ) :
              ℂ)) := by
    by_cases hR0 : R = 0
    · subst hR0
      obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T' + 1) => Fin L → SU3) 0
      have hmp : MeasurePreserving e (gridHaar (T' + 1) L)
          ((rowHaar L).prod (gridHaar T' L)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (T' + 1) => rowHaar L) 0
      let g : (Fin L → SU3) × (Fin T' → Fin L → SU3) → ℂ := fun p' =>
        ((slicePolyakov p'.1).mat.trace * star ((slicePolyakov p'.1).mat.trace)) *
          ((su3SliceTransferKernel β p'.1 (if h0 : 0 < T' then p'.2 ⟨0, h0⟩ else p'.1) : ℂ) *
            ∏ j : Fin T', (su3SliceTransferKernel β (p'.2 j)
              (if hj : j.1 + 1 < T' then p'.2 ⟨j.1 + 1, hj⟩ else p'.1) : ℂ))
      have hcomp :
          (fun u : Fin (T' + 1) → Fin L → SU3 =>
            f u * (∏ t : Fin (T' + 1),
              (su3SliceTransferKernel β (u t) (u (finWrapSucc t)) : ℂ))) =
            fun u => g (e u) := by
        funext u
        dsimp [f, g, e]
        rw [Fin.prod_univ_succ]
        have hhead :
            u (finWrapSucc (0 : Fin (T' + 1))) =
              if h0 : 0 < T' then (fun j : Fin T' => u j.succ) ⟨0, h0⟩ else u 0 := by
          by_cases h0 : 0 < T'
          · simp [h0, finWrapSucc, Nat.mod_eq_of_lt (Nat.succ_lt_succ h0)]
          · have hm0 : T' = 0 := by omega
            subst hm0; simp [finWrapSucc]
        have htail : ∀ j : Fin T',
            u (finWrapSucc j.succ) =
              if hj : j.1 + 1 < T' then (fun k : Fin T' => u k.succ) ⟨j.1 + 1, hj⟩
              else u 0 := by
          intro j
          by_cases hj : j.1 + 1 < T'
          · simp [hj, finWrapSucc, Nat.mod_eq_of_lt (Nat.succ_lt_succ hj)]
          · have hjeq : j.1 + 1 = T' := by omega
            simp [finWrapSucc, hjeq]
        simp_rw [hhead, htail]
        rfl
      have hg_int : Integrable g ((rowHaar L).prod (gridHaar T' L)) := by
        have hwrap0 : Continuous (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
            if h0 : 0 < T' then p'.2 ⟨0, h0⟩ else p'.1) := by
          by_cases h0 : 0 < T'
          · have hfn : (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
                if h0 : 0 < T' then p'.2 ⟨0, h0⟩ else p'.1) = fun p' => p'.2 ⟨0, h0⟩ := by
              funext p'; simp [h0]
            rw [hfn]; exact (continuous_apply (⟨0, h0⟩ : Fin T')).comp continuous_snd
          · have hfn : (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
                if h0 : 0 < T' then p'.2 ⟨0, h0⟩ else p'.1) = fun p' => p'.1 := by
              funext p'; simp [h0]
            rw [hfn]; exact continuous_fst
        have hwrapj : ∀ j : Fin T', Continuous
            (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
              if hj : j.1 + 1 < T' then p'.2 ⟨j.1 + 1, hj⟩ else p'.1) := fun j => by
          by_cases hj : j.1 + 1 < T'
          · have hfn : (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
                if hj : j.1 + 1 < T' then p'.2 ⟨j.1 + 1, hj⟩ else p'.1) =
                fun p' => p'.2 ⟨j.1 + 1, hj⟩ := by
              funext p'; simp [hj]
            rw [hfn]; exact (continuous_apply (⟨j.1 + 1, hj⟩ : Fin T')).comp continuous_snd
          · have hfn : (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
                if hj : j.1 + 1 < T' then p'.2 ⟨j.1 + 1, hj⟩ else p'.1) = fun p' => p'.1 := by
              funext p'; simp [hj]
            rw [hfn]; exact continuous_fst
        have hc_obs : Continuous (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
            (slicePolyakov p'.1).mat.trace * star ((slicePolyakov p'.1).mat.trace)) :=
          (continuous_su3Trace.comp (continuous_slicePolyakov.comp continuous_fst)).mul
            (continuous_star.comp
              (continuous_su3Trace.comp (continuous_slicePolyakov.comp continuous_fst)))
        have hc0 := continuous_sliceKernel_c β continuous_fst hwrap0
        have hc_prod : Continuous (fun p' : (Fin L → SU3) × (Fin T' → Fin L → SU3) =>
            ∏ j : Fin T', (su3SliceTransferKernel β (p'.2 j)
              (if hj : j.1 + 1 < T' then p'.2 ⟨j.1 + 1, hj⟩ else p'.1) : ℂ)) :=
          continuous_finsetProd _ fun j _ =>
            continuous_sliceKernel_c β ((continuous_apply j).comp continuous_snd) (hwrapj j)
        exact (hc_obs.mul (hc0.mul hc_prod)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hcomp, hmp.integral_comp e.measurableEmbedding g, integral_prod _ hg_int]
      have hinner : ∀ u₀ : Fin L → SU3,
          (∫ u' : Fin T' → Fin L → SU3, g (u₀, u') ∂gridHaar T' L) =
            ((slicePolyakov u₀).mat.trace * star ((slicePolyakov u₀).mat.trace)) *
              (su3IterKernel L (T' + 1) β u₀ u₀ : ℂ) := by
        intro u₀
        dsimp [g]
        rw [integral_const_mul, integral_gridHaar_chain_kernel β T' u₀ u₀]
      simp_rw [hinner]
      let F0 : ℕ × ℕ → (Fin L → SU3) → ℂ := fun r u₀ =>
        (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1)) : ℝ) : ℂ) *
          ((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
          star ((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀))
      have hexp0 :
          (fun u₀ : Fin L → SU3 =>
            ((slicePolyakov u₀).mat.trace * star ((slicePolyakov u₀).mat.trace)) *
              (su3IterKernel L (T' + 1) β u₀ u₀ : ℂ)) =
            fun u₀ => ∑' r : ℕ × ℕ, F0 r u₀ := by
        funext u₀
        rw [su3IterKernel_spectral_expansion hL (T' + 1) (Nat.succ_pos T') β u₀ u₀,
          ← tsum_mul_left]
        refine tsum_congr fun r => ?_
        dsimp [F0]
        simp only [map_mul]
        ring
      let b0 : ℕ × ℕ → ℝ := fun r =>
        9 * (|(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1))| *
          (irrepDim r.1 r.2 : ℝ) ^ 2)
      have hb0 : Summable b0 :=
        (summable_su3SliceKernel_bound (Nat.mul_pos hL (Nat.succ_pos T')) β).mul_left 9
      have hmeas0 : ∀ r : ℕ × ℕ, AEStronglyMeasurable (F0 r) (rowHaar L) := fun r =>
        ((continuous_const.mul ((continuous_su3Trace.comp continuous_slicePolyakov).mul
          ((continuous_su3MatChar r.1 r.2).comp continuous_slicePolyakov))).mul
          (continuous_star.comp ((continuous_su3Trace.comp continuous_slicePolyakov).mul
            ((continuous_su3MatChar r.1 r.2).comp continuous_slicePolyakov))))
          |>.aestronglyMeasurable
      have hbd0 : ∀ r : ℕ × ℕ, ∀ u₀ : Fin L → SU3, ‖F0 r u₀‖ ≤ b0 r :=
        fun r u₀ => by
          dsimp [F0, b0]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
            norm_mul, mul_assoc, ← sq]
          have htr : ‖(slicePolyakov u₀).mat.trace‖ ≤ 3 := by
            simpa [su3MatChar_one_zero] using norm_su3MatChar_le 1 0 (slicePolyakov u₀)
          have hd := norm_su3MatChar_le r.1 r.2 (slicePolyakov u₀)
          have hsq :
              (‖(slicePolyakov u₀).mat.trace‖ *
                ‖su3MatChar r.1 r.2 (slicePolyakov u₀)‖) ^ 2 ≤
                9 * (irrepDim r.1 r.2 : ℝ) ^ 2 := by
            have h1 :
                ‖(slicePolyakov u₀).mat.trace‖ *
                  ‖su3MatChar r.1 r.2 (slicePolyakov u₀)‖ ≤
                  3 * (irrepDim r.1 r.2 : ℝ) := by gcongr
            nlinarith [mul_nonneg (norm_nonneg (slicePolyakov u₀).mat.trace)
              (norm_nonneg (su3MatChar r.1 r.2 (slicePolyakov u₀)))]
          calc |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1))| *
                (‖(slicePolyakov u₀).mat.trace‖ *
                  ‖su3MatChar r.1 r.2 (slicePolyakov u₀)‖) ^ 2
              ≤ |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1))| *
                  (9 * (irrepDim r.1 r.2 : ℝ) ^ 2) := by gcongr
            _ = _ := by ring
      rw [hexp0, integral_tsum_of_bound (rowHaar L) F0 b0 hb0 hmeas0 hbd0]
      have hterm0 : ∀ r : ℕ × ℕ,
          ∫ u₀ : Fin L → SU3, F0 r u₀ ∂rowHaar L =
            (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1)) : ℝ) : ℂ) *
              (1 + (if 0 < r.1 then (1 : ℂ) else 0) + (if 0 < r.2 then (1 : ℂ) else 0)) := by
        intro r
        have hrew : (fun u₀ : Fin L → SU3 => F0 r u₀) = fun u₀ =>
            (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * (T' + 1)) : ℝ) : ℂ) *
              ((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀) *
                star ((slicePolyakov u₀).mat.trace *
                  su3MatChar r.1 r.2 (slicePolyakov u₀))) := by
          funext u₀; dsimp [F0]; ring
        rw [hrew, integral_const_mul]
        congr 1
        have hmap := (measurePreserving_slicePolyakov hL).map_eq
        have hmg : AEStronglyMeasurable (fun P : SU3 =>
            (P.mat.trace * su3MatChar r.1 r.2 P) * star (P.mat.trace * su3MatChar r.1 r.2 P))
            ((rowHaar L).map slicePolyakov) := by
          rw [hmap]
          exact ((continuous_su3Trace.mul (continuous_su3MatChar r.1 r.2)).mul
            (continuous_star.comp
              (continuous_su3Trace.mul (continuous_su3MatChar r.1 r.2)))).aestronglyMeasurable
        have him := integral_map continuous_slicePolyakov.aemeasurable hmg
        rw [hmap] at him
        exact him.symm.trans (integral_su3Haar_pieri_normSq r)
      simp_rw [hterm0, Nat.mul_zero, pow_zero, one_mul, Nat.sub_zero]
      exact su3HaarTorusFundCorr_sum_R_zero hL (Nat.succ_pos T') β
    · have hR : 0 < R := Nat.pos_of_ne_zero hR0
      let a := R - 1
      let b := T - R - 1
      let e := torusTwoPtMeasEquiv L R T hR hRT
      have hmp := measurePreserving_torusTwoPtMeasEquiv L R T hR hRT
      let G : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
          ((Fin L → SU3) × (Fin b → Fin L → SU3)) → ℂ := fun p' =>
        ((slicePolyakov p'.1.1).mat.trace * star ((slicePolyakov p'.2.1).mat.trace)) *
          (((su3SliceTransferKernel β p'.1.1
              (if h0 : 0 < a then p'.1.2 ⟨0, h0⟩ else p'.2.1) : ℂ) *
              ∏ j : Fin a, (su3SliceTransferKernel β (p'.1.2 j)
                (if hj : j.1 + 1 < a then p'.1.2 ⟨j.1 + 1, hj⟩ else p'.2.1) : ℂ)) *
            ((su3SliceTransferKernel β p'.2.1
              (if h0 : 0 < b then p'.2.2 ⟨0, h0⟩ else p'.1.1) : ℂ) *
              ∏ j : Fin b, (su3SliceTransferKernel β (p'.2.2 j)
                (if hj : j.1 + 1 < b then p'.2.2 ⟨j.1 + 1, hj⟩ else p'.1.1) : ℂ)))
      have he_left : ∀ (u : Fin T → Fin L → SU3) (i : Fin a),
          (e u).1.2 i = u ⟨i.1 + 1, by omega⟩ := fun _ _ => rfl
      have he_right : ∀ (u : Fin T → Fin L → SU3) (j : Fin b),
          (e u).2.2 j = u ⟨R + 1 + j.1, by omega⟩ := fun _ _ => rfl
      have he_u0 : ∀ u : Fin T → Fin L → SU3, (e u).1.1 = u ⟨0, hT⟩ := fun _ => rfl
      have he_uR : ∀ u : Fin T → Fin L → SU3, (e u).2.1 = u ⟨R, hRT⟩ := fun _ => rfl
      have hcomp :
          (fun u : Fin T → Fin L → SU3 =>
            f u * (∏ t : Fin T, (su3SliceTransferKernel β (u t) (u (finWrapSucc t)) : ℂ))) =
            fun u => G (e u) := by
        funext u
        dsimp [f, G]
        rw [he_u0, he_uR]
        congr 1
        have hT_eq : T = (a + 1) + (b + 1) := by omega
        let idxSum : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin T :=
          finSumFinEquiv.trans (finCongr hT_eq.symm)
        have hsplit :
            (∏ t : Fin T, (su3SliceTransferKernel β (u t) (u (finWrapSucc t)) : ℂ)) =
              (∏ s : Fin (a + 1),
                (su3SliceTransferKernel β (u (idxSum (.inl s)))
                  (u (finWrapSucc (idxSum (.inl s)))) : ℂ)) *
              (∏ s : Fin (b + 1),
                (su3SliceTransferKernel β (u (idxSum (.inr s)))
                  (u (finWrapSucc (idxSum (.inr s)))) : ℂ)) := by
          rw [(Fintype.prod_equiv idxSum
            (fun s => (su3SliceTransferKernel β (u (idxSum s))
              (u (finWrapSucc (idxSum s))) : ℂ))
            (fun t => (su3SliceTransferKernel β (u t) (u (finWrapSucc t)) : ℂ))
            fun _ => rfl).symm]
          exact Fintype.prod_sum_type _
        rw [hsplit]
        have hLprod :
            (∏ s : Fin (a + 1),
              (su3SliceTransferKernel β (u (idxSum (.inl s)))
                (u (finWrapSucc (idxSum (.inl s)))) : ℂ)) =
              (su3SliceTransferKernel β (u ⟨0, hT⟩)
                (if h0 : 0 < a then (e u).1.2 ⟨0, h0⟩ else u ⟨R, hRT⟩) : ℂ) *
                ∏ j : Fin a, (su3SliceTransferKernel β ((e u).1.2 j)
                  (if hj : j.1 + 1 < a then (e u).1.2 ⟨j.1 + 1, hj⟩
                   else u ⟨R, hRT⟩) : ℂ) := by
          rw [Fin.prod_univ_succ]
          have hs0 : idxSum (.inl 0) = ⟨0, hT⟩ := by ext; simp [idxSum]
          have hs0_next : u (finWrapSucc ⟨0, hT⟩) =
              if h0 : 0 < a then (e u).1.2 ⟨0, h0⟩ else u ⟨R, hRT⟩ := by
            by_cases h0 : 0 < a
            · simp only [h0, ↓reduceDIte, he_left]
              congr 1; ext; simp [finWrapSucc, Nat.mod_eq_of_lt (by omega : 1 < T)]
            · have hR1 : R = 1 := by omega
              simp only [h0, ↓reduceDIte]
              congr 1; ext; simp [finWrapSucc, hR1, Nat.mod_eq_of_lt (by omega : 1 < T)]
          rw [hs0, hs0_next]
          refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => ?_)
          have hsj : idxSum (.inl j.succ) = ⟨j.1 + 1, by omega⟩ := by ext; simp [idxSum]
          have hsj_next : u (finWrapSucc ⟨j.1 + 1, by omega⟩) =
              if hj : j.1 + 1 < a then (e u).1.2 ⟨j.1 + 1, hj⟩ else u ⟨R, hRT⟩ := by
            by_cases hj : j.1 + 1 < a
            · simp only [hj, ↓reduceDIte, he_left]
              congr 1; ext
              simp [finWrapSucc, Nat.mod_eq_of_lt (by omega : j.1 + 1 + 1 < T)]
            · have hj_eq : j.1 + 1 + 1 = R := by omega
              simp only [hj, ↓reduceDIte]
              congr 1; ext; simp [finWrapSucc, hj_eq, Nat.mod_eq_of_lt hRT]
          rw [hsj, he_left, hsj_next]
        have hRprod :
            (∏ s : Fin (b + 1),
              (su3SliceTransferKernel β (u (idxSum (.inr s)))
                (u (finWrapSucc (idxSum (.inr s)))) : ℂ)) =
              (su3SliceTransferKernel β (u ⟨R, hRT⟩)
                (if h0 : 0 < b then (e u).2.2 ⟨0, h0⟩ else u ⟨0, hT⟩) : ℂ) *
                ∏ j : Fin b, (su3SliceTransferKernel β ((e u).2.2 j)
                  (if hj : j.1 + 1 < b then (e u).2.2 ⟨j.1 + 1, hj⟩
                   else u ⟨0, hT⟩) : ℂ) := by
          rw [Fin.prod_univ_succ]
          have ha1 : a + 1 = R := by omega
          have hs0 : idxSum (.inr 0) = ⟨R, hRT⟩ := by ext; simp [idxSum, ha1]
          have hs0_next : u (finWrapSucc ⟨R, hRT⟩) =
              if h0 : 0 < b then (e u).2.2 ⟨0, h0⟩ else u ⟨0, hT⟩ := by
            by_cases h0 : 0 < b
            · simp only [h0, ↓reduceDIte, he_right]
              congr 1; ext; simp [finWrapSucc, Nat.mod_eq_of_lt (by omega : R + 1 < T)]
            · have hT_eq' : R + 1 = T := by omega
              simp only [h0, ↓reduceDIte]
              congr 1; ext; simp [finWrapSucc, hT_eq']
          rw [hs0, hs0_next]
          refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => ?_)
          have hsj : idxSum (.inr j.succ) = ⟨R + 1 + j.1, by omega⟩ := by
            ext; simp [idxSum, ha1]; omega
          have hsj_next : u (finWrapSucc ⟨R + 1 + j.1, by omega⟩) =
              if hj : j.1 + 1 < b then (e u).2.2 ⟨j.1 + 1, hj⟩ else u ⟨0, hT⟩ := by
            by_cases hj : j.1 + 1 < b
            · simp only [hj, ↓reduceDIte, he_right]
              congr 1; ext
              simp [finWrapSucc, Nat.mod_eq_of_lt (by omega : R + 1 + j.1 + 1 < T)]
              omega
            · have hj_eq : R + 1 + j.1 + 1 = T := by omega
              simp only [hj, ↓reduceDIte]
              congr 1; ext; simp [finWrapSucc, hj_eq]
          rw [hsj, he_right, hsj_next]
        rw [hLprod, hRprod]
      have hcG : Continuous G := by
        have ha0 : Continuous (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
            ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
            if h0 : 0 < a then p'.1.2 ⟨0, h0⟩ else p'.2.1) := by
          by_cases h0 : 0 < a
          · have hfn : (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
                ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
                if h0 : 0 < a then p'.1.2 ⟨0, h0⟩ else p'.2.1) =
                fun p' => p'.1.2 ⟨0, h0⟩ := by funext p'; simp [h0]
            rw [hfn]; exact (continuous_apply (⟨0, h0⟩ : Fin a)).comp
              (continuous_snd.comp continuous_fst)
          · have hfn : (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
                ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
                if h0 : 0 < a then p'.1.2 ⟨0, h0⟩ else p'.2.1) =
                fun p' => p'.2.1 := by funext p'; simp [h0]
            rw [hfn]; exact continuous_fst.comp continuous_snd
        have haj : ∀ j : Fin a, Continuous
            (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
              ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
              if hj : j.1 + 1 < a then p'.1.2 ⟨j.1 + 1, hj⟩ else p'.2.1) := fun j => by
          by_cases hj : j.1 + 1 < a
          · have hfn : (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
                ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
                if hj : j.1 + 1 < a then p'.1.2 ⟨j.1 + 1, hj⟩ else p'.2.1) =
                fun p' => p'.1.2 ⟨j.1 + 1, hj⟩ := by funext p'; simp [hj]
            rw [hfn]; exact (continuous_apply (⟨j.1 + 1, hj⟩ : Fin a)).comp
              (continuous_snd.comp continuous_fst)
          · have hfn : (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
                ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
                if hj : j.1 + 1 < a then p'.1.2 ⟨j.1 + 1, hj⟩ else p'.2.1) =
                fun p' => p'.2.1 := by funext p'; simp [hj]
            rw [hfn]; exact continuous_fst.comp continuous_snd
        have hb0 : Continuous (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
            ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
            if h0 : 0 < b then p'.2.2 ⟨0, h0⟩ else p'.1.1) := by
          by_cases h0 : 0 < b
          · have hfn : (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
                ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
                if h0 : 0 < b then p'.2.2 ⟨0, h0⟩ else p'.1.1) =
                fun p' => p'.2.2 ⟨0, h0⟩ := by funext p'; simp [h0]
            rw [hfn]; exact (continuous_apply (⟨0, h0⟩ : Fin b)).comp
              (continuous_snd.comp continuous_snd)
          · have hfn : (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
                ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
                if h0 : 0 < b then p'.2.2 ⟨0, h0⟩ else p'.1.1) =
                fun p' => p'.1.1 := by funext p'; simp [h0]
            rw [hfn]; exact continuous_fst.comp continuous_fst
        have hbj : ∀ j : Fin b, Continuous
            (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
              ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
              if hj : j.1 + 1 < b then p'.2.2 ⟨j.1 + 1, hj⟩ else p'.1.1) := fun j => by
          by_cases hj : j.1 + 1 < b
          · have hfn : (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
                ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
                if hj : j.1 + 1 < b then p'.2.2 ⟨j.1 + 1, hj⟩ else p'.1.1) =
                fun p' => p'.2.2 ⟨j.1 + 1, hj⟩ := by funext p'; simp [hj]
            rw [hfn]; exact (continuous_apply (⟨j.1 + 1, hj⟩ : Fin b)).comp
              (continuous_snd.comp continuous_snd)
          · have hfn : (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
                ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
                if hj : j.1 + 1 < b then p'.2.2 ⟨j.1 + 1, hj⟩ else p'.1.1) =
                fun p' => p'.1.1 := by funext p'; simp [hj]
            rw [hfn]; exact continuous_fst.comp continuous_fst
        have hcL : Continuous (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
            ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
            (su3SliceTransferKernel β p'.1.1
              (if h0 : 0 < a then p'.1.2 ⟨0, h0⟩ else p'.2.1) : ℂ) *
              ∏ j : Fin a, (su3SliceTransferKernel β (p'.1.2 j)
                (if hj : j.1 + 1 < a then p'.1.2 ⟨j.1 + 1, hj⟩ else p'.2.1) : ℂ)) :=
          (continuous_sliceKernel_c β (continuous_fst.comp continuous_fst) ha0).mul
            (continuous_finsetProd _ fun j _ => continuous_sliceKernel_c β
              ((continuous_apply j).comp (continuous_snd.comp continuous_fst)) (haj j))
        have hcR : Continuous (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
            ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
            (su3SliceTransferKernel β p'.2.1
              (if h0 : 0 < b then p'.2.2 ⟨0, h0⟩ else p'.1.1) : ℂ) *
              ∏ j : Fin b, (su3SliceTransferKernel β (p'.2.2 j)
                (if hj : j.1 + 1 < b then p'.2.2 ⟨j.1 + 1, hj⟩ else p'.1.1) : ℂ)) :=
          (continuous_sliceKernel_c β (continuous_fst.comp continuous_snd) hb0).mul
            (continuous_finsetProd _ fun j _ => continuous_sliceKernel_c β
              ((continuous_apply j).comp (continuous_snd.comp continuous_snd)) (hbj j))
        have hcObs : Continuous (fun p' : ((Fin L → SU3) × (Fin a → Fin L → SU3)) ×
            ((Fin L → SU3) × (Fin b → Fin L → SU3)) =>
            (slicePolyakov p'.1.1).mat.trace * star ((slicePolyakov p'.2.1).mat.trace)) :=
          (continuous_su3Trace.comp (continuous_slicePolyakov.comp
            (continuous_fst.comp continuous_fst))).mul
            (continuous_star.comp (continuous_su3Trace.comp
              (continuous_slicePolyakov.comp (continuous_fst.comp continuous_snd))))
        exact hcObs.mul (hcL.mul hcR)
      have hG_int : Integrable G
          (((rowHaar L).prod (gridHaar a L)).prod ((rowHaar L).prod (gridHaar b L))) :=
        hcG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hcomp, hmp.integral_comp e.measurableEmbedding G, integral_prod _ hG_int]
      have hL_step : ∀ pL : (Fin L → SU3) × (Fin a → Fin L → SU3),
          (∫ pR : (Fin L → SU3) × (Fin b → Fin L → SU3), G (pL, pR)
            ∂((rowHaar L).prod (gridHaar b L))) =
            ∫ uR : Fin L → SU3,
              ((slicePolyakov pL.1).mat.trace * star ((slicePolyakov uR).mat.trace)) *
                ((su3SliceTransferKernel β pL.1
                    (if h0 : 0 < a then pL.2 ⟨0, h0⟩ else uR) : ℂ) *
                  ∏ j : Fin a, (su3SliceTransferKernel β (pL.2 j)
                    (if hj : j.1 + 1 < a then pL.2 ⟨j.1 + 1, hj⟩ else uR) : ℂ)) *
                (su3IterKernel L (T - R) β uR pL.1 : ℂ) ∂rowHaar L := by
        intro pL
        have hpL_int :
            Integrable (fun pR : (Fin L → SU3) × (Fin b → Fin L → SU3) => G (pL, pR))
              ((rowHaar L).prod (gridHaar b L)) :=
          (hcG.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_prod _ hpL_int]
        refine integral_congr_ae (ae_of_all _ fun uR => ?_)
        have hrew_w : (fun w : Fin b → Fin L → SU3 => G (pL, (uR, w))) = fun w =>
            (((slicePolyakov pL.1).mat.trace * star ((slicePolyakov uR).mat.trace)) *
              ((su3SliceTransferKernel β pL.1
                  (if h0 : 0 < a then pL.2 ⟨0, h0⟩ else uR) : ℂ) *
                ∏ j : Fin a, (su3SliceTransferKernel β (pL.2 j)
                  (if hj : j.1 + 1 < a then pL.2 ⟨j.1 + 1, hj⟩ else uR) : ℂ))) *
              ((su3SliceTransferKernel β uR
                  (if h0 : 0 < b then w ⟨0, h0⟩ else pL.1) : ℂ) *
                ∏ j : Fin b, (su3SliceTransferKernel β (w j)
                  (if hj : j.1 + 1 < b then w ⟨j.1 + 1, hj⟩ else pL.1) : ℂ)) := by
          funext w; dsimp [G]; ring
        dsimp only
        rw [hrew_w, integral_const_mul, integral_gridHaar_chain_kernel β b uR pL.1]
        have hb1 : b + 1 = T - R := Nat.sub_add_cancel (Nat.sub_pos_of_lt hRT)
        rw [hb1]
      simp_rw [hL_step]
      let F_mid :
          ((Fin L → SU3) × (Fin a → Fin L → SU3)) × (Fin L → SU3) → ℂ := fun q =>
        ((slicePolyakov q.1.1).mat.trace * star ((slicePolyakov q.2).mat.trace)) *
          ((su3SliceTransferKernel β q.1.1
              (if h0 : 0 < a then q.1.2 ⟨0, h0⟩ else q.2) : ℂ) *
            ∏ j : Fin a, (su3SliceTransferKernel β (q.1.2 j)
              (if hj : j.1 + 1 < a then q.1.2 ⟨j.1 + 1, hj⟩ else q.2) : ℂ)) *
          (su3IterKernel L (T - R) β q.2 q.1.1 : ℂ)
      have hF_mid_cont : Continuous F_mid := by
        have hwa0 : Continuous
            (fun q : ((Fin L → SU3) × (Fin a → Fin L → SU3)) × (Fin L → SU3) =>
              if h0 : 0 < a then q.1.2 ⟨0, h0⟩ else q.2) := by
          by_cases h0 : 0 < a
          · have hfn :
                (fun q : ((Fin L → SU3) × (Fin a → Fin L → SU3)) × (Fin L → SU3) =>
                  if h0 : 0 < a then q.1.2 ⟨0, h0⟩ else q.2) = fun q => q.1.2 ⟨0, h0⟩ := by
              funext q; simp [h0]
            rw [hfn]; exact (continuous_apply (⟨0, h0⟩ : Fin a)).comp
              (continuous_snd.comp continuous_fst)
          · have hfn :
                (fun q : ((Fin L → SU3) × (Fin a → Fin L → SU3)) × (Fin L → SU3) =>
                  if h0 : 0 < a then q.1.2 ⟨0, h0⟩ else q.2) = fun q => q.2 := by
              funext q; simp [h0]
            rw [hfn]; exact continuous_snd
        have hwaj : ∀ j : Fin a, Continuous
            (fun q : ((Fin L → SU3) × (Fin a → Fin L → SU3)) × (Fin L → SU3) =>
              if hj : j.1 + 1 < a then q.1.2 ⟨j.1 + 1, hj⟩ else q.2) := fun j => by
          by_cases hj : j.1 + 1 < a
          · have hfn :
                (fun q : ((Fin L → SU3) × (Fin a → Fin L → SU3)) × (Fin L → SU3) =>
                  if hj : j.1 + 1 < a then q.1.2 ⟨j.1 + 1, hj⟩ else q.2) =
                fun q => q.1.2 ⟨j.1 + 1, hj⟩ := by funext q; simp [hj]
            rw [hfn]; exact (continuous_apply (⟨j.1 + 1, hj⟩ : Fin a)).comp
              (continuous_snd.comp continuous_fst)
          · have hfn :
                (fun q : ((Fin L → SU3) × (Fin a → Fin L → SU3)) × (Fin L → SU3) =>
                  if hj : j.1 + 1 < a then q.1.2 ⟨j.1 + 1, hj⟩ else q.2) = fun q => q.2 := by
              funext q; simp [hj]
            rw [hfn]; exact continuous_snd
        exact (((continuous_su3Trace.comp (continuous_slicePolyakov.comp
            (continuous_fst.comp continuous_fst))).mul
            (continuous_star.comp (continuous_su3Trace.comp
              (continuous_slicePolyakov.comp continuous_snd)))).mul
            ((continuous_sliceKernel_c β (continuous_fst.comp continuous_fst) hwa0).mul
              (continuous_finsetProd _ fun j _ => continuous_sliceKernel_c β
                ((continuous_apply j).comp (continuous_snd.comp continuous_fst)) (hwaj j)))).mul
          (continuous_iterKernel_c β continuous_snd (continuous_fst.comp continuous_fst))
      have hF_mid_int : Integrable F_mid
          (((rowHaar L).prod (gridHaar a L)).prod (rowHaar L)) :=
        hF_mid_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hF_swap :
          (∫ pL : (Fin L → SU3) × (Fin a → Fin L → SU3), ∫ uR : Fin L → SU3,
            F_mid (pL, uR) ∂rowHaar L ∂((rowHaar L).prod (gridHaar a L))) =
            ∫ uPair : (Fin L → SU3) × (Fin L → SU3),
              ((slicePolyakov uPair.1).mat.trace * star ((slicePolyakov uPair.2).mat.trace)) *
                (su3IterKernel L R β uPair.1 uPair.2 : ℂ) *
                (su3IterKernel L (T - R) β uPair.2 uPair.1 : ℂ)
              ∂((rowHaar L).prod (rowHaar L)) := by
        have houter_all : Integrable (fun pL : (Fin L → SU3) × (Fin a → Fin L → SU3) =>
            ∫ uR : Fin L → SU3, F_mid (pL, uR) ∂rowHaar L)
            ((rowHaar L).prod (gridHaar a L)) :=
          hF_mid_int.integral_prod_left
        rw [integral_prod _ houter_all]
        have hstep_u0 : ∀ u₀ : Fin L → SU3,
            (∫ v : Fin a → Fin L → SU3,
              ∫ uR : Fin L → SU3, F_mid ((u₀, v), uR) ∂rowHaar L ∂gridHaar a L) =
              ∫ uR : Fin L → SU3,
                ((slicePolyakov u₀).mat.trace * star ((slicePolyakov uR).mat.trace)) *
                  (su3IterKernel L R β u₀ uR : ℂ) *
                  (su3IterKernel L (T - R) β uR u₀ : ℂ) ∂rowHaar L := by
          intro u₀
          have hint_swap : Integrable
              (fun p : (Fin a → Fin L → SU3) × (Fin L → SU3) => F_mid ((u₀, p.1), p.2))
              ((gridHaar a L).prod (rowHaar L)) :=
            (hF_mid_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
              |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [MeasureTheory.integral_integral_swap hint_swap]
          refine integral_congr_ae (ae_of_all _ fun uR => ?_)
          have hrew_v : (fun v : Fin a → Fin L → SU3 => F_mid ((u₀, v), uR)) = fun v =>
              (((slicePolyakov u₀).mat.trace * star ((slicePolyakov uR).mat.trace)) *
                (su3IterKernel L (T - R) β uR u₀ : ℂ)) *
                ((su3SliceTransferKernel β u₀
                    (if h0 : 0 < a then v ⟨0, h0⟩ else uR) : ℂ) *
                  ∏ j : Fin a, (su3SliceTransferKernel β (v j)
                    (if hj : j.1 + 1 < a then v ⟨j.1 + 1, hj⟩ else uR) : ℂ)) := by
            funext v; dsimp [F_mid]; ring
          dsimp only; rw [hrew_v, integral_const_mul, integral_gridHaar_chain_kernel β a u₀ uR]
          have ha1 : a + 1 = R := Nat.sub_add_cancel hR
          rw [ha1]; ring
        simp_rw [hstep_u0]
        have hPair_int : Integrable (fun uPair : (Fin L → SU3) × (Fin L → SU3) =>
            ((slicePolyakov uPair.1).mat.trace * star ((slicePolyakov uPair.2).mat.trace)) *
              (su3IterKernel L R β uPair.1 uPair.2 : ℂ) *
              (su3IterKernel L (T - R) β uPair.2 uPair.1 : ℂ)) ((rowHaar L).prod (rowHaar L)) :=
          (((continuous_su3Trace.comp (continuous_slicePolyakov.comp continuous_fst)).mul
            (continuous_star.comp (continuous_su3Trace.comp
              (continuous_slicePolyakov.comp continuous_snd)))).mul
            (continuous_iterKernel_c β continuous_fst continuous_snd) |>.mul
            (continuous_iterKernel_c β continuous_snd continuous_fst))
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        exact (integral_prod _ hPair_int).symm
      have hF_swap_eq :
          (∫ pL : (Fin L → SU3) × (Fin a → Fin L → SU3),
            ∫ uR : Fin L → SU3, F_mid (pL, uR) ∂rowHaar L
              ∂((rowHaar L).prod (gridHaar a L))) = _ := hF_swap
      change _ = _ at hF_swap_eq
      rw [hF_swap_eq]
      let H : ℕ × ℕ → (Fin L → SU3) × (Fin L → SU3) → ℂ := fun r uPair =>
        (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * R) : ℝ) : ℂ) *
          ((slicePolyakov uPair.1).mat.trace * su3MatChar r.1 r.2 (slicePolyakov uPair.1)) *
          star ((slicePolyakov uPair.2).mat.trace * su3MatChar r.1 r.2 (slicePolyakov uPair.2)) *
          (su3IterKernel L (T - R) β uPair.2 uPair.1 : ℂ)
      have hexpH :
          (fun uPair : (Fin L → SU3) × (Fin L → SU3) =>
            ((slicePolyakov uPair.1).mat.trace * star ((slicePolyakov uPair.2).mat.trace)) *
              (su3IterKernel L R β uPair.1 uPair.2 : ℂ) *
              (su3IterKernel L (T - R) β uPair.2 uPair.1 : ℂ)) =
            fun uPair => ∑' r : ℕ × ℕ, H r uPair := by
        funext uPair
        rw [su3IterKernel_spectral_expansion hL R hR β uPair.1 uPair.2, ← tsum_mul_left,
          ← tsum_mul_right]
        refine tsum_congr fun r => ?_
        dsimp [H]; simp only [map_mul]; ring
      let C := Real.exp (|β| * (L : ℝ)) ^ (T - R)
      let bH : ℕ × ℕ → ℝ := fun r =>
        (9 * C) *
          (|(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * R)| * (irrepDim r.1 r.2 : ℝ) ^ 2)
      have hbH : Summable bH :=
        (summable_su3SliceKernel_bound (Nat.mul_pos hL hR) β).mul_left (9 * C)
      have hcontH : ∀ r : ℕ × ℕ, Continuous (H r) := fun r =>
        (((continuous_const.mul ((continuous_su3Trace.comp
          (continuous_slicePolyakov.comp continuous_fst)).mul
          ((continuous_su3MatChar r.1 r.2).comp
            (continuous_slicePolyakov.comp continuous_fst)))).mul
          (continuous_star.comp ((continuous_su3Trace.comp
            (continuous_slicePolyakov.comp continuous_snd)).mul
            ((continuous_su3MatChar r.1 r.2).comp
              (continuous_slicePolyakov.comp continuous_snd))))).mul
          (continuous_iterKernel_c β continuous_snd continuous_fst))
      have hmeasH :
          ∀ r : ℕ × ℕ, AEStronglyMeasurable (H r) ((rowHaar L).prod (rowHaar L)) := fun r =>
        (hcontH r).aestronglyMeasurable
      have hbdH : ∀ r : ℕ × ℕ,
          ∀ uPair : (Fin L → SU3) × (Fin L → SU3),
            ‖H r uPair‖ ≤ bH r := fun r uPair => by
        dsimp [H, bH, C]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have htr1 : ‖(slicePolyakov uPair.1).mat.trace‖ ≤ 3 := by
          simpa [su3MatChar_one_zero] using norm_su3MatChar_le 1 0 (slicePolyakov uPair.1)
        have htr2 : ‖(slicePolyakov uPair.2).mat.trace‖ ≤ 3 := by
          simpa [su3MatChar_one_zero] using norm_su3MatChar_le 1 0 (slicePolyakov uPair.2)
        have hr1 := norm_su3MatChar_le r.1 r.2 (slicePolyakov uPair.1)
        have hr2 := norm_su3MatChar_le r.1 r.2 (slicePolyakov uPair.2)
        have hKer : |su3IterKernel L (T - R) β uPair.2 uPair.1| ≤ C := by
          rw [abs_of_nonneg (su3IterKernel_nonneg L (T - R) β uPair.2 uPair.1)]
          exact su3IterKernel_le L (T - R) β uPair.2 uPair.1
        have hpair :
            (‖(slicePolyakov uPair.1).mat.trace‖ *
              ‖su3MatChar r.1 r.2 (slicePolyakov uPair.1)‖) *
              (‖(slicePolyakov uPair.2).mat.trace‖ *
                ‖su3MatChar r.1 r.2 (slicePolyakov uPair.2)‖) ≤
              9 * (irrepDim r.1 r.2 : ℝ) ^ 2 := by
          have h1 : ‖(slicePolyakov uPair.1).mat.trace‖ *
              ‖su3MatChar r.1 r.2 (slicePolyakov uPair.1)‖ ≤
              3 * (irrepDim r.1 r.2 : ℝ) := by gcongr
          have h2 : ‖(slicePolyakov uPair.2).mat.trace‖ *
              ‖su3MatChar r.1 r.2 (slicePolyakov uPair.2)‖ ≤
              3 * (irrepDim r.1 r.2 : ℝ) := by gcongr
          nlinarith [mul_nonneg (norm_nonneg (slicePolyakov uPair.1).mat.trace)
              (norm_nonneg (su3MatChar r.1 r.2 (slicePolyakov uPair.1))),
            mul_nonneg (norm_nonneg (slicePolyakov uPair.2).mat.trace)
              (norm_nonneg (su3MatChar r.1 r.2 (slicePolyakov uPair.2)))]
        calc |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * R)| *
              (‖(slicePolyakov uPair.1).mat.trace‖ *
                ‖su3MatChar r.1 r.2 (slicePolyakov uPair.1)‖) *
              (‖(slicePolyakov uPair.2).mat.trace‖ *
                ‖su3MatChar r.1 r.2 (slicePolyakov uPair.2)‖) *
              |su3IterKernel L (T - R) β uPair.2 uPair.1|
            = ((‖(slicePolyakov uPair.1).mat.trace‖ *
                  ‖su3MatChar r.1 r.2 (slicePolyakov uPair.1)‖) *
                (‖(slicePolyakov uPair.2).mat.trace‖ *
                  ‖su3MatChar r.1 r.2 (slicePolyakov uPair.2)‖)) *
                |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * R)| *
                |su3IterKernel L (T - R) β uPair.2 uPair.1| := by ring
          _ ≤ (9 * (irrepDim r.1 r.2 : ℝ) ^ 2) *
                |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * R)| * C := by gcongr
          _ = _ := by ring
      rw [hexpH, integral_tsum_of_bound ((rowHaar L).prod (rowHaar L)) H bH hbH hmeasH hbdH]
      have htermH : ∀ r : ℕ × ℕ,
          ∫ uPair : (Fin L → SU3) × (Fin L → SU3), H r uPair
            ∂((rowHaar L).prod (rowHaar L)) =
            (((su3PlaqZ β ^ (L * T) : ℝ) : ℂ)) *
              (((su3CharRatio r.1 r.2 β ^ (L * R) *
                (su3CharRatio (r.1 + 1) r.2 β ^ (L * (T - R)) +
                  (if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (T - R)) else 0) +
                  (if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ (L * (T - R)) else 0)) : ℝ) :
                ℂ)) := by
        intro r
        have hHint : Integrable (H r) ((rowHaar L).prod (rowHaar L)) :=
          (hcontH r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_prod _ hHint]
        have hinner_uR : ∀ u₀ : Fin L → SU3,
            (∫ uR : Fin L → SU3, H r (u₀, uR) ∂rowHaar L) =
              (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * R) : ℝ) : ℂ) *
                (((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                  ((((su3PlaqZ β * su3CharRatio (r.1 + 1) r.2 β) ^ (L * (T - R)) : ℝ) : ℂ) *
                      star (su3MatChar (r.1 + 1) r.2 (slicePolyakov u₀)) +
                    (if 0 < r.1 then
                      (((su3PlaqZ β *
                        su3CharRatio (r.1 - 1) (r.2 + 1) β) ^ (L * (T - R)) : ℝ) : ℂ) *
                        star (su3MatChar (r.1 - 1) (r.2 + 1) (slicePolyakov u₀))
                    else 0) +
                    (if 0 < r.2 then
                      (((su3PlaqZ β *
                        su3CharRatio r.1 (r.2 - 1) β) ^ (L * (T - R)) : ℝ) : ℂ) *
                        star (su3MatChar r.1 (r.2 - 1) (slicePolyakov u₀))
                    else 0))) := by
          intro u₀
          have hrew : (fun uR : Fin L → SU3 => H r (u₀, uR)) = fun uR =>
              ((((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * R) : ℝ) : ℂ) *
                ((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀))) *
                (star ((slicePolyakov uR).mat.trace * su3MatChar r.1 r.2 (slicePolyakov uR)) *
                  (su3IterKernel L (T - R) β uR u₀ : ℂ)) := by
            funext uR; dsimp [H]; ring
          rw [hrew, integral_const_mul,
            integral_rowHaar_iterKernel_pieri hL (Nat.sub_pos_of_lt hRT) r β u₀, mul_assoc]
        simp_rw [hinner_uR, integral_const_mul]
        have hpair_u0 : ∀ s : ℕ × ℕ,
            ∫ u₀ : Fin L → SU3,
              ((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                star (su3MatChar s.1 s.2 (slicePolyakov u₀)) ∂rowHaar L =
              pieriSel r s := by
          intro s
          have hmap := (measurePreserving_slicePolyakov hL).map_eq
          have hmg : AEStronglyMeasurable (fun P : SU3 =>
              (P.mat.trace * su3MatChar r.1 r.2 P) * star (su3MatChar s.1 s.2 P))
              ((rowHaar L).map slicePolyakov) := by
            rw [hmap]
            exact ((continuous_su3Trace.mul (continuous_su3MatChar r.1 r.2)).mul
              (continuous_star.comp (continuous_su3MatChar s.1 s.2))).aestronglyMeasurable
          have him := integral_map continuous_slicePolyakov.aemeasurable hmg
          rw [hmap] at him
          exact him.symm.trans (integral_su3Haar_pieri_pair r s)
        have hadd_u0 :
            ∫ u₀ : Fin L → SU3,
              ((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                ((((su3PlaqZ β * su3CharRatio (r.1 + 1) r.2 β) ^ (L * (T - R)) : ℝ) : ℂ) *
                    star (su3MatChar (r.1 + 1) r.2 (slicePolyakov u₀)) +
                  (if 0 < r.1 then
                    (((su3PlaqZ β *
                      su3CharRatio (r.1 - 1) (r.2 + 1) β) ^ (L * (T - R)) : ℝ) : ℂ) *
                      star (su3MatChar (r.1 - 1) (r.2 + 1) (slicePolyakov u₀))
                  else 0) +
                  (if 0 < r.2 then
                    (((su3PlaqZ β * su3CharRatio r.1 (r.2 - 1) β) ^ (L * (T - R)) : ℝ) : ℂ) *
                      star (su3MatChar r.1 (r.2 - 1) (slicePolyakov u₀))
                  else 0)) ∂rowHaar L =
              (((su3PlaqZ β * su3CharRatio (r.1 + 1) r.2 β) ^ (L * (T - R)) : ℝ) : ℂ) +
                (if 0 < r.1 then
                  (((su3PlaqZ β *
                    su3CharRatio (r.1 - 1) (r.2 + 1) β) ^ (L * (T - R)) : ℝ) : ℂ)
                else 0) +
                (if 0 < r.2 then
                  (((su3PlaqZ β * su3CharRatio r.1 (r.2 - 1) β) ^ (L * (T - R)) : ℝ) : ℂ)
                else 0) := by
          have hint_s : ∀ s : ℕ × ℕ, Integrable (fun u₀ : Fin L → SU3 =>
              ((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                star (su3MatChar s.1 s.2 (slicePolyakov u₀))) (rowHaar L) := fun s =>
            (((continuous_su3Trace.comp continuous_slicePolyakov).mul
              ((continuous_su3MatChar r.1 r.2).comp continuous_slicePolyakov)).mul
              (continuous_star.comp ((continuous_su3MatChar s.1 s.2).comp
                continuous_slicePolyakov))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          let t1 : (Fin L → SU3) → ℂ := fun u₀ =>
            (((su3PlaqZ β * su3CharRatio (r.1 + 1) r.2 β) ^ (L * (T - R)) : ℝ) : ℂ) *
              (((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                star (su3MatChar (r.1 + 1) r.2 (slicePolyakov u₀)))
          let t2 : (Fin L → SU3) → ℂ := fun u₀ =>
            if 0 < r.1 then
              (((su3PlaqZ β *
                su3CharRatio (r.1 - 1) (r.2 + 1) β) ^ (L * (T - R)) : ℝ) : ℂ) *
                (((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                  star (su3MatChar (r.1 - 1) (r.2 + 1) (slicePolyakov u₀)))
            else 0
          let t3 : (Fin L → SU3) → ℂ := fun u₀ =>
            if 0 < r.2 then
              (((su3PlaqZ β * su3CharRatio r.1 (r.2 - 1) β) ^ (L * (T - R)) : ℝ) : ℂ) *
                (((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                  star (su3MatChar r.1 (r.2 - 1) (slicePolyakov u₀)))
            else 0
          have hrew : (fun u₀ : Fin L → SU3 =>
              ((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                ((((su3PlaqZ β * su3CharRatio (r.1 + 1) r.2 β) ^ (L * (T - R)) : ℝ) : ℂ) *
                    star (su3MatChar (r.1 + 1) r.2 (slicePolyakov u₀)) +
                  (if 0 < r.1 then
                    (((su3PlaqZ β *
                      su3CharRatio (r.1 - 1) (r.2 + 1) β) ^ (L * (T - R)) : ℝ) : ℂ) *
                      star (su3MatChar (r.1 - 1) (r.2 + 1) (slicePolyakov u₀))
                  else 0) +
                  (if 0 < r.2 then
                    (((su3PlaqZ β * su3CharRatio r.1 (r.2 - 1) β) ^ (L * (T - R)) : ℝ) : ℂ) *
                      star (su3MatChar r.1 (r.2 - 1) (slicePolyakov u₀))
                  else 0))) =
              fun u₀ => t1 u₀ + (t2 u₀ + t3 u₀) := by
            funext u₀; dsimp [t1, t2, t3]; split_ifs <;> ring
          have hif1 : Integrable t2 (rowHaar L) := by
            dsimp [t2]
            by_cases hp : 0 < r.1
            · simp only [hp, ↓reduceIte]; exact (hint_s (r.1 - 1, r.2 + 1)).const_mul _
            · simp only [hp, ↓reduceIte]; exact integrable_zero _ _ _
          have hif2 : Integrable t3 (rowHaar L) := by
            dsimp [t3]
            by_cases hq : 0 < r.2
            · simp only [hq, ↓reduceIte]; exact (hint_s (r.1, r.2 - 1)).const_mul _
            · simp only [hq, ↓reduceIte]; exact integrable_zero _ _ _
          have hif0 : Integrable t1 (rowHaar L) := (hint_s (r.1 + 1, r.2)).const_mul _
          have hI0 : (∫ u₀ : Fin L → SU3, t1 u₀ ∂rowHaar L) =
              (((su3PlaqZ β * su3CharRatio (r.1 + 1) r.2 β) ^ (L * (T - R)) : ℝ) : ℂ) := by
            have hrew1 : t1 = fun u₀ : Fin L → SU3 =>
                (((su3PlaqZ β * su3CharRatio (r.1 + 1) r.2 β) ^ (L * (T - R)) : ℝ) : ℂ) *
                  (((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                    star (su3MatChar (r.1 + 1) r.2 (slicePolyakov u₀))) := rfl
            rw [hrew1, integral_const_mul, hpair_u0 (r.1 + 1, r.2), pieriSel_diag_1, mul_one]
          have hI1 :
              (∫ u₀ : Fin L → SU3, t2 u₀ ∂rowHaar L) =
                if 0 < r.1 then
                  (((su3PlaqZ β *
                    su3CharRatio (r.1 - 1) (r.2 + 1) β) ^ (L * (T - R)) : ℝ) : ℂ)
                else 0 := by
            by_cases hp : 0 < r.1
            · have hrew2 : t2 = fun u₀ : Fin L → SU3 =>
                  (((su3PlaqZ β *
                    su3CharRatio (r.1 - 1) (r.2 + 1) β) ^ (L * (T - R)) : ℝ) : ℂ) *
                    (((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                      star (su3MatChar (r.1 - 1) (r.2 + 1) (slicePolyakov u₀))) :=
                funext fun u₀ => by simp [t2, hp]
              rw [hrew2, integral_const_mul, hpair_u0 (r.1 - 1, r.2 + 1), pieriSel_diag_2 hp,
                mul_one]
              simp only [hp, ↓reduceIte]
            · have hrew2 : t2 = fun _ => (0 : ℂ) := funext fun u₀ => by simp [t2, hp]
              rw [hrew2, integral_zero]; simp only [hp, ↓reduceIte]
          have hI2 :
              (∫ u₀ : Fin L → SU3, t3 u₀ ∂rowHaar L) =
                if 0 < r.2 then
                  (((su3PlaqZ β * su3CharRatio r.1 (r.2 - 1) β) ^ (L * (T - R)) : ℝ) : ℂ)
                else 0 := by
            by_cases hq : 0 < r.2
            · have hrew3 : t3 = fun u₀ : Fin L → SU3 =>
                  (((su3PlaqZ β * su3CharRatio r.1 (r.2 - 1) β) ^ (L * (T - R)) : ℝ) : ℂ) *
                    (((slicePolyakov u₀).mat.trace * su3MatChar r.1 r.2 (slicePolyakov u₀)) *
                      star (su3MatChar r.1 (r.2 - 1) (slicePolyakov u₀))) :=
                funext fun u₀ => by simp [t3, hq]
              rw [hrew3, integral_const_mul, hpair_u0 (r.1, r.2 - 1), pieriSel_diag_3 hq, mul_one]
              simp only [hq, ↓reduceIte]
            · have hrew3 : t3 = fun _ => (0 : ℂ) := funext fun u₀ => by simp [t3, hq]
              rw [hrew3, integral_zero]; simp only [hq, ↓reduceIte]
          rw [hrew,
            integral_add (f := t1) (g := fun u₀ => t2 u₀ + t3 u₀) hif0 (hif1.add hif2),
            integral_add (f := t2) (g := t3) hif1 hif2, hI0, hI1, hI2, add_assoc]
        rw [hadd_u0]
        have hL_pow : L * R + L * (T - R) = L * T := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' hRT.le]
        have hreal :
            (su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * R) *
                ((su3PlaqZ β * su3CharRatio (r.1 + 1) r.2 β) ^ (L * (T - R)) +
                  (if 0 < r.1 then
                    (su3PlaqZ β * su3CharRatio (r.1 - 1) (r.2 + 1) β) ^ (L * (T - R)) else 0) +
                  (if 0 < r.2 then
                    (su3PlaqZ β * su3CharRatio r.1 (r.2 - 1) β) ^ (L * (T - R)) else 0)) =
              su3PlaqZ β ^ (L * T) *
                (su3CharRatio r.1 r.2 β ^ (L * R) *
                  (su3CharRatio (r.1 + 1) r.2 β ^ (L * (T - R)) +
                    (if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (T - R)) else 0) +
                    (if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ (L * (T - R)) else 0))) := by
          have hz_eq :
              su3PlaqZ β ^ (L * R) * su3PlaqZ β ^ (L * (T - R)) = su3PlaqZ β ^ (L * T) := by
            rw [← pow_add, hL_pow]
          calc (su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ (L * R) *
                ((su3PlaqZ β * su3CharRatio (r.1 + 1) r.2 β) ^ (L * (T - R)) +
                  (if 0 < r.1 then
                    (su3PlaqZ β * su3CharRatio (r.1 - 1) (r.2 + 1) β) ^ (L * (T - R)) else 0) +
                  (if 0 < r.2 then
                    (su3PlaqZ β * su3CharRatio r.1 (r.2 - 1) β) ^ (L * (T - R)) else 0))
              = su3PlaqZ β ^ (L * R) * su3PlaqZ β ^ (L * (T - R)) *
                  (su3CharRatio r.1 r.2 β ^ (L * R) *
                    (su3CharRatio (r.1 + 1) r.2 β ^ (L * (T - R)) +
                      (if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (T - R)) else 0) +
                      (if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ (L * (T - R)) else 0))) := by
                  simp_rw [mul_pow]; split_ifs <;> ring
            _ = _ := by rw [hz_eq]
        have hc := congrArg Complex.ofReal hreal
        simpa only [Complex.ofReal_mul, Complex.ofReal_add, apply_ite Complex.ofReal,
          Complex.ofReal_zero] using hc
      simp_rw [htermH, tsum_mul_left]
  rw [hnum_rew, hnum_eq, su3HaarTorusZ_eq_migdal hL hT β]
  unfold su3TorusZ su3TorusFundCorr
  have hz : 0 < su3PlaqZ β := by rw [← su3HaarPlaqZ_eq_su3PlaqZ]; exact su3HaarPlaqZ_pos β
  have hzc : (su3PlaqZ β : ℂ) ^ (L * T) ≠ 0 := by exact_mod_cast pow_ne_zero (L * T) hz.ne'
  rw [← Complex.ofReal_tsum]; push_cast; field_simp [hzc]

/-- Exact genus-1 torus fundamental Polyakov 2-point correlator (Wilson action `exp(-S_W)`):
`⟨Tr P₀ Tr P_R^*⟩_{T}^{Wilson} / Z_T^{Wilson} = su3TorusFundCorr L R T β`. -/
theorem su3HaarTorusWilsonFundCorr_eq_su3TorusFundCorr {L R T : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hRT : R < T) (β : ℝ) :
    (∫ U : TorusLinkConfig L T,
        (torusPolyakov U ⟨0, hT⟩).mat.trace *
          star ((torusPolyakov U ⟨R, hRT⟩).mat.trace) *
          (Real.exp (-torusWilsonAction β U) : ℂ) ∂torusHaar L T) /
        (su3HaarTorusWilsonZ L T β : ℂ) =
      (su3TorusFundCorr L R T β : ℂ) := by
  have hexp_pos : 0 < Real.exp (-β * ((L * T : ℕ) : ℝ)) := Real.exp_pos _
  have hec : (Real.exp (-β * ((L * T : ℕ) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hexp_pos.ne'
  have hshift : ∀ U : TorusLinkConfig L T, (Real.exp (-torusWilsonAction β U) : ℂ) =
      (Real.exp (-β * ((L * T : ℕ) : ℝ)) : ℂ) *
        (Real.exp ((β / 3) * ∑ r : Fin L, ∑ t : Fin T, (torusPlaquette U r t).mat.trace.re) :
          ℂ) := fun U => by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; unfold torusWilsonAction
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, mul_sub, Finset.mul_sum]; ring
  have hrew :
      (∫ U : TorusLinkConfig L T, (torusPolyakov U ⟨0, hT⟩).mat.trace *
          star ((torusPolyakov U ⟨R, hRT⟩).mat.trace) *
          (Real.exp (-torusWilsonAction β U) : ℂ) ∂torusHaar L T) =
        (Real.exp (-β * ((L * T : ℕ) : ℝ)) : ℂ) *
          ∫ U : TorusLinkConfig L T, (torusPolyakov U ⟨0, hT⟩).mat.trace *
              star ((torusPolyakov U ⟨R, hRT⟩).mat.trace) *
              (Real.exp ((β / 3) * ∑ r : Fin L, ∑ t : Fin T,
                (torusPlaquette U r t).mat.trace.re) : ℂ) ∂torusHaar L T := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [hshift U]; ring
  rw [hrew, su3HaarTorusWilsonZ_eq_mul_torusZ, Complex.ofReal_mul, mul_div_mul_left _ _ hec]
  exact su3HaarTorusFundCorr_eq_su3TorusFundCorr hL hT hRT β
end
end BotgeAnalysisLean
