/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.SmoothLaplacianReg

/-!
# Tier C (Part 2b): Smooth curved Hodge theorem (Theorem 3.4)

For any uniformly elliptic `ℤⁿ`-periodic smooth (`C^∞`) Riemannian metric `g`, this module proves:

* `allSobolevFormOfNatLift` and `curvedSmoothCodiffAll`: projective-limit smooth forms and the
  smooth curved codifferential `d*_g : AllSobolevForm n (k'+1) →ₗ[ℝ] AllSobolevForm n k'`.
* `curvedSmoothHarmonic`, `curvedSmoothHarmonicEquivL2`, and `curvedSmoothHarmonic_smooth`:
  every weak `L²_g`-harmonic `k`-form is automatically `C^∞` (via first-order elliptic bootstrap
  and `Flat.smoothPeriodicEquivAllSobolev`).
* `curvedSmoothGreen`, `curvedSmoothHarmProj`, and `curvedSmoothHodge_decomp`: smooth curved
  Green's operator and exact unique `L²_g`-orthogonal smooth curved Hodge decomposition in
  `AllSobolevForm n k.1` (from Core Theorem 0.2 `thm_mixed_hodge_well_posed` and all-order
  Laplacian regularity `curved_laplacian_regularity`).
* `curvedSmoothHarmonicEquivDeRham`, `finrank_curvedSmoothHarmonic`, `euler_curvedSmoothComplex`,
  and `curvedSmoothHarmonicStar`: canonical de Rham isomorphism, Betti numbers `n.choose k`,
  vanishing Euler characteristic (`n ≥ 1`), and smooth curved Poincaré duality.
* **Theorem 3.4 (`thm_smooth_curved_hodge`)**: capstone bundle.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators
open Submodule

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Core
open BotgeAnalysis2Lean.Flat

/-! ### Part 1: Projective-limit lift and smooth curved codifferential -/

/-- Lift a compatible sequence `f : ∀ m : ℕ, SobolevForm n k (m : ℝ)` into `AllSobolevForm n k`. -/
def allSobolevFormOfNatLift {n k : ℕ} (f : ∀ m : ℕ, SobolevForm n k (m : ℝ))
    (hcompat : ∀ m : ℕ, flatFormEmbed n k (Nat.cast_nonneg m) (f m) =
      flatFormEmbed n k (Nat.cast_nonneg 0) (f 0)) :
    AllSobolevForm n k :=
  fun I =>
    { atLevel := fun s =>
        let m : ℕ := Nat.ceil (max s 0)
        sobolevEmbed ((le_max_left s 0).trans (Nat.le_ceil _)) ((f m).ofLp I)
      compat := fun {s t} hst => by
        ext ξ
        let ms : ℕ := Nat.ceil (max s 0)
        let mt : ℕ := Nat.ceil (max t 0)
        have h1 := congrArg (fun u => (u.ofLp I).coeff ξ) (hcompat ms)
        have h2 := congrArg (fun u => (u.ofLp I).coeff ξ) (hcompat mt)
        rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatFormEmbed_apply, sobolevEmbed_coeff] at h1
        rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatFormEmbed_apply, sobolevEmbed_coeff] at h2
        simp only [sobolevEmbed_coeff]
        exact h2.trans h1.symm }

theorem allSobolevFormOfNatLift_coeff {n k : ℕ} (f : ∀ m : ℕ, SobolevForm n k (m : ℝ))
    (hcompat : ∀ m : ℕ, flatFormEmbed n k (Nat.cast_nonneg m) (f m) =
      flatFormEmbed n k (Nat.cast_nonneg 0) (f 0))
    (I : FormIdx n k) (s : ℝ) (ξ : Freq n) :
    ((allSobolevFormOfNatLift f hcompat I).atLevel s).coeff ξ = ((f 0).ofLp I).coeff ξ := by
  let m : ℕ := Nat.ceil (max s 0)
  have h1 := congrArg (fun u => (u.ofLp I).coeff ξ) (hcompat m)
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatFormEmbed_apply, sobolevEmbed_coeff] at h1
  change (sobolevEmbed _ ((f m).ofLp I)).coeff ξ = _
  rw [sobolevEmbed_coeff]; exact h1

theorem allSobolevFormOfNatLift_L2 {n k : ℕ} (f : ∀ m : ℕ, SobolevForm n k (m : ℝ))
    (hcompat : ∀ m : ℕ, flatFormEmbed n k (Nat.cast_nonneg m) (f m) =
      flatFormEmbed n k (Nat.cast_nonneg 0) (f 0)) :
    (WithLp.toLp 2 fun I => (allSobolevFormOfNatLift f hcompat I).atLevel 0 : L2Form n k) =
      flatFormEmbed n k (Nat.cast_nonneg 0) (f 0) := by
  apply WithLp.ofLp_injective 2; funext I; ext ξ
  rw [flatFormEmbed_apply, sobolevEmbed_coeff]
  exact allSobolevFormOfNatLift_coeff f hcompat I 0 ξ

/-- Extract the `L²` form `(ω_I).atLevel 0` from a smooth form `ω : AllSobolevForm n k`. -/
def allSobolevFormToL2 {n k : ℕ} : AllSobolevForm n k →ₗ[ℝ] L2Form n k where
  toFun ω := WithLp.toLp 2 fun I => (ω I).atLevel 0
  map_add' _ _ := by apply WithLp.ofLp_injective 2; funext I; rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; funext I; rfl

theorem allSobolevFormToL2_coeff {n k : ℕ} (ω : AllSobolevForm n k) (I : FormIdx n k) (ξ : Freq n) :
    ((allSobolevFormToL2 ω).ofLp I).coeff ξ = ((ω I).atLevel 0).coeff ξ := rfl

theorem allSobolevForm_coeff_eq {n k : ℕ} (ω : AllSobolevForm n k) (I : FormIdx n k)
    (s t : ℝ) (ξ : Freq n) :
    ((ω I).atLevel s).coeff ξ = ((ω I).atLevel t).coeff ξ := by
  by_cases h : s ≤ t
  · have hc := congrArg (fun u => u.coeff ξ) ((ω I).compat h)
    rw [sobolevEmbed_coeff] at hc; exact hc.symm
  · have hc := congrArg (fun u => u.coeff ξ) ((ω I).compat (le_of_not_ge h))
    rwa [sobolevEmbed_coeff] at hc

theorem allSobolevFormToL2_embed_nat {n k : ℕ} (ω : AllSobolevForm n k) (m : ℕ) :
    flatFormEmbed n k (Nat.cast_nonneg m) (WithLp.toLp 2 fun I => (ω I).atLevel (m : ℝ)) =
      allSobolevFormToL2 ω := by
  apply WithLp.ofLp_injective 2; funext I; ext ξ
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, allSobolevFormToL2_coeff]
  exact allSobolevForm_coeff_eq ω I (m : ℝ) 0 ξ

theorem allSobolevFormToL2_injective {n k : ℕ} :
    Function.Injective (allSobolevFormToL2 (n := n) (k := k)) := fun ω η h => by
  funext I; ext s ξ
  have h0 := congrArg (fun u : L2Form n k => (u.ofLp I).coeff ξ) h
  rw [allSobolevFormToL2_coeff, allSobolevFormToL2_coeff] at h0
  rw [allSobolevForm_coeff_eq ω I s 0 ξ, allSobolevForm_coeff_eq η I s 0 ξ, h0]

theorem allSobolevForm_toL2_mem_curvedDOp {n : ℕ} (g : SmoothMetric n) (k : ℕ)
    (ω : AllSobolevForm n k) :
    ∃ hdom : (⟨allSobolevFormToL2 ω⟩ : CurvedL2Form g.toRoughMetric k) ∈
        (curvedDOp g.toRoughMetric k).domain,
      (curvedDOp g.toRoughMetric k ⟨⟨allSobolevFormToL2 ω⟩, hdom⟩).ofFlat =
        allSobolevFormToL2 (smoothD n k ω) := by
  let ω1 : SobolevForm n k ((0 + 1 : ℕ) : ℝ) :=
    WithLp.toLp 2 fun I => (ω I).atLevel ((0 + 1 : ℕ) : ℝ)
  have he1 : flatFormEmbed n k (Nat.cast_nonneg (0 + 1)) ω1 = allSobolevFormToL2 ω :=
    allSobolevFormToL2_embed_nat ω (0 + 1)
  have hdom : (⟨allSobolevFormToL2 ω⟩ : CurvedL2Form g.toRoughMetric k) ∈
      (curvedDOp g.toRoughMetric k).domain := by
    rw [← he1]; exact flatFormEmbed_mem_curvedDOp_nat g le_rfl ω1
  refine ⟨hdom, ?_⟩
  have hsub : (curvedDOp g.toRoughMetric k ⟨⟨allSobolevFormToL2 ω⟩, hdom⟩).ofFlat =
      (curvedDOp g.toRoughMetric k
        ⟨⟨flatFormEmbed n k (Nat.cast_nonneg (0 + 1)) ω1⟩,
          flatFormEmbed_mem_curvedDOp_nat g le_rfl ω1⟩).ofFlat :=
    congrArg (fun x => (curvedDOp g.toRoughMetric k x).ofFlat)
      (Subtype.ext (CurvedL2Form.ext he1.symm))
  rw [hsub, curvedDOp_apply_embed_nat (s := 0) g ω1]
  apply WithLp.ofLp_injective 2; funext J; ext ξ
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatD_apply, allSobolevFormToL2_coeff]
  change (∑ j : Fin n, if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) •
        partialDeriv n j ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) _
          ((ω (eraseIdx J j hj)).atLevel ((0 + 1 : ℕ) : ℝ))
    else 0).coeff ξ =
    (∑ j : Fin n, if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) •
        partialDeriv n j 0 (0 + 1) _ ((ω (eraseIdx J j hj)).atLevel (0 + 1))
    else 0).coeff ξ
  rw [scalarSumCoeff, scalarSumCoeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff]
    congr 2; exact allSobolevForm_coeff_eq _ _ _ _ _
  · simp [hj]

/-- Smooth curved codifferential `d*_{g,k'} : AllSobolevForm n (k'+1) →ₗ[ℝ] AllSobolevForm n k'`. -/
def curvedSmoothCodiffAll {n : ℕ} (g : SmoothMetric n) (k' : ℕ) :
    AllSobolevForm n (k' + 1) →ₗ[ℝ] AllSobolevForm n k' where
  toFun ω I :=
    { atLevel := fun s =>
        let m : ℕ := Nat.ceil (max s 0)
        sobolevEmbed ((le_max_left s 0).trans (Nat.le_ceil _))
          ((curvedSmoothCodiff g k' m
            (WithLp.toLp 2 fun J => (ω J).atLevel ((m + 1 : ℕ) : ℝ))).ofLp I)
      compat := fun {s t} hst => by
        ext ξ
        let ms : ℕ := Nat.ceil (max s 0)
        let mt : ℕ := Nat.ceil (max t 0)
        have hle : ms ≤ mt := Nat.ceil_mono (max_le_max hst le_rfl)
        have hce := curvedSmoothCodiff_embed g k' ms mt hle
          (WithLp.toLp 2 fun J => (ω J).atLevel ((mt + 1 : ℕ) : ℝ))
        have hω : flatFormEmbed n (k' + 1) (Nat.cast_le.mpr (Nat.add_le_add_right hle 1))
            (WithLp.toLp 2 fun J => (ω J).atLevel ((mt + 1 : ℕ) : ℝ)) =
            WithLp.toLp 2 fun J => (ω J).atLevel ((ms + 1 : ℕ) : ℝ) := by
          apply WithLp.ofLp_injective 2; funext J; ext ζ
          rw [flatFormEmbed_apply, sobolevEmbed_coeff]
          exact allSobolevForm_coeff_eq ω J _ _ ζ
        rw [hω] at hce
        have h1 := congrArg (fun u => (u.ofLp I).coeff ξ) hce
        rw [flatFormEmbed_apply, sobolevEmbed_coeff] at h1
        simp only [sobolevEmbed_coeff]
        exact h1 }
  map_add' ω η := by
    funext I; ext s ξ
    let m : ℕ := Nat.ceil (max s 0)
    have hadd : (WithLp.toLp 2 fun J => ((ω + η) J).atLevel ((m + 1 : ℕ) : ℝ)) =
        (WithLp.toLp 2 fun J => (ω J).atLevel ((m + 1 : ℕ) : ℝ)) +
        (WithLp.toLp 2 fun J => (η J).atLevel ((m + 1 : ℕ) : ℝ)) := by
      apply WithLp.ofLp_injective 2; funext J; rfl
    change (sobolevEmbed _ ((curvedSmoothCodiff g k' m _).ofLp I)).coeff ξ =
      (sobolevEmbed _ ((curvedSmoothCodiff g k' m _).ofLp I)).coeff ξ +
      (sobolevEmbed _ ((curvedSmoothCodiff g k' m _).ofLp I)).coeff ξ
    rw [hadd, map_add, WithLp.ofLp_add, Pi.add_apply, map_add, SobolevScalar.add_coeff]
  map_smul' r ω := by
    funext I; ext s ξ
    let m : ℕ := Nat.ceil (max s 0)
    have hsm : (WithLp.toLp 2 fun J => ((r • ω) J).atLevel ((m + 1 : ℕ) : ℝ)) =
        r • (WithLp.toLp 2 fun J => (ω J).atLevel ((m + 1 : ℕ) : ℝ)) := by
      apply WithLp.ofLp_injective 2; funext J; rfl
    change (sobolevEmbed _ ((curvedSmoothCodiff g k' m _).ofLp I)).coeff ξ =
      r • (sobolevEmbed _ ((curvedSmoothCodiff g k' m _).ofLp I)).coeff ξ
    rw [hsm, map_smul, WithLp.ofLp_smul, Pi.smul_apply, map_smul, SobolevScalar.smul_coeff]
    simp only [Complex.real_smul]
    rfl

theorem curvedSmoothCodiffAll_L2 {n : ℕ} (g : SmoothMetric n) (k' : ℕ)
    (ω : AllSobolevForm n (k' + 1)) :
    ∃ hdom : (⟨allSobolevFormToL2 ω⟩ : CurvedL2Form g.toRoughMetric (k' + 1)) ∈
        (curvedDOp g.toRoughMetric k')†.domain,
      ((curvedDOp g.toRoughMetric k')† ⟨⟨allSobolevFormToL2 ω⟩, hdom⟩).ofFlat =
        allSobolevFormToL2 (curvedSmoothCodiffAll g k' ω) := by
  let ω1 : SobolevForm n (k' + 1) ((0 + 1 : ℕ) : ℝ) :=
    WithLp.toLp 2 fun J => (ω J).atLevel ((0 + 1 : ℕ) : ℝ)
  have he1 : flatFormEmbed n (k' + 1) (Nat.cast_nonneg 1) ω1 = allSobolevFormToL2 ω :=
    allSobolevFormToL2_embed_nat ω 1
  have hdom : (⟨allSobolevFormToL2 ω⟩ : CurvedL2Form g.toRoughMetric (k' + 1)) ∈
      (curvedDOp g.toRoughMetric k')†.domain := by
    rw [← he1]; exact flatFormEmbed_mem_curvedDOp_adjoint_nat g le_rfl ω1
  refine ⟨hdom, ?_⟩
  have hcs := curvedSmoothCodiff_eq_adjoint g k' 0 ω1
  have heq_sub : ((curvedDOp g.toRoughMetric k')† ⟨⟨allSobolevFormToL2 ω⟩, hdom⟩).ofFlat =
      flatFormEmbed n k' (Nat.cast_nonneg 0) (curvedSmoothCodiff g k' 0 ω1) := by
    rw [hcs]; congr 1
    exact congrArg (fun x => (curvedDOp g.toRoughMetric k')† x)
      (Subtype.ext (CurvedL2Form.ext he1.symm))
  rw [heq_sub]
  apply WithLp.ofLp_injective 2; funext I; ext ξ
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, allSobolevFormToL2_coeff]
  change ((curvedSmoothCodiff g k' 0 ω1).ofLp I).coeff ξ =
    (sobolevEmbed _ ((curvedSmoothCodiff g k' (Nat.ceil (max (0 : ℝ) 0)) _).ofLp I)).coeff ξ
  rw [sobolevEmbed_coeff]
  have hm : Nat.ceil (max (0 : ℝ) 0) = 0 := by simp
  have hce := curvedSmoothCodiff_embed g k' 0 (Nat.ceil (max (0 : ℝ) 0)) (Nat.zero_le _)
    (WithLp.toLp 2 fun J => (ω J).atLevel ((Nat.ceil (max (0 : ℝ) 0) + 1 : ℕ) : ℝ))
  have hω : flatFormEmbed n (k' + 1)
      (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.zero_le _) 1))
      (WithLp.toLp 2 fun J => (ω J).atLevel ((Nat.ceil (max (0 : ℝ) 0) + 1 : ℕ) : ℝ)) = ω1 := by
    apply WithLp.ofLp_injective 2; funext J; ext ζ
    rw [flatFormEmbed_apply, sobolevEmbed_coeff]
    exact allSobolevForm_coeff_eq ω J _ _ ζ
  rw [hω] at hce
  have h1 := congrArg (fun u => (u.ofLp I).coeff ξ) hce
  rw [flatFormEmbed_apply, sobolevEmbed_coeff] at h1
  exact h1.symm

/-- Incoming smooth curved codifferential (`0` at degree `0`). -/
def curvedSmoothCodiffIn {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) :
    AllSobolevForm n k.1 →ₗ[ℝ] smoothDegPred n k :=
  match k with
  | ⟨0, _⟩ => 0
  | ⟨k' + 1, _⟩ => curvedSmoothCodiffAll g k'

/-! ### Part 2: Smooth curved harmonic forms and `C^∞` regularity -/

/-- Smooth curved harmonic `k`-forms `ker d_k ∩ ker d*_{g,k-1} ⊆ AllSobolevForm n k`. -/
def curvedSmoothHarmonic {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) :
    Submodule ℝ (AllSobolevForm n k.1) :=
  LinearMap.ker (smoothD n k.1) ⊓ LinearMap.ker (curvedSmoothCodiffIn g k)

/-- Smooth lift of a weak `L²_g`-harmonic `k`-form using all-order first-order bootstrap. -/
theorem curvedWeakHarmonic_lift {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (h : (curvedSegment g.toRoughMetric k).harmonic) :
    ∃ ω : curvedSmoothHarmonic g k, allSobolevFormToL2 ω.1 = h.1.ofFlat := by
  have hh_d1 : h.1 ∈ (curvedSegment g.toRoughMetric k).d₁.domain := (mem_kerSub_iff.mp h.2.1).1
  have hh_d1_0 : (curvedSegment g.toRoughMetric k).d₁ ⟨h.1, hh_d1⟩ = 0 :=
    (mem_kerSub_iff.mp h.2.1).2
  have hh_d0 : h.1 ∈ (curvedSegment g.toRoughMetric k).d₀†.domain := (mem_kerSub_iff.mp h.2.2).1
  have hh_d0_0 : (curvedSegment g.toRoughMetric k).d₀† ⟨h.1, hh_d0⟩ = 0 :=
    (mem_kerSub_iff.mp h.2.2).2
  obtain ⟨_, _, hCb0⟩ := curved_domBoth_L2_lift g k
  obtain ⟨h1, hh1_e, _⟩ := hCb0 ⟨h.1, hh_d1, hh_d0⟩
  have hd_h1 : flatD n k.1 0 1 (by norm_num) h1 = 0 := by
    rw [← flatDOp_apply_embed h1]
    have hsub : (⟨flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) h1,
        flatFormEmbed_mem_flatDOp h1⟩ : (flatDOp n k.1).domain) = ⟨h.1.ofFlat, hh_d1⟩ :=
      Subtype.ext hh1_e
    rw [hsub]
    exact congrArg CurvedL2Form.ofFlat hh_d1_0
  have hlift : ∀ m : ℕ, ∃ hm : SobolevForm n k.1 (m : ℝ),
      flatFormEmbed n k.1 (Nat.cast_nonneg m) hm = h.1.ofFlat := fun m => by
    cases m with
    | zero =>
      refine ⟨sobolevFormCast (by norm_num) h.1.ofFlat, ?_⟩
      apply WithLp.ofLp_injective 2; funext I; ext ξ
      simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
    | succ r =>
      cases k with
      | mk kv hkv =>
        cases kv with
        | zero =>
          obtain ⟨_, _, hboot⟩ := curved_firstOrder_bootstrap_zero g r
          obtain ⟨hr, hhr_e, _⟩ := hboot h1 0 (by rw [hd_h1, map_zero])
          exact ⟨hr, (flatFormEmbed_trans _ _ hr).symm.trans (by rw [hhr_e, hh1_e])⟩
        | succ k' =>
          have hds_h1 : curvedSmoothCodiff0 g k' h1 = 0 := by
            rw [curvedSmoothCodiff0_eq_adjoint g k' h1]
            have hsub : (⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) h1⟩,
                flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' h1⟩ :
                (curvedDOp g.toRoughMetric k')†.domain) = ⟨h.1, hh_d0⟩ :=
              Subtype.ext (CurvedL2Form.ext hh1_e)
            rw [hsub]
            exact congrArg CurvedL2Form.ofFlat hh_d0_0
          obtain ⟨_, _, hboot⟩ := curved_firstOrder_bootstrap_succ (k' := k') g r
          obtain ⟨hr, hhr_e, _⟩ := hboot h1 0 0 (by rw [hd_h1, map_zero])
            (by rw [hds_h1, map_zero])
          exact ⟨hr, (flatFormEmbed_trans _ _ hr).symm.trans (by rw [hhr_e, hh1_e])⟩
  choose f hf using hlift
  have hcompat : ∀ m : ℕ, flatFormEmbed n k.1 (Nat.cast_nonneg m) (f m) =
      flatFormEmbed n k.1 (Nat.cast_nonneg 0) (f 0) := fun m => (hf m).trans (hf 0).symm
  let ω := allSobolevFormOfNatLift f hcompat
  have hω_L2 : allSobolevFormToL2 ω = h.1.ofFlat :=
    (allSobolevFormOfNatLift_L2 f hcompat).trans (hf 0)
  have hω_d : smoothD n k.1 ω = 0 := by
    apply allSobolevFormToL2_injective
    have ⟨hdom, heq⟩ := allSobolevForm_toL2_mem_curvedDOp g k.1 ω
    rw [← heq, map_zero]
    have hsub : (⟨⟨allSobolevFormToL2 ω⟩, hdom⟩ : (curvedDOp g.toRoughMetric k.1).domain) =
        ⟨h.1, hh_d1⟩ := Subtype.ext (CurvedL2Form.ext hω_L2)
    rw [show (curvedDOp g.toRoughMetric k.1 ⟨⟨allSobolevFormToL2 ω⟩, _⟩).ofFlat =
        (curvedDOp g.toRoughMetric k.1 ⟨h.1, hh_d1⟩).ofFlat from
      congrArg (fun x => (curvedDOp g.toRoughMetric k.1 x).ofFlat) hsub]
    exact congrArg CurvedL2Form.ofFlat hh_d1_0
  have hω_ds : curvedSmoothCodiffIn g k ω = 0 := by
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero => rfl
    | succ k' =>
      apply allSobolevFormToL2_injective
      obtain ⟨hdom, heq⟩ := curvedSmoothCodiffAll_L2 g k' ω
      rw [curvedSmoothCodiffIn, ← heq, map_zero]
      have hsub : (⟨⟨allSobolevFormToL2 ω⟩, hdom⟩ : (curvedDOp g.toRoughMetric k')†.domain) =
          ⟨h.1, hh_d0⟩ := Subtype.ext (CurvedL2Form.ext hω_L2)
      rw [show ((curvedDOp g.toRoughMetric k')† ⟨⟨allSobolevFormToL2 ω⟩, hdom⟩).ofFlat =
          ((curvedDOp g.toRoughMetric k')† ⟨h.1, hh_d0⟩).ofFlat from
        congrArg (fun x => ((curvedDOp g.toRoughMetric k')† x).ofFlat) hsub]
      exact congrArg CurvedL2Form.ofFlat hh_d0_0
  exact ⟨⟨ω, LinearMap.mem_ker.mpr hω_d, LinearMap.mem_ker.mpr hω_ds⟩, hω_L2⟩

/-- Linear isomorphism between smooth and weak `L²_g`-harmonic `k`-forms. -/
def curvedSmoothHarmonicEquivL2 {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) :
    curvedSmoothHarmonic g k ≃ₗ[ℝ] (curvedSegment g.toRoughMetric k).harmonic :=
  let toL2 : curvedSmoothHarmonic g k →ₗ[ℝ] (curvedSegment g.toRoughMetric k).harmonic :=
    { toFun := fun ω =>
        ⟨⟨allSobolevFormToL2 ω.1⟩, by
          constructor
          · have ⟨hdom, heq⟩ := allSobolevForm_toL2_mem_curvedDOp g k.1 ω.1
            refine mem_kerSub_iff.mpr ⟨hdom, CurvedL2Form.ext ?_⟩
            change (curvedDOp g.toRoughMetric k.1 ⟨⟨allSobolevFormToL2 ω.1⟩, hdom⟩).ofFlat = 0
            rw [heq, LinearMap.mem_ker.mp ω.2.1, map_zero]
          · rcases k with ⟨kv, hkv⟩
            cases kv with
            | zero =>
              have hdom : (⟨allSobolevFormToL2 ω.1⟩ : CurvedL2Form g.toRoughMetric 0) ∈
                  (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₀†.domain :=
                LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun x => by
                  rw [inner_zero_left]
                  change 0 = ⟪_, (0 : CurvedL2Form g.toRoughMetric 0)⟫
                  rw [inner_zero_right]⟩
              exact mem_kerSub_iff.mpr ⟨hdom, Subsingleton.elim (α := FlatZeroSpace) _ _⟩
            | succ k' =>
              obtain ⟨hdom, heq⟩ := curvedSmoothCodiffAll_L2 g k' ω.1
              refine mem_kerSub_iff.mpr ⟨hdom, CurvedL2Form.ext ?_⟩
              change ((curvedDOp g.toRoughMetric k')† ⟨⟨allSobolevFormToL2 ω.1⟩, hdom⟩).ofFlat = 0
              have h0 : curvedSmoothCodiffAll g k' ω.1 = 0 := LinearMap.mem_ker.mp ω.2.2
              rw [heq, h0, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (CurvedL2Form.ext (map_add _ _ _))
      map_smul' := fun r _ => Subtype.ext (CurvedL2Form.ext (map_smul _ r _)) }
  have hinj : Function.Injective toL2 := fun ω η h =>
    Subtype.ext (allSobolevFormToL2_injective (congrArg (fun x => x.1.ofFlat) h))
  have hsurj : Function.Surjective toL2 := fun h => by
    obtain ⟨ω, hω⟩ := curvedWeakHarmonic_lift g k h
    exact ⟨ω, Subtype.ext (CurvedL2Form.ext hω)⟩
  LinearEquiv.ofBijective toL2 ⟨hinj, hsurj⟩

/-- Every weak `L²_g`-harmonic `k`-form is represented by a classical `C^∞` periodic `k`-form. -/
theorem curvedWeakHarmonic_eq_smoothForm {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (h : (curvedSegment g.toRoughMetric k).harmonic) :
    ∃ φ : SmoothForm n k.1,
      ∀ (I : FormIdx n k.1) (ξ : Freq n),
        ((h.1.ofFlat.ofLp I).coeff ξ) =
          (((smoothPeriodicEquivAllSobolev n (φ I)).atLevel 0).coeff ξ) := by
  let ω := (curvedSmoothHarmonicEquivL2 g k).symm h
  refine ⟨fun I => (smoothPeriodicEquivAllSobolev n).symm (ω.1 I), fun I ξ => ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  have heq : allSobolevFormToL2 ω.1 = h.1.ofFlat :=
    congrArg (fun x => x.1.ofFlat) ((curvedSmoothHarmonicEquivL2 g k).apply_symm_apply h)
  have hξ := congrArg (fun u : L2Form n k.1 => (u.ofLp I).coeff ξ) heq
  exact hξ.symm

/-! ### Part 3: Smooth Green's operator, exact smooth Hodge decomposition, and de Rham -/

theorem curved_mixed_exists {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (f : CurvedL2Form g.toRoughMetric k.1) :
    ∃! sol : GraphSpace (curvedSegment g.toRoughMetric k).d₀ ×
        GraphSpace (curvedSegment g.toRoughMetric k).d₁ ×
        (curvedSegment g.toRoughMetric k).harmonic,
      (curvedSegment g.toRoughMetric k).IsMixedHodgeSolution f sol.1 sol.2.1 sol.2.2 := by
  obtain ⟨hc0, hc1⟩ := curvedSegment_closed_ranges g.toRoughMetric k
  obtain ⟨_, _, hwp⟩ := (curvedSegment g.toRoughMetric k).thm_mixed_hodge_well_posed hc0 hc1
  obtain ⟨sol, hsol, huniq⟩ := hwp f
  refine ⟨sol, hsol.1, fun sol' hsol' => ?_⟩
  have h := (curvedSegment g.toRoughMetric k).mixed_hodge_unique hsol' hsol.1
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

/-- Unique weak mixed Hodge–Laplace solution `(σ, u, p)` for a smooth form `ω`. -/
def curvedMixedSol {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (ω : AllSobolevForm n k.1) :
    GraphSpace (curvedSegment g.toRoughMetric k).d₀ ×
      GraphSpace (curvedSegment g.toRoughMetric k).d₁ ×
      (curvedSegment g.toRoughMetric k).harmonic :=
  (curved_mixed_exists g k ⟨allSobolevFormToL2 ω⟩).choose

theorem curvedMixedSol_spec {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (ω : AllSobolevForm n k.1) :
    (curvedSegment g.toRoughMetric k).IsMixedHodgeSolution ⟨allSobolevFormToL2 ω⟩
      (curvedMixedSol g k ω).1 (curvedMixedSol g k ω).2.1 (curvedMixedSol g k ω).2.2 :=
  (curved_mixed_exists g k ⟨allSobolevFormToL2 ω⟩).choose_spec.1

theorem curvedMixedSol_eq_of_sol {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (ω : AllSobolevForm n k.1)
    {sol : GraphSpace (curvedSegment g.toRoughMetric k).d₀ ×
      GraphSpace (curvedSegment g.toRoughMetric k).d₁ ×
      (curvedSegment g.toRoughMetric k).harmonic}
    (hsol : (curvedSegment g.toRoughMetric k).IsMixedHodgeSolution ⟨allSobolevFormToL2 ω⟩
      sol.1 sol.2.1 sol.2.2) :
    sol = curvedMixedSol g k ω :=
  (curved_mixed_exists g k ⟨allSobolevFormToL2 ω⟩).choose_spec.2 sol hsol

theorem curvedMixedSol_isApp {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (ω : AllSobolevForm n k.1) :
    IsCurvedLaplacianApp g.toRoughMetric k (curvedMixedSol g k ω).2.1.val
      (⟨allSobolevFormToL2 ω⟩ - (curvedMixedSol g k ω).2.2.1) := by
  have hsol := curvedMixedSol_spec g k ω
  obtain ⟨⟨hu0, hdu0⟩, ⟨hd1s, hd1s_eq⟩⟩ :=
    (curvedSegment g.toRoughMetric k).mixed_solution_components hsol
  have hd0_mem : (curvedSegment g.toRoughMetric k).d₀† ⟨_, hu0⟩ ∈
      (curvedSegment g.toRoughMetric k).d₀.domain := by
    rw [hdu0]; exact (curvedMixedSol g k ω).1.mem
  refine ⟨⟨(curvedMixedSol g k ω).2.1.mem, hu0⟩, hd1s, hd0_mem, ?_⟩
  have hsub : (curvedSegment g.toRoughMetric k).d₀ ⟨_, hd0_mem⟩ =
      (curvedMixedSol g k ω).1.apply := by
    congr 1; exact Subtype.ext hdu0
  have hsub1 : (curvedSegment g.toRoughMetric k).d₁†
      ⟨(curvedSegment g.toRoughMetric k).d₁ ⟨(curvedMixedSol g k ω).2.1.val,
        (curvedMixedSol g k ω).2.1.mem⟩, hd1s⟩ =
      (curvedSegment g.toRoughMetric k).d₁† ⟨(curvedMixedSol g k ω).2.1.apply, hd1s⟩ :=
    congrArg _ (Subtype.ext rfl)
  rw [hsub, hsub1, hd1s_eq]; abel

private theorem curvedMixedSol_add {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (ω η : AllSobolevForm n k.1) :
    ((curvedMixedSol g k ω).1 + (curvedMixedSol g k η).1,
      (curvedMixedSol g k ω).2.1 + (curvedMixedSol g k η).2.1,
      (curvedMixedSol g k ω).2.2 + (curvedMixedSol g k η).2.2) =
      curvedMixedSol g k (ω + η) := by
  have ha := curvedMixedSol_spec g k ω
  have hb := curvedMixedSol_spec g k η
  refine curvedMixedSol_eq_of_sol g k (ω + η)
    (sol := ((curvedMixedSol g k ω).1 + (curvedMixedSol g k η).1,
      (curvedMixedSol g k ω).2.1 + (curvedMixedSol g k η).2.1,
      (curvedMixedSol g k ω).2.2 + (curvedMixedSol g k η).2.2)) ?_
  refine ⟨fun τ => ?_, fun v => ?_, fun q => ?_⟩
  · have h1 := ha.1 τ; have h2 := hb.1 τ
    simp only [GraphSpace.val_add, inner_add_left]; linarith
  · have h1 := ha.2.1 v; have h2 := hb.2.1 v
    have hf : (⟨allSobolevFormToL2 (ω + η)⟩ : CurvedL2Form g.toRoughMetric k.1) =
        ⟨allSobolevFormToL2 ω⟩ + ⟨allSobolevFormToL2 η⟩ :=
      CurvedL2Form.ext (map_add allSobolevFormToL2 ω η)
    rw [hf]; simp only [GraphSpace.apply_add, Submodule.coe_add, inner_add_left]; linarith
  · have h1 := ha.2.2 q; have h2 := hb.2.2 q
    simp only [GraphSpace.val_add, inner_add_left]; linarith

private theorem curvedMixedSol_smul {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (r : ℝ) (ω : AllSobolevForm n k.1) :
    (r • (curvedMixedSol g k ω).1,
      r • (curvedMixedSol g k ω).2.1,
      r • (curvedMixedSol g k ω).2.2) =
      curvedMixedSol g k (r • ω) := by
  have ha := curvedMixedSol_spec g k ω
  refine curvedMixedSol_eq_of_sol g k (r • ω)
    (sol := (r • (curvedMixedSol g k ω).1,
      r • (curvedMixedSol g k ω).2.1,
      r • (curvedMixedSol g k ω).2.2)) ?_
  refine ⟨fun τ => ?_, fun v => ?_, fun q => ?_⟩
  · have h1 := congrArg (r * ·) (ha.1 τ)
    simp only [mul_sub, mul_zero] at h1
    simpa only [GraphSpace.val_smul, inner_smul_left, RCLike.conj_to_real] using h1
  · have h2 := congrArg (r * ·) (ha.2.1 v)
    simp only [mul_add] at h2
    have hf : (⟨allSobolevFormToL2 (r • ω)⟩ : CurvedL2Form g.toRoughMetric k.1) =
        r • ⟨allSobolevFormToL2 ω⟩ :=
      CurvedL2Form.ext (map_smul allSobolevFormToL2 r ω)
    rw [hf]
    simpa only [GraphSpace.apply_smul, Submodule.coe_smul, inner_smul_left,
      RCLike.conj_to_real] using h2
  · have h3 := congrArg (r * ·) (ha.2.2 q)
    simp only [mul_zero] at h3
    simpa only [GraphSpace.val_smul, inner_smul_left, RCLike.conj_to_real] using h3

/-- Smooth curved harmonic projection `AllSobolevForm n k →ₗ[ℝ] curvedSmoothHarmonic g k`. -/
def curvedSmoothHarmProj {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) :
    AllSobolevForm n k.1 →ₗ[ℝ] curvedSmoothHarmonic g k where
  toFun ω := (curvedSmoothHarmonicEquivL2 g k).symm (curvedMixedSol g k ω).2.2
  map_add' ω η := by
    apply (curvedSmoothHarmonicEquivL2 g k).injective
    rw [map_add, (curvedSmoothHarmonicEquivL2 g k).apply_symm_apply,
      (curvedSmoothHarmonicEquivL2 g k).apply_symm_apply,
      (curvedSmoothHarmonicEquivL2 g k).apply_symm_apply]
    exact (congrArg (fun x => x.2.2) (curvedMixedSol_add g k ω η)).symm
  map_smul' r ω := by
    apply (curvedSmoothHarmonicEquivL2 g k).injective
    rw [map_smul, RingHom.id_apply, (curvedSmoothHarmonicEquivL2 g k).apply_symm_apply,
      (curvedSmoothHarmonicEquivL2 g k).apply_symm_apply]
    exact (congrArg (fun x => x.2.2) (curvedMixedSol_smul g k r ω)).symm

theorem curvedSmoothHarmProj_L2 {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (ω : AllSobolevForm n k.1) :
    allSobolevFormToL2 (curvedSmoothHarmProj g k ω).1 = (curvedMixedSol g k ω).2.2.1.ofFlat := by
  exact congrArg (fun x => x.1.ofFlat)
    ((curvedSmoothHarmonicEquivL2 g k).apply_symm_apply (curvedMixedSol g k ω).2.2)

/-- Smooth lift of the mixed Hodge solution `u = G_g ω` using all-order Laplacian regularity. -/
theorem curvedGreen_lift_exists {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (ω : AllSobolevForm n k.1) :
    ∃ u : AllSobolevForm n k.1, allSobolevFormToL2 u = (curvedMixedSol g k ω).2.1.val.ofFlat := by
  let η : AllSobolevForm n k.1 := ω - (curvedSmoothHarmProj g k ω).1
  have hη_L2 : allSobolevFormToL2 η =
      (⟨allSobolevFormToL2 ω⟩ - (curvedMixedSol g k ω).2.2.1).ofFlat := by
    change allSobolevFormToL2 (ω - (curvedSmoothHarmProj g k ω).1) = _
    rw [map_sub, curvedSmoothHarmProj_L2]; rfl
  have hlift : ∀ m : ℕ, ∃ um : SobolevForm n k.1 (m : ℝ),
      flatFormEmbed n k.1 (Nat.cast_nonneg m) um = (curvedMixedSol g k ω).2.1.val.ofFlat :=
    fun m => by
      cases m with
      | zero =>
        refine ⟨sobolevFormCast (by norm_num) (curvedMixedSol g k ω).2.1.val.ofFlat, ?_⟩
        apply WithLp.ofLp_injective 2; funext I; ext ξ
        simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
      | succ r =>
        obtain ⟨_, _, hreg⟩ := curved_laplacian_regularity g k r
        let ηr : SobolevForm n k.1 (r : ℝ) := WithLp.toLp 2 fun I => (η I).atLevel (r : ℝ)
        have hηr_e : flatFormEmbed n k.1 (Nat.cast_nonneg r) ηr =
            (⟨allSobolevFormToL2 ω⟩ - (curvedMixedSol g k ω).2.2.1).ofFlat :=
          (allSobolevFormToL2_embed_nat η r).trans hη_L2
        obtain ⟨u2, hu2_e, _⟩ := hreg _ _ ηr (curvedMixedSol_isApp g k ω) hηr_e
        refine ⟨flatFormEmbed n k.1 (by push_cast; linarith :
          ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ)) u2, ?_⟩
        rw [flatFormEmbed_trans]; exact hu2_e
  choose f hf using hlift
  have hcompat : ∀ m : ℕ, flatFormEmbed n k.1 (Nat.cast_nonneg m) (f m) =
      flatFormEmbed n k.1 (Nat.cast_nonneg 0) (f 0) := fun m => (hf m).trans (hf 0).symm
  exact ⟨allSobolevFormOfNatLift f hcompat, (allSobolevFormOfNatLift_L2 f hcompat).trans (hf 0)⟩

/-- Smooth curved Green's operator `G_{g,k} : AllSobolevForm n k →ₗ[ℝ] AllSobolevForm n k`. -/
def curvedSmoothGreen {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) :
    AllSobolevForm n k.1 →ₗ[ℝ] AllSobolevForm n k.1 where
  toFun ω := (curvedGreen_lift_exists g k ω).choose
  map_add' ω η := by
    apply allSobolevFormToL2_injective
    rw [map_add, (curvedGreen_lift_exists g k (ω + η)).choose_spec,
      (curvedGreen_lift_exists g k ω).choose_spec,
      (curvedGreen_lift_exists g k η).choose_spec]
    exact congrArg (fun x => x.2.1.val.ofFlat) (curvedMixedSol_add g k ω η).symm
  map_smul' r ω := by
    apply allSobolevFormToL2_injective
    rw [map_smul, RingHom.id_apply, (curvedGreen_lift_exists g k (r • ω)).choose_spec,
      (curvedGreen_lift_exists g k ω).choose_spec]
    exact congrArg (fun x => x.2.1.val.ofFlat) (curvedMixedSol_smul g k r ω).symm

theorem curvedSmoothGreen_L2 {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (ω : AllSobolevForm n k.1) :
    allSobolevFormToL2 (curvedSmoothGreen g k ω) = (curvedMixedSol g k ω).2.1.val.ofFlat :=
  (curvedGreen_lift_exists g k ω).choose_spec

/-- Exact `d (d*_g (G_g ω))` summand in smooth curved Hodge decomposition (`0` at degree `0`). -/
def curvedSmoothDDstarGreen {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (ω : AllSobolevForm n k.1) : AllSobolevForm n k.1 :=
  match k with
  | ⟨0, _⟩ => 0
  | ⟨k' + 1, hk⟩ =>
    smoothD n k' (curvedSmoothCodiffAll g k' (curvedSmoothGreen g ⟨k' + 1, hk⟩ ω))

/-- **Exact smooth curved Hodge decomposition** in `AllSobolevForm n k.1`, with mutual
`L²_g`-orthogonality and uniqueness of the three summands. -/
theorem curvedSmoothHodge_decomp {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1))
    (ω : AllSobolevForm n k.1) :
    let h := (curvedSmoothHarmProj g k ω).1
    let a := curvedSmoothDDstarGreen g k ω
    let b := curvedSmoothCodiffAll g k.1 (smoothD n k.1 (curvedSmoothGreen g k ω))
    ω = h + a + b ∧
    ⟪(⟨allSobolevFormToL2 h⟩ : CurvedL2Form g.toRoughMetric k.1), ⟨allSobolevFormToL2 a⟩⟫ = 0 ∧
    ⟪(⟨allSobolevFormToL2 h⟩ : CurvedL2Form g.toRoughMetric k.1), ⟨allSobolevFormToL2 b⟩⟫ = 0 ∧
    ⟪(⟨allSobolevFormToL2 a⟩ : CurvedL2Form g.toRoughMetric k.1), ⟨allSobolevFormToL2 b⟩⟫ = 0 ∧
    (∀ (h' : curvedSmoothHarmonic g k) (α' : smoothDegPred n k)
      (β' : AllSobolevForm n (k.1 + 1)),
      ω = h'.1 + smoothDIn n k α' + curvedSmoothCodiffAll g k.1 β' →
        h'.1 = h ∧ smoothDIn n k α' = a ∧ curvedSmoothCodiffAll g k.1 β' = b) := by
  intro h a b
  have happ := curvedMixedSol_isApp g k ω
  rcases happ with ⟨⟨hu1, hu0⟩, hd1s, hd0, heq_L2⟩
  have hG_L2 := curvedSmoothGreen_L2 g k ω
  have hP_L2 := curvedSmoothHarmProj_L2 g k ω
  have hd_u_L2 : allSobolevFormToL2 (smoothD n k.1 (curvedSmoothGreen g k ω)) =
      ((curvedSegment g.toRoughMetric k).d₁ ⟨(curvedMixedSol g k ω).2.1.val, hu1⟩).ofFlat := by
    have ⟨hdom, heq⟩ := allSobolevForm_toL2_mem_curvedDOp g k.1 (curvedSmoothGreen g k ω)
    rw [← heq]
    exact congrArg (fun x => (curvedDOp g.toRoughMetric k.1 x).ofFlat)
      (Subtype.ext (CurvedL2Form.ext hG_L2))
  have hb_L2 : allSobolevFormToL2 b =
      ((curvedSegment g.toRoughMetric k).d₁†
        ⟨(curvedSegment g.toRoughMetric k).d₁ ⟨(curvedMixedSol g k ω).2.1.val, hu1⟩,
          hd1s⟩).ofFlat := by
    obtain ⟨hdom, heq⟩ :=
      curvedSmoothCodiffAll_L2 g k.1 (smoothD n k.1 (curvedSmoothGreen g k ω))
    rw [show b = curvedSmoothCodiffAll g k.1 (smoothD n k.1 (curvedSmoothGreen g k ω)) from rfl,
      ← heq]
    exact congrArg (fun x => ((curvedDOp g.toRoughMetric k.1)† x).ofFlat)
      (Subtype.ext (CurvedL2Form.ext hd_u_L2))
  have ha_L2 : (⟨allSobolevFormToL2 a⟩ : CurvedL2Form g.toRoughMetric k.1) =
      (curvedSegment g.toRoughMetric k).d₀ ⟨_, hd0⟩ := by
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero => exact CurvedL2Form.ext rfl
    | succ k' =>
      obtain ⟨hdom0, heq0⟩ := curvedSmoothCodiffAll_L2 g k' (curvedSmoothGreen g ⟨k' + 1, hkv⟩ ω)
      have hds_L2 : allSobolevFormToL2 (curvedSmoothCodiffAll g k'
            (curvedSmoothGreen g ⟨k' + 1, hkv⟩ ω)) =
          ((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀†
            ⟨(curvedMixedSol g ⟨k' + 1, hkv⟩ ω).2.1.val, hu0⟩).ofFlat := by
        rw [← heq0]
        exact congrArg (fun x => ((curvedDOp g.toRoughMetric k')† x).ofFlat)
          (Subtype.ext (CurvedL2Form.ext hG_L2))
      obtain ⟨hdom1, heq1⟩ := allSobolevForm_toL2_mem_curvedDOp g k'
        (curvedSmoothCodiffAll g k' (curvedSmoothGreen g ⟨k' + 1, hkv⟩ ω))
      apply CurvedL2Form.ext
      change allSobolevFormToL2 (smoothD n k' _) = _
      rw [← heq1]
      exact congrArg (fun x => (curvedDOp g.toRoughMetric k' x).ofFlat)
        (Subtype.ext (CurvedL2Form.ext hds_L2))
  have ha_mem_im0 : (⟨allSobolevFormToL2 a⟩ : CurvedL2Form g.toRoughMetric k.1) ∈
      (curvedSegment g.toRoughMetric k).im₀ :=
    mem_rangeSub_iff.mpr ⟨⟨_, hd0⟩, ha_L2.symm⟩
  have hb_mem_im1s : (⟨allSobolevFormToL2 b⟩ : CurvedL2Form g.toRoughMetric k.1) ∈
      (curvedSegment g.toRoughMetric k).im₁Star :=
    mem_rangeSub_iff.mpr ⟨⟨_, hd1s⟩, CurvedL2Form.ext hb_L2.symm⟩
  have hsum : ω = h + a + b := by
    apply allSobolevFormToL2_injective
    have h2 : (⟨allSobolevFormToL2 ω⟩ : CurvedL2Form g.toRoughMetric k.1) =
        (curvedMixedSol g k ω).2.2.1 +
        (curvedSegment g.toRoughMetric k).d₀ ⟨_, hd0⟩ +
        (curvedSegment g.toRoughMetric k).d₁† ⟨_, hd1s⟩ := by
      have := eq_add_of_sub_eq heq_L2
      rw [this]; abel
    have h2f := congrArg CurvedL2Form.ofFlat h2
    change allSobolevFormToL2 ω =
      (curvedMixedSol g k ω).2.2.1.ofFlat +
      ((curvedSegment g.toRoughMetric k).d₀ ⟨_, hd0⟩).ofFlat +
      ((curvedSegment g.toRoughMetric k).d₁† ⟨_, hd1s⟩).ofFlat at h2f
    have ha_L2f : allSobolevFormToL2 a =
        ((curvedSegment g.toRoughMetric k).d₀ ⟨_, hd0⟩).ofFlat :=
      congrArg CurvedL2Form.ofFlat ha_L2
    rw [map_add, map_add, hP_L2, ha_L2f, hb_L2]
    exact h2f
  have hh_orth : (⟨allSobolevFormToL2 h⟩ : CurvedL2Form g.toRoughMetric k.1) ∈
      ((curvedSegment g.toRoughMetric k).im₀ ⊔ (curvedSegment g.toRoughMetric k).im₁Star)ᗮ := by
    rw [← (curvedSegment g.toRoughMetric k).harmonic_eq_orthogonal]
    have : (⟨allSobolevFormToL2 h⟩ : CurvedL2Form g.toRoughMetric k.1) =
        (curvedMixedSol g k ω).2.2.1 := CurvedL2Form.ext hP_L2
    rw [this]; exact (curvedMixedSol g k ω).2.2.2
  have ho_ha : ⟪(⟨allSobolevFormToL2 h⟩ : CurvedL2Form g.toRoughMetric k.1),
      ⟨allSobolevFormToL2 a⟩⟫ = 0 := by
    rw [real_inner_comm]
    exact hh_orth ⟨allSobolevFormToL2 a⟩ (Submodule.mem_sup_left ha_mem_im0)
  have ho_hb : ⟪(⟨allSobolevFormToL2 h⟩ : CurvedL2Form g.toRoughMetric k.1),
      ⟨allSobolevFormToL2 b⟩⟫ = 0 := by
    rw [real_inner_comm]
    exact hh_orth ⟨allSobolevFormToL2 b⟩ (Submodule.mem_sup_right hb_mem_im1s)
  have ho_ab : ⟪(⟨allSobolevFormToL2 a⟩ : CurvedL2Form g.toRoughMetric k.1),
      ⟨allSobolevFormToL2 b⟩⟫ = 0 := by
    rcases mem_rangeSub_iff.mp ha_mem_im0 with ⟨x, hx⟩
    rcases mem_rangeSub_iff.mp hb_mem_im1s with ⟨y, hy⟩
    rw [← hx, ← hy]
    have hfa := LinearPMap.adjoint_isFormalAdjoint (curvedSegment g.toRoughMetric k).d₁_dense y
      ⟨(curvedSegment g.toRoughMetric k).d₀ x, ((curvedSegment g.toRoughMetric k).comp_zero x).1⟩
    rw [real_inner_comm, hfa, ((curvedSegment g.toRoughMetric k).comp_zero x).2, inner_zero_right]
  refine ⟨hsum, ho_ha, ho_hb, ho_ab, fun h' α' β' hdec => ?_⟩
  have ha'_mem : (⟨allSobolevFormToL2 (smoothDIn n k α')⟩ : CurvedL2Form g.toRoughMetric k.1) ∈
      (curvedSegment g.toRoughMetric k).im₀ := by
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero => exact mem_rangeSub_iff.mpr ⟨⟨0, trivial⟩, rfl⟩
    | succ k' =>
      have ⟨hd, heq⟩ := allSobolevForm_toL2_mem_curvedDOp g k' α'
      exact mem_rangeSub_iff.mpr ⟨⟨⟨allSobolevFormToL2 α'⟩, hd⟩, CurvedL2Form.ext heq⟩
  have hb'_mem : (⟨allSobolevFormToL2 (curvedSmoothCodiffAll g k.1 β')⟩ :
      CurvedL2Form g.toRoughMetric k.1) ∈ (curvedSegment g.toRoughMetric k).im₁Star := by
    obtain ⟨hd, heq⟩ := curvedSmoothCodiffAll_L2 g k.1 β'
    exact mem_rangeSub_iff.mpr ⟨⟨⟨allSobolevFormToL2 β'⟩, hd⟩, CurvedL2Form.ext heq⟩
  have hh'_mem : (⟨allSobolevFormToL2 h'.1⟩ : CurvedL2Form g.toRoughMetric k.1) ∈
      (curvedSegment g.toRoughMetric k).harmonic :=
    (curvedSmoothHarmonicEquivL2 g k h').2
  obtain ⟨hc0, hc1⟩ := curvedSegment_closed_ranges g.toRoughMetric k
  have huniq := ((curvedSegment g.toRoughMetric k).thm_closed_range_hodge hc0 hc1).2.2.1
    ⟨allSobolevFormToL2 ω⟩
  have h3 := huniq.choose_spec.2
  have horth_triple : ∀ (x : CurvedL2Form g.toRoughMetric k.1)
      (y : CurvedL2Form g.toRoughMetric k.1) (z : CurvedL2Form g.toRoughMetric k.1),
      x ∈ (curvedSegment g.toRoughMetric k).harmonic →
      y ∈ (curvedSegment g.toRoughMetric k).im₀ →
      z ∈ (curvedSegment g.toRoughMetric k).im₁Star →
      (⟨allSobolevFormToL2 ω⟩ : CurvedL2Form g.toRoughMetric k.1) = x + y + z →
      (x, y, z) = huniq.choose := fun x y z hx hy hz hxyz => by
    have hxo : x ∈ ((curvedSegment g.toRoughMetric k).im₀ ⊔
        (curvedSegment g.toRoughMetric k).im₁Star)ᗮ := by
      rw [← (curvedSegment g.toRoughMetric k).harmonic_eq_orthogonal]; exact hx
    have hxy : ⟪x, y⟫ = 0 := by rw [real_inner_comm]; exact hxo y (Submodule.mem_sup_left hy)
    have hxz : ⟪x, z⟫ = 0 := by rw [real_inner_comm]; exact hxo z (Submodule.mem_sup_right hz)
    have hyz : ⟪y, z⟫ = 0 := by
      rcases mem_rangeSub_iff.mp hy with ⟨u, rfl⟩
      rcases mem_rangeSub_iff.mp hz with ⟨v, rfl⟩
      have hfa := LinearPMap.adjoint_isFormalAdjoint (curvedSegment g.toRoughMetric k).d₁_dense v
        ⟨(curvedSegment g.toRoughMetric k).d₀ u,
          ((curvedSegment g.toRoughMetric k).comp_zero u).1⟩
      rw [real_inner_comm, hfa, ((curvedSegment g.toRoughMetric k).comp_zero u).2, inner_zero_right]
    have hpyth : ‖(⟨allSobolevFormToL2 ω⟩ : CurvedL2Form g.toRoughMetric k.1)‖ ^ 2 =
        ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [hxyz, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hxy, hxz, hyz]
      have h1 : ⟪y, x⟫ = 0 := by rw [real_inner_comm]; exact hxy
      have h2 : ⟪z, x⟫ = 0 := by rw [real_inner_comm]; exact hxz
      have h3 : ⟪z, y⟫ = 0 := by rw [real_inner_comm]; exact hyz
      linarith
    exact h3 (x, y, z) ⟨hx, hy, hz, hxy, hxz, hyz, hxyz, hpyth⟩
  have hdec_L2 : (⟨allSobolevFormToL2 ω⟩ : CurvedL2Form g.toRoughMetric k.1) =
      ⟨allSobolevFormToL2 h'.1⟩ + ⟨allSobolevFormToL2 (smoothDIn n k α')⟩ +
      ⟨allSobolevFormToL2 (curvedSmoothCodiffAll g k.1 β')⟩ :=
    CurvedL2Form.ext (by rw [hdec, map_add, map_add]; rfl)
  have hsum_L2 : (⟨allSobolevFormToL2 ω⟩ : CurvedL2Form g.toRoughMetric k.1) =
      ⟨allSobolevFormToL2 h⟩ + ⟨allSobolevFormToL2 a⟩ + ⟨allSobolevFormToL2 b⟩ :=
    CurvedL2Form.ext (by rw [hsum, map_add, map_add]; rfl)
  have heq_t := (horth_triple _ _ _ hh'_mem ha'_mem hb'_mem hdec_L2).trans
    (horth_triple _ _ _ (curvedSmoothHarmonicEquivL2 g k (curvedSmoothHarmProj g k ω)).2
      ha_mem_im0 hb_mem_im1s hsum_L2).symm
  exact ⟨allSobolevFormToL2_injective (congrArg (fun t => t.1.ofFlat) heq_t),
    allSobolevFormToL2_injective (congrArg (fun t => t.2.1.ofFlat) heq_t),
    allSobolevFormToL2_injective (congrArg (fun t => t.2.2.ofFlat) heq_t)⟩

/-- Canonical de Rham isomorphism `curvedSmoothHarmonic g k ≃ₗ[ℝ] SmoothDeRham n k`. -/
def curvedSmoothHarmonicEquivDeRham {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) :
    curvedSmoothHarmonic g k ≃ₗ[ℝ] SmoothDeRham n k :=
  let imD := (LinearMap.range (smoothDIn n k)).comap (LinearMap.ker (smoothD n k.1)).subtype
  let fwd : curvedSmoothHarmonic g k →ₗ[ℝ] SmoothDeRham n k :=
    { toFun := fun h => Submodule.Quotient.mk ⟨h.1, h.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bwdKer : LinearMap.ker (smoothD n k.1) →ₗ[ℝ] curvedSmoothHarmonic g k :=
    (curvedSmoothHarmProj g k).comp (LinearMap.ker (smoothD n k.1)).subtype
  have hvanish : imD ≤ LinearMap.ker bwdKer := fun ω hω => by
    rcases hω with ⟨β, hβ⟩
    refine LinearMap.mem_ker.mpr ?_
    apply (curvedSmoothHarmonicEquivL2 g k).injective
    have hP0 : (curvedSmoothHarmProj g k ω.1).1 = 0 := by
      have h1 := (curvedSmoothHodge_decomp g k ω.1).2.2.2.2 0 β 0
        (by simp [hβ])
      exact h1.1.symm
    exact Subtype.ext (CurvedL2Form.ext (by
      change allSobolevFormToL2 (curvedSmoothHarmProj g k ω.1).1 = 0
      rw [hP0, map_zero]))
  let bwd : SmoothDeRham n k →ₗ[ℝ] curvedSmoothHarmonic g k := Submodule.liftQ imD bwdKer hvanish
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun q => by
      obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk ⟨(curvedSmoothHarmProj g k ω.1).1, _⟩ =
        Submodule.Quotient.mk ω
      refine (Submodule.Quotient.eq imD).mpr ?_
      change (curvedSmoothHarmProj g k ω.1).1 - ω.1 ∈ LinearMap.range (smoothDIn n k)
      have hdec := curvedSmoothHodge_decomp g k ω.1
      have hω_cl : (⟨allSobolevFormToL2 ω.1⟩ : CurvedL2Form g.toRoughMetric k.1) ∈
          (curvedSegment g.toRoughMetric k).ker₁ := by
        have ⟨hdom, heq⟩ := allSobolevForm_toL2_mem_curvedDOp g k.1 ω.1
        exact mem_kerSub_iff.mpr ⟨hdom, CurvedL2Form.ext (by
          change (curvedDOp g.toRoughMetric k.1 ⟨⟨allSobolevFormToL2 ω.1⟩, hdom⟩).ofFlat = 0
          rw [heq, LinearMap.mem_ker.mp ω.2, map_zero])⟩
      have hb0 : curvedSmoothCodiffAll g k.1 (smoothD n k.1 (curvedSmoothGreen g k ω.1)) = 0 := by
        have h1 : (⟨allSobolevFormToL2 ω.1⟩ : CurvedL2Form g.toRoughMetric k.1) =
            ⟨allSobolevFormToL2 (curvedSmoothHarmProj g k ω.1).1⟩ +
            ⟨allSobolevFormToL2 (curvedSmoothDDstarGreen g k ω.1)⟩ +
            ⟨allSobolevFormToL2 (curvedSmoothCodiffAll g k.1
              (smoothD n k.1 (curvedSmoothGreen g k ω.1)))⟩ :=
          CurvedL2Form.ext (by
            change allSobolevFormToL2 ω.1 =
              allSobolevFormToL2 (curvedSmoothHarmProj g k ω.1).1 +
              allSobolevFormToL2 (curvedSmoothDDstarGreen g k ω.1) +
              allSobolevFormToL2 (curvedSmoothCodiffAll g k.1
                (smoothD n k.1 (curvedSmoothGreen g k ω.1)))
            rw [← map_add, ← map_add, ← hdec.1])
        have hh_k : (⟨allSobolevFormToL2 (curvedSmoothHarmProj g k ω.1).1⟩ :
            CurvedL2Form g.toRoughMetric k.1) ∈ (curvedSegment g.toRoughMetric k).ker₁ :=
          ((curvedSmoothHarmonicEquivL2 g k (curvedSmoothHarmProj g k ω.1)).2).1
        have ha_k : (⟨allSobolevFormToL2 (curvedSmoothDDstarGreen g k ω.1)⟩ :
            CurvedL2Form g.toRoughMetric k.1) ∈ (curvedSegment g.toRoughMetric k).ker₁ := by
          rcases k with ⟨kv, hkv⟩
          cases kv with
          | zero => exact zero_mem _
          | succ k' =>
            obtain ⟨hdom0, heq0⟩ :=
              curvedSmoothCodiffAll_L2 g k' (curvedSmoothGreen g ⟨k' + 1, hkv⟩ ω.1)
            have ⟨hdom1, heq1⟩ := allSobolevForm_toL2_mem_curvedDOp g k'
              (curvedSmoothCodiffAll g k' (curvedSmoothGreen g ⟨k' + 1, hkv⟩ ω.1))
            have hcz := (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).comp_zero
              ⟨⟨allSobolevFormToL2 (curvedSmoothCodiffAll g k'
                (curvedSmoothGreen g ⟨k' + 1, hkv⟩ ω.1))⟩, hdom1⟩
            refine mem_kerSub_iff.mpr ?_
            have heq_a : (⟨allSobolevFormToL2 (curvedSmoothDDstarGreen g ⟨k' + 1, hkv⟩ ω.1)⟩ :
                CurvedL2Form g.toRoughMetric (k' + 1)) =
                (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀ ⟨_, hdom1⟩ :=
              CurvedL2Form.ext heq1.symm
            rw [heq_a]; exact hcz
        have hb_k : (⟨allSobolevFormToL2 (curvedSmoothCodiffAll g k.1
              (smoothD n k.1 (curvedSmoothGreen g k ω.1)))⟩ :
            CurvedL2Form g.toRoughMetric k.1) ∈ (curvedSegment g.toRoughMetric k).ker₁ := by
          have : (⟨allSobolevFormToL2 (curvedSmoothCodiffAll g k.1
                (smoothD n k.1 (curvedSmoothGreen g k ω.1)))⟩ :
              CurvedL2Form g.toRoughMetric k.1) =
              ⟨allSobolevFormToL2 ω.1⟩ -
              ⟨allSobolevFormToL2 (curvedSmoothHarmProj g k ω.1).1⟩ -
              ⟨allSobolevFormToL2 (curvedSmoothDDstarGreen g k ω.1)⟩ := by
            rw [h1]; abel
          rw [this]; exact sub_mem (sub_mem hω_cl hh_k) ha_k
        have hb_orth : (⟨allSobolevFormToL2 (curvedSmoothCodiffAll g k.1
              (smoothD n k.1 (curvedSmoothGreen g k ω.1)))⟩ :
            CurvedL2Form g.toRoughMetric k.1) ∈ (curvedSegment g.toRoughMetric k).ker₁ᗮ := by
          obtain ⟨hds, heqs⟩ :=
            curvedSmoothCodiffAll_L2 g k.1 (smoothD n k.1 (curvedSmoothGreen g k ω.1))
          intro y hy
          rcases mem_kerSub_iff.mp hy with ⟨hyd, hy0⟩
          rw [real_inner_comm, show (⟨allSobolevFormToL2 _⟩ : CurvedL2Form g.toRoughMetric k.1) =
              (curvedSegment g.toRoughMetric k).d₁† ⟨_, hds⟩ from CurvedL2Form.ext heqs.symm,
            LinearPMap.adjoint_isFormalAdjoint (curvedSegment g.toRoughMetric k).d₁_dense
              ⟨_, hds⟩ ⟨y, hyd⟩, hy0, inner_zero_right]
        exact allSobolevFormToL2_injective (congrArg CurvedL2Form.ofFlat
          (inner_self_eq_zero.mp (hb_orth _ hb_k)))
      have hdiff : (curvedSmoothHarmProj g k ω.1).1 - ω.1 = -curvedSmoothDDstarGreen g k ω.1 := by
        have hd : ω.1 = (curvedSmoothHarmProj g k ω.1).1 + curvedSmoothDDstarGreen g k ω.1 := by
          simpa [hb0] using hdec.1
        nth_rw 2 [hd]; abel
      rw [hdiff]
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero => exact ⟨0, by simp [smoothDIn, curvedSmoothDDstarGreen]; rfl⟩
      | succ k' =>
        exact ⟨-curvedSmoothCodiffAll g k' (curvedSmoothGreen g ⟨k' + 1, hkv⟩ ω.1), by
          simp [smoothDIn, curvedSmoothDDstarGreen]⟩)
    (LinearMap.ext fun h => by
      have h1 := (curvedSmoothHodge_decomp g k h.1).2.2.2.2 h 0 0 (by simp)
      exact Subtype.ext h1.1.symm)

theorem finrank_curvedSmoothHarmonic {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) :
    Module.finrank ℝ (curvedSmoothHarmonic g k) = n.choose k.1 := by
  rw [(curvedSmoothHarmonicEquivL2 g k).finrank_eq, finrank_curvedHarmonic g.toRoughMetric k]

theorem euler_curvedSmoothComplex {n : ℕ} (g : SmoothMetric n) (hn : 1 ≤ n) :
    ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (curvedSmoothHarmonic g k) : ℤ) = 0 := by
  have h := euler_curvedComplex g.toRoughMetric hn
  convert h using 2 with k
  rw [finrank_curvedSmoothHarmonic, finrank_curvedHarmonic]

/-- Smooth curved Poincaré duality `H^k_g(C^∞) ≃ₗ[ℝ] H^{n-k}_g(C^∞)`. -/
def curvedSmoothHarmonicStar {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) :
    curvedSmoothHarmonic g k ≃ₗ[ℝ] curvedSmoothHarmonic g ⟨n - k.1, by omega⟩ :=
  (curvedSmoothHarmonicEquivL2 g k).trans
    ((curvedHarmonicStar g.toRoughMetric k).toLinearEquiv.trans
      (curvedSmoothHarmonicEquivL2 g ⟨n - k.1, by omega⟩).symm)

/-! ### Part 4: Theorem 3.4 Capstone -/

/-- **Theorem 3.4 (Tier C — Smooth `C^∞` Curved Hodge Theorem & All-Order Elliptic Regularity)**:
For every uniformly elliptic `ℤⁿ`-periodic smooth (`C^∞`) Riemannian metric `g`:
1. All-order first-order elliptic bootstrap (`H^m → H^{m+1}`) at every degree;
2. All-order second-order Laplacian elliptic regularity (`Δ_{g,k} ω = η ∈ H^m ⟹ ω ∈ H^{m+2}`)
   with explicit linear a priori estimate;
3. Every weak `L²_g`-harmonic `k`-form is automatically `C^∞`
   (`curvedSmoothHarmonic g k ≃ₗ[ℝ] (curvedSegment g.toRoughMetric k).harmonic` and classical
   `SmoothForm n k.1` representation);
4. Smooth curved Green's operator and exact unique `L²_g`-orthogonal smooth Hodge decomposition
   in `AllSobolevForm n k.1`;
5. Canonical de Rham isomorphism `curvedSmoothHarmonic g k ≃ₗ[ℝ] SmoothDeRham n k`,
   Betti numbers `dim = n.choose k`, vanishing Euler characteristic (`n ≥ 1`), and smooth
   curved Poincaré duality. -/
theorem thm_smooth_curved_hodge {n : ℕ} (g : SmoothMetric n) :
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ω : SobolevForm n 0 1) (dω : SobolevForm n 1 (m : ℝ)),
        flatD n 0 0 1 (by norm_num) ω = flatFormEmbed n 1 (Nat.cast_nonneg m) dω →
        ∃ ω' : SobolevForm n 0 ((m + 1 : ℕ) : ℝ),
          flatFormEmbed n 0 (by push_cast; linarith : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) ω' = ω ∧
          ‖ω'‖ ≤ C * (‖dω‖ + ‖ω‖)) ∧
    (∀ (k' m : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ω : SobolevForm n (k' + 1) 1) (dω : SobolevForm n (k' + 2) (m : ℝ))
        (dsω : SobolevForm n k' (m : ℝ)),
        flatD n (k' + 1) 0 1 (by norm_num) ω = flatFormEmbed n (k' + 2) (Nat.cast_nonneg m) dω →
        curvedSmoothCodiff0 g k' ω = flatFormEmbed n k' (Nat.cast_nonneg m) dsω →
        ∃ ω' : SobolevForm n (k' + 1) ((m + 1 : ℕ) : ℝ),
          flatFormEmbed n (k' + 1) (by push_cast; linarith : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) ω' = ω ∧
          ‖ω'‖ ≤ C * (‖dω‖ + ‖dsω‖ + ‖ω‖)) ∧
    (∀ (k : Fin (n + 1)),
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (ω η : CurvedL2Form g.toRoughMetric k.1) (ηm : SobolevForm n k.1 (m : ℝ)),
          IsCurvedLaplacianApp g.toRoughMetric k ω η →
          flatFormEmbed n k.1 (Nat.cast_nonneg m) ηm = η.ofFlat →
          ∃ ω' : SobolevForm n k.1 ((m + 2 : ℕ) : ℝ),
            flatFormEmbed n k.1 (Nat.cast_nonneg (m + 2)) ω' = ω.ofFlat ∧
            ‖ω'‖ ≤ C * (‖ηm‖ + ‖ω.ofFlat‖)) ∧
      Nonempty (curvedSmoothHarmonic g k ≃ₗ[ℝ] (curvedSegment g.toRoughMetric k).harmonic) ∧
      (∀ h : (curvedSegment g.toRoughMetric k).harmonic,
        ∃ φ : SmoothForm n k.1, ∀ (I : FormIdx n k.1) (ξ : Freq n),
          (h.1.ofFlat.ofLp I).coeff ξ =
            ((smoothPeriodicEquivAllSobolev n (φ I)).atLevel 0).coeff ξ) ∧
      (∀ ω : AllSobolevForm n k.1,
        let h := (curvedSmoothHarmProj g k ω).1
        let a := curvedSmoothDDstarGreen g k ω
        let b := curvedSmoothCodiffAll g k.1 (smoothD n k.1 (curvedSmoothGreen g k ω))
        ω = h + a + b ∧
        ⟪(⟨allSobolevFormToL2 h⟩ : CurvedL2Form g.toRoughMetric k.1), ⟨allSobolevFormToL2 a⟩⟫ = 0 ∧
        ⟪(⟨allSobolevFormToL2 h⟩ : CurvedL2Form g.toRoughMetric k.1), ⟨allSobolevFormToL2 b⟩⟫ = 0 ∧
        ⟪(⟨allSobolevFormToL2 a⟩ : CurvedL2Form g.toRoughMetric k.1), ⟨allSobolevFormToL2 b⟩⟫ = 0 ∧
        (∀ (h' : curvedSmoothHarmonic g k) (α' : smoothDegPred n k)
          (β' : AllSobolevForm n (k.1 + 1)),
          ω = h'.1 + smoothDIn n k α' + curvedSmoothCodiffAll g k.1 β' →
            h'.1 = h ∧ smoothDIn n k α' = a ∧ curvedSmoothCodiffAll g k.1 β' = b)) ∧
      Nonempty (curvedSmoothHarmonic g k ≃ₗ[ℝ] SmoothDeRham n k) ∧
      Module.finrank ℝ (curvedSmoothHarmonic g k) = n.choose k.1 ∧
      Nonempty (curvedSmoothHarmonic g k ≃ₗ[ℝ] curvedSmoothHarmonic g ⟨n - k.1, by omega⟩)) ∧
    (1 ≤ n → ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (curvedSmoothHarmonic g k) : ℤ) = 0) :=
  ⟨fun m => curved_firstOrder_bootstrap_zero g m,
    fun k' m => curved_firstOrder_bootstrap_succ (k' := k') g m,
    fun k => ⟨fun m => curved_laplacian_regularity g k m,
      ⟨curvedSmoothHarmonicEquivL2 g k⟩,
      fun h => curvedWeakHarmonic_eq_smoothForm g k h,
      fun ω => curvedSmoothHodge_decomp g k ω,
      ⟨curvedSmoothHarmonicEquivDeRham g k⟩,
      finrank_curvedSmoothHarmonic g k,
      ⟨curvedSmoothHarmonicStar g k⟩⟩,
    fun hn => euler_curvedSmoothComplex g hn⟩

end BotgeAnalysis2Lean.Curved
