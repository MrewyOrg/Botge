/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.EllipticInversion

/-!
# Elliptic Parametrix and A Priori Besov Estimate (Theorem 4.4 (1))

This module completes **Theorem 4.4 (1)** (`thm:book-elliptic-regularity`) of Analysis Book Three:

* Distributional operator linearity and regularity/order-invariance lemmas for `paraOp`
  (`paraOp_eq_of_val_toDist_eq`, `paraOp_eq_sum_of_val_toDist_eq`, `paraOp_add_eq`,
  `paraOp_smul_eq`, `paraOp_zero_eq`), together with shell-by-shell decomposition
  `paraOp_symComp_eq_mul_add_shells` of `T_{u #_r v}`.
* Explicit Neumann-series bucket recursion constructing a single parametrix symbol
  `ellipticParametrix hr ha : SymbolClass n (-m) (symResidReg r)` (and
  `ellipticParametrixOfLeOne` in `SymbolClass n (-m) r` when `0 < r ≤ 1`) such that **BOTH**
  `T_{b_r} ∘ T_a - I` and `T_a ∘ T_{b_r} - I` are bounded `B^s_{p, q} →L[ℂ] B^{s + r}_{p, q}`
  for all `s ∈ ℝ`, `1 ≤ p, q ≤ ∞` (`ellipticParametrixLeftRemCLM`,
  `ellipticParametrixRightRemCLM`).
* **Elliptic a priori Besov estimate** `elliptic_apriori_estimate` and regularity lifting
  `memBesov_of_paraOp_elliptic`:
  `‖u‖_{B^{s + m}_{p, q}} ≤ C (‖T_a u‖_{B^s_{p, q}} + ‖u‖_{B^{s + m - r}_{p, q}})`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Operator linearity, order casting, and shell decomposition of `a #_r b` -/

/-- Transport a symbol across an equality of symbol orders. -/
def symCastOrder {n : ℕ} {m₁ m₂ r : ℝ} (h : m₁ = m₂) (a : SymbolClass n m₁ r) :
    SymbolClass n m₂ r :=
  h ▸ a

theorem symCastOrder_val_toDist {n : ℕ} {m₁ m₂ r : ℝ} (h : m₁ = m₂)
    (a : SymbolClass n m₁ r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symCastOrder h a).val ξ).toDist = (a.val ξ).toDist := by
  subst h; rfl

theorem symCastReg_val_toDist {n : ℕ} {m r₁ r₂ : ℝ} (h : r₁ = r₂)
    (a : SymbolClass n m r₁) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symCastReg h a).val ξ).toDist = (a.val ξ).toDist := by
  subst h; rfl

theorem paraOp_symCastOrder {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (h : m₁ = m₂)
    (w : SymbolClass n m₁ r) (u : PeriodicDist n) :
    paraOp hr (symCastOrder h w) u = paraOp hr w u := by
  subst h; rfl

private theorem iteratedFDeriv_finset_sum_pt {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (S : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin n) → E) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin n))
    (hg : ∀ i ∈ S, ContDiffAt ℝ k (g i) ξ) :
    iteratedFDeriv ℝ k (fun y => ∑ i ∈ S, g i y) ξ =
      ∑ i ∈ S, iteratedFDeriv ℝ k (g i) ξ := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rcases k with _ | k'
    · ext; simp
    · change iteratedFDeriv ℝ (k' + 1) (fun _ : EuclideanSpace ℝ (Fin n) => (0 : E)) ξ = 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hgx := hg x (Finset.mem_insert_self x s)
    have hgs : ContDiffAt ℝ k (fun y => ∑ i ∈ s, g i y) ξ :=
      ContDiffAt.sum fun i hi => hg i (Finset.mem_insert_of_mem hi)
    change iteratedFDeriv ℝ k (g x + fun y => ∑ i ∈ s, g i y) ξ = _
    rw [iteratedFDeriv_add_apply hgx hgs, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

/-- Finite sum of symbols in `Γ^m_r(𝕋ⁿ)`. -/
def symFinsetSum {n : ℕ} {m r : ℝ} {ι : Type*} (S : Finset ι)
    (f : ι → SymbolClass n m r) : SymbolClass n m r where
  val := fun ξ => ∑ i ∈ S, (f i).val ξ
  smooth := ContDiffOn.sum fun i _ => (f i).smooth
  deriv_bound := fun k => by
    let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
    refine ⟨∑ i ∈ S, symbolSeminorm k (f i),
      Finset.sum_nonneg fun i _ => symbolSeminorm_nonneg k (f i), fun ξ hξ => ?_⟩
    have hcd : ∀ i ∈ S, ContDiffAt ℝ k (f i).val ξ := fun i _ =>
      ((f i).smooth.contDiffAt
        (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le (by simp)
    rw [iteratedFDeriv_finset_sum_pt S (fun i y => (f i).val y) k ξ hcd]
    calc (eucBracket ξ) ^ ((k : ℝ) - m) * ‖∑ i ∈ S, iteratedFDeriv ℝ k (f i).val ξ‖
        ≤ (eucBracket ξ) ^ ((k : ℝ) - m) * ∑ i ∈ S, ‖iteratedFDeriv ℝ k (f i).val ξ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg (eucBracket_pos ξ).le _)
      _ = ∑ i ∈ S, (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k (f i).val ξ‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ S, symbolSeminorm k (f i) :=
          Finset.sum_le_sum fun i _ => le_symbolSeminorm le_rfl (f i) hξ

theorem symFinsetSum_val_toDist {n : ℕ} {m r : ℝ} {ι : Type*} (S : Finset ι)
    (f : ι → SymbolClass n m r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symFinsetSum S f).val ξ).toDist = ∑ i ∈ S, ((f i).val ξ).toDist := by
  classical
  change (∑ i ∈ S, (f i).val ξ).toDist = _
  induction S using Finset.induction with
  | empty => rfl
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact congrArg (((f x).val ξ).toDist + ·) ih

/-- `paraOp` depends ONLY on the underlying distributions `(a.val ξ).toDist`, independently of
declared symbol order `m` and regularity `r > 0`. -/
theorem paraOp_eq_of_val_toDist_eq {n : ℕ} {m₁ m₂ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (a : SymbolClass n m₁ r₁) (b : SymbolClass n m₂ r₂)
    (hval : ∀ ξ : EuclideanSpace ℝ (Fin n), (a.val ξ).toDist = (b.val ξ).toDist)
    (u : PeriodicDist n) :
    paraOp hr₁ a u = paraOp hr₂ b u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp hr₁ a u) ξm =
    PeriodicDist.fourierCoeff n (paraOp hr₂ b u) ξm
  rw [fourierCoeff_paraOp, fourierCoeff_paraOp]
  unfold paraOpCoeff
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [fourierCoeff_paraBlockSmooth a hj2, fourierCoeff_paraBlockSmooth b hj2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hval ((2 * Real.pi) • freqToEuc k)]

/-- Finite-sum linearity of `paraOp` across symbols of arbitrary orders and regularities. -/
theorem paraOp_eq_sum_of_val_toDist_eq {n : ℕ} {m r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m r) {ι : Type*} (S : Finset ι)
    (m' r' : ι → ℝ) (hr' : ∀ i ∈ S, 0 < r' i) (b : ∀ i : ι, SymbolClass n (m' i) (r' i))
    (hval : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (a.val ξ).toDist = ∑ i ∈ S, ((b i).val ξ).toDist)
    (u : PeriodicDist n) :
    paraOp hr a u = ∑ i ∈ S.attach, paraOp (hr' i.1 i.2) (b i.1) u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  have hfc_sum : ∀ (F : Finset {i // i ∈ S}) (g : {i // i ∈ S} → PeriodicDist n),
      PeriodicDist.fourierCoeff n (∑ x ∈ F, g x) ξm =
        ∑ x ∈ F, PeriodicDist.fourierCoeff n (g x) ξm := fun F g => by
    classical
    induction F using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      change (PeriodicDist.fourierCoeff n 0) ξm = 0
      rw [map_zero]; rfl
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, map_add]
      exact congrArg (PeriodicDist.fourierCoeff n (g x) ξm + ·) ih
  change PeriodicDist.fourierCoeff n (paraOp hr a u) ξm =
    PeriodicDist.fourierCoeff n (∑ i ∈ S.attach, paraOp (hr' i.1 i.2) (b i.1) u) ξm
  rw [hfc_sum, fourierCoeff_paraOp]
  simp_rw [fourierCoeff_paraOp]
  unfold paraOpCoeff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [fourierCoeff_paraBlockSmooth a hj2]
  simp_rw [fourierCoeff_paraBlockSmooth _ hj2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]; congr 1
  have hlow_sum : ∀ (F : Finset ι) (g : ι → PeriodicDist n),
      (lpLowSmooth (j - 2) (∑ i ∈ F, g i)).fourierCoeff (ξm - k) =
        ∑ i ∈ F, (lpLowSmooth (j - 2) (g i)).fourierCoeff (ξm - k) := fun F g => by
    classical
    induction F using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, map_zero]
      unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
      rw [smoothPeriodic_onTorus_zero]; simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, map_add, SmoothPeriodic.fourierCoeff_add, ih]
  rw [← fourierCoeff_lpLowSmooth, hval ((2 * Real.pi) • freqToEuc k), hlow_sum]
  simp_rw [fourierCoeff_lpLowSmooth]
  exact (Finset.sum_attach S fun i => _).symm

theorem paraOp_add_eq {n : ℕ} {m r : ℝ} (hr : 0 < r) (a b : SymbolClass n m r)
    (u : PeriodicDist n) :
    paraOp hr (symAdd a b) u = paraOp hr a u + paraOp hr b u := by
  have h := paraOp_eq_sum_of_val_toDist_eq hr (symAdd a b) (Finset.univ : Finset (Fin 2))
    (fun _ => m) (fun _ => r) (fun _ _ => hr) (fun i => if i = 0 then a else b)
    (fun ξ => by rw [Fin.sum_univ_two]; rfl) u
  rw [h, Finset.sum_attach (Finset.univ : Finset (Fin 2))
    (fun i => paraOp hr (if i = 0 then a else b) u), Fin.sum_univ_two]
  simp

theorem paraOp_smul_eq {n : ℕ} {m r : ℝ} (hr : 0 < r) (c : ℂ) (a : SymbolClass n m r)
    (u : PeriodicDist n) :
    paraOp hr (symSmul c a) u = c • paraOp hr a u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp hr (symSmul c a) u) ξm =
    c * PeriodicDist.fourierCoeff n (paraOp hr a u) ξm
  rw [fourierCoeff_paraOp, fourierCoeff_paraOp]
  unfold paraOpCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [fourierCoeff_paraBlockSmooth (symSmul c a) hj2, fourierCoeff_paraBlockSmooth a hj2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsm : PeriodicDist.fourierCoeff n (((symSmul c a).val ((2 * Real.pi) • freqToEuc k)).toDist)
      (ξm - k) = c * PeriodicDist.fourierCoeff n ((a.val ((2 * Real.pi) • freqToEuc k)).toDist)
        (ξm - k) := by
    change PeriodicDist.fourierCoeff n (c • (a.val _).toDist) _ = _
    rw [map_smul]; rfl
  rw [hsm]; ring

theorem paraOp_zero_eq {n : ℕ} {m r : ℝ} (hr : 0 < r) (u : PeriodicDist n) :
    paraOp hr (symZero n m r) u = 0 := by
  have h : paraOp hr (symSmul (0 : ℂ) (symZero n m r)) u = paraOp hr (symZero n m r) u :=
    paraOp_eq_of_val_toDist_eq hr hr _ _ (fun ξ => by
      change (0 : ℂ) • (0 : PeriodicDist n) = 0; simp) u
  rw [← h, paraOp_smul_eq, zero_smul]

/-- Single homogeneity shell `d` (`(d : ℝ) < r`) of `a #_r b` in `Γ^{m₁ + m₂ - d}_{r - d}(𝕋ⁿ)`. -/
def symCompShell {n : ℕ} {m₁ m₂ r : ℝ} (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (d : ℕ) (hd : (d : ℝ) < r) : SymbolClass n (m₁ + m₂ - (d : ℝ)) (r - (d : ℝ)) :=
  let hpos : 0 < r - (d : ℝ) := sub_pos.mpr hd
  symFinsetSum (multiIndexShell n d).attach fun ⟨α, hα⟩ =>
    have hα_eq : Paradifferential.multiIndexAbs α = d := mem_multiIndexShell_iff.mp hα
    have hα_lp : LittlewoodPaley.multiIndexAbs α = d := hα_eq
    have hα_le : (LittlewoodPaley.multiIndexAbs α : ℝ) ≤ r := by rw [hα_lp]; exact hd.le
    let a1 : SymbolClass n (m₁ - (d : ℝ)) (r - (d : ℝ)) :=
      symSubNatReg d hd (symCastOrder (by rw [hα_eq]) (symDerivXi α a))
    let b1 : SymbolClass n m₂ (r - (d : ℝ)) :=
      symCastReg (by rw [hα_lp]) (symDerivX α hα_le b)
    let prod : SymbolClass n (m₁ + m₂ - (d : ℝ)) (r - (d : ℝ)) :=
      symCastOrder (by ring) (symMul hpos a1 b1)
    symSmul ((Complex.I ^ d * (multiIndexFact α : ℂ))⁻¹) prod

/-- Underlying distribution formula for `symCompShell`. -/
theorem symCompShell_val_toDist {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (d : ℕ) (hd : (d : ℝ) < r)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symCompShell a b d hd).val ξ).toDist =
      ∑ α ∈ multiIndexShell n d,
        if hα : (Paradifferential.multiIndexAbs α : ℝ) < r then
          (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
            continuousToDist n
              (metivierToContinuous n hr (partialDerivMulti α a.val ξ) *
                metivierToContinuous n (sub_pos.mpr hα)
                  (metivierDerivCLM n α hα.le (b.val ξ)))
        else 0 := by
  unfold symCompShell
  rw [symFinsetSum_val_toDist, ← Finset.sum_attach (multiIndexShell n d)]
  refine Finset.sum_congr rfl fun ⟨α, hα⟩ _ => ?_
  have hα_eq : Paradifferential.multiIndexAbs α = d := mem_multiIndexShell_iff.mp hα
  have hα_lt : (Paradifferential.multiIndexAbs α : ℝ) < r := by rw [hα_eq]; exact hd
  split_ifs with hcond
  swap
  · exact absurd hα_lt hcond
  change (Complex.I ^ d * (multiIndexFact α : ℂ))⁻¹ •
      ((symCastOrder _ (symMul (sub_pos.mpr hd) _ _)).val ξ).toDist = _
  rw [symCastOrder_val_toDist]
  change (Complex.I ^ d * (multiIndexFact α : ℂ))⁻¹ • continuousToDist n
      (metivierToContinuous n (sub_pos.mpr hd) _ *
        metivierToContinuous n (sub_pos.mpr hd) _) = _
  refine congrArg₂ (· • ·) (by rw [hα_eq]) (congrArg _ (congrArg₂ (· * ·) ?_ ?_))
  · apply continuousToDist_injective n
    refine (continuousToDist_metivierToContinuous (sub_pos.mpr hd) _).trans ?_
    refine Eq.trans ?_ (continuousToDist_metivierToContinuous hr _).symm
    change ((symCastOrder _ (symDerivXi α a)).val ξ).toDist = _
    rw [symCastOrder_val_toDist]; rfl
  · apply continuousToDist_injective n
    refine (continuousToDist_metivierToContinuous (sub_pos.mpr hd) _).trans ?_
    refine Eq.trans ?_ (continuousToDist_metivierToContinuous (sub_pos.mpr hcond) _).symm
    rw [symCastReg_val_toDist]; rfl

/-- Exact shell-by-shell decomposition of `a #_r b` into `a · b` plus shells `1 ≤ d < r`. -/
theorem symComp_val_toDist_eq_mul_add_shells {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symComp hr a b).val ξ).toDist =
      ((symMul hr a b).val ξ).toDist +
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach,
          ((symCompShell a b d.1 (by
            have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
            have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2
            exact Nat.lt_ceil.mp (by omega))).val ξ).toDist := by
  rw [symComp_val_toDist hr a b ξ]
  set N : ℕ := Nat.ceil r
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
  let f : MultiIndex n → PeriodicDist n := fun α =>
    if hα : (Paradifferential.multiIndexAbs α : ℝ) < r then
      (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
        continuousToDist n
          (metivierToContinuous n hr (partialDerivMulti α a.val ξ) *
            metivierToContinuous n (sub_pos.mpr hα)
              (metivierDerivCLM n α hα.le (b.val ξ)))
    else 0
  have hpart : multiIndexBall n N = (Finset.range N).biUnion (multiIndexShell n) := by
    ext α
    simp only [mem_multiIndexBall_iff, Finset.mem_biUnion, Finset.mem_range,
      mem_multiIndexShell_iff]
    exact ⟨fun h => ⟨Paradifferential.multiIndexAbs α, h, rfl⟩, fun ⟨d, hd, hEq⟩ => hEq ▸ hd⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (multiIndexShell n) := by
    intro d₁ _ d₂ _ hne
    change Disjoint (multiIndexShell n d₁) (multiIndexShell n d₂)
    rw [Finset.disjoint_left]
    intro α h1 h2
    exact hne ((mem_multiIndexShell_iff.mp h1).symm.trans (mem_multiIndexShell_iff.mp h2))
  have hsplit_range : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 (N - 1) := by simp
  change ∑ α ∈ multiIndexBall n N, f α = _
  rw [hpart, Finset.sum_biUnion hdisj, hsplit_range, Finset.sum_insert h0_not_mem]
  congr 1
  · have hsh0 : multiIndexShell n 0 = {(0 : MultiIndex n)} := by
      ext α; simp only [mem_multiIndexShell_iff, Finset.mem_singleton]
      constructor
      · intro h0; ext i
        have hi : α i ≤ ∑ j : Fin n, α j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        change α i = 0; change ∑ j : Fin n, α j = 0 at h0; omega
      · rintro rfl; change ∑ _ : Fin n, (0 : ℕ) = 0; simp
    rw [hsh0, Finset.sum_singleton]
    have h0_abs : Paradifferential.multiIndexAbs (0 : MultiIndex n) = 0 := by
      change ∑ _ : Fin n, (0 : ℕ) = 0; simp
    have h0_lt : (Paradifferential.multiIndexAbs (0 : MultiIndex n) : ℝ) < r := by
      rw [h0_abs]; simpa using hr
    dsimp only [f]
    simp only [h0_lt, ↓reduceDIte]
    have hfact0 : multiIndexFact (0 : MultiIndex n) = 1 := by
      unfold multiIndexFact; simp
    have hsc1 : (Complex.I ^ Paradifferential.multiIndexAbs (0 : MultiIndex n) *
        (multiIndexFact (0 : MultiIndex n) : ℂ))⁻¹ = 1 := by
      rw [h0_abs, hfact0]; simp
    rw [hsc1, one_smul]
    change continuousToDist n _ = continuousToDist n _
    congr 1; congr 1
    · congr 1
      unfold partialDerivMulti
      have hgen : ∀ (k : ℕ) (_ : k = 0) (v : Fin k → EuclideanSpace ℝ (Fin n)),
          iteratedFDeriv ℝ k a.val ξ v = a.val ξ := by
        rintro _ rfl v; exact iteratedFDeriv_zero_apply v
      exact hgen _ h0_abs _
    · apply continuousToDist_injective n
      refine (continuousToDist_metivierToContinuous (sub_pos.mpr h0_lt) _).trans ?_
      refine Eq.trans ?_ (continuousToDist_metivierToContinuous hr _).symm
      change PeriodicDist.distDeriv (0 : MultiIndex n) (b.val ξ).toDist = (b.val ξ).toDist
      apply (PeriodicDist.distFourierEquiv n).injective; ext k
      change PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv 0 (b.val ξ).toDist) k =
        PeriodicDist.fourierCoeff n (b.val ξ).toDist k
      rw [PeriodicDist.fourierCoeff_distDeriv]; simp [fourierDerivSymbol]
  · rw [← Finset.sum_attach (Finset.Icc 1 (N - 1))]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact (symCompShell_val_toDist hr a b d.1 _ ξ).symm

/-- Operator-level shell-by-shell decomposition of `T_{u #_r v}` on `𝒟'(𝕋ⁿ)`. -/
theorem paraOp_symComp_eq_mul_add_shells {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (u : PeriodicDist n) :
    paraOp (symResidReg_pos hr) (symComp hr a b) u =
      paraOp hr (symMul hr a b) u +
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach,
          paraOp (sub_pos.mpr (Nat.lt_ceil.mp (by
            have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
            have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2
            omega)))
            (symCompShell a b d.1 (Nat.lt_ceil.mp (by
              have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
              have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2
              omega))) u := by
  let S : Finset (Option {d : ℕ // d ∈ Finset.Icc 1 (Nat.ceil r - 1)}) :=
    insert none ((Finset.Icc 1 (Nat.ceil r - 1)).attach.image some)
  have hd_lt : ∀ d : {d : ℕ // d ∈ Finset.Icc 1 (Nat.ceil r - 1)}, (d.1 : ℝ) < r := fun d => by
    have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
    have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2
    exact Nat.lt_ceil.mp (by omega)
  let m' : Option {d : ℕ // d ∈ Finset.Icc 1 (Nat.ceil r - 1)} → ℝ := fun o =>
    match o with | none => m₁ + m₂ | some d => m₁ + m₂ - (d.1 : ℝ)
  let r' : Option {d : ℕ // d ∈ Finset.Icc 1 (Nat.ceil r - 1)} → ℝ := fun o =>
    match o with | none => r | some d => r - (d.1 : ℝ)
  have hr' : ∀ o ∈ S, 0 < r' o := fun o _ => by
    cases o with
    | none => exact hr
    | some d => exact sub_pos.mpr (hd_lt d)
  let sym : ∀ o, SymbolClass n (m' o) (r' o) := fun o =>
    match o with
    | none => symMul hr a b
    | some d => symCompShell a b d.1 (hd_lt d)
  have hval : ∀ ξ, ((symComp hr a b).val ξ).toDist = ∑ o ∈ S, ((sym o).val ξ).toDist := fun ξ => by
    rw [symComp_val_toDist_eq_mul_add_shells hr a b ξ]
    rw [Finset.sum_insert (by simp)]
    congr 1
    rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have hmain := paraOp_eq_sum_of_val_toDist_eq (symResidReg_pos hr) (symComp hr a b) S m' r' hr'
    sym hval u
  rw [hmain]
  have hsum_eq : ∑ o ∈ S.attach, paraOp (hr' o.1 o.2) (sym o.1) u =
      paraOp hr (symMul hr a b) u +
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach,
          paraOp (sub_pos.mpr (hd_lt d)) (symCompShell a b d.1 (hd_lt d)) u := by
    let g : Option {d : ℕ // d ∈ Finset.Icc 1 (Nat.ceil r - 1)} → PeriodicDist n := fun o =>
      match o with
      | none => paraOp hr (symMul hr a b) u
      | some d => paraOp (sub_pos.mpr (hd_lt d)) (symCompShell a b d.1 (hd_lt d)) u
    have hcongr : ∑ o ∈ S.attach, paraOp (hr' o.1 o.2) (sym o.1) u = ∑ o ∈ S.attach, g o.1 :=
      Finset.sum_congr rfl fun ⟨o, ho⟩ _ => by cases o <;> rfl
    rw [hcongr, Finset.sum_attach S g, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  exact hsum_eq

/-! ### 2. Bucket-of-orders Neumann recursion (Left and Right Parametrices) -/

private theorem besovNorm_sub_le_add {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (u v : PeriodicDist n) :
    besovNorm s p q (u - v) ≤ besovNorm s p q u + besovNorm s p q v := by
  rw [sub_eq_add_neg]
  exact (besovNorm_add_le s hp hq u (-v)).trans (by rw [besovNorm_neg])

/-- Helper: combine two `B^s → B^{s'}` bounds under addition/subtraction of distributions. -/
private theorem besovNorm_bound_add {n : ℕ} {s s' : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L₁ L₂ : PeriodicDist n → PeriodicDist n}
    (h₁ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ u, besovNorm s' p q (L₁ u) ≤ ENNReal.ofReal C₁ * besovNorm s p q u)
    (h₂ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ u, besovNorm s' p q (L₂ u) ≤ ENNReal.ofReal C₂ * besovNorm s p q u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      besovNorm s' p q (L₁ u + L₂ u) ≤ ENNReal.ofReal C * besovNorm s p q u := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂0, hC₂⟩ := h₂
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun u => ?_⟩
  refine (besovNorm_add_le s' hp hq (L₁ u) (L₂ u)).trans ?_
  calc besovNorm s' p q (L₁ u) + besovNorm s' p q (L₂ u)
      ≤ ENNReal.ofReal C₁ * besovNorm s p q u + ENNReal.ofReal C₂ * besovNorm s p q u :=
        add_le_add (hC₁ u) (hC₂ u)
    _ = ENNReal.ofReal (C₁ + C₂) * besovNorm s p q u := by
        rw [← add_mul, ← ENNReal.ofReal_add hC₁0 hC₂0]

/-- Helper: `paraOp` of an order-`m₀` symbol maps `B^s_{p, q} → B^{s - m₀}_{p, q}`. -/
private theorem exists_besovNorm_paraOp_le' {n : ℕ} {m₀ r₀ : ℝ} (hr₀ : 0 < r₀) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (w : SymbolClass n m₀ r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s - m₀) p q (paraOp hr₀ w u) ≤ ENNReal.ofReal C * besovNorm s p q u := by
  have hband_ne : besovBandedConst 2 (s - m₀) ≠ ∞ := by
    unfold besovBandedConst; exact ENNReal.ofReal_ne_top
  set C₀ : ℝ := lpUniformConst n * paraBlockConst n m₀ hr₀ * (2 : ℝ) ^ (2 * |m₀|) *
    symbolSeminorm (n + 2) w
  have hC₀ : 0 ≤ C₀ := by
    positivity [lpUniformConst_nonneg n, paraBlockConst_nonneg n m₀ hr₀,
      symbolSeminorm_nonneg (n + 2) w]
  refine ⟨C₀ * (besovBandedConst 2 (s - m₀)).toReal,
    mul_nonneg hC₀ ENNReal.toReal_nonneg, fun u => ?_⟩
  refine (besovNorm_paraOp_le hr₀ s hp hq w u).trans_eq ?_
  calc ENNReal.ofReal C₀ * besovBandedConst 2 (s - m₀) * besovNorm s p q u
      = ENNReal.ofReal C₀ * ENNReal.ofReal (besovBandedConst 2 (s - m₀)).toReal *
          besovNorm s p q u := by rw [ENNReal.ofReal_toReal hband_ne]
    _ = ENNReal.ofReal (C₀ * (besovBandedConst 2 (s - m₀)).toReal) * besovNorm s p q u := by
        rw [← ENNReal.ofReal_mul hC₀]

private theorem ceil_sub_nat {r : ℝ} (ν : ℕ) :
    Nat.ceil (r - (ν : ℝ)) = Nat.ceil r - ν := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    rcases le_or_gt (Nat.ceil r) ν with hle | hgt
    · have h0 : Nat.ceil r - ν = 0 := Nat.sub_eq_zero_of_le hle
      rw [h0, Nat.cast_zero]
      have : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
      have : (Nat.ceil r : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hle
      linarith
    · rw [Nat.cast_sub hgt.le]
      linarith [Nat.le_ceil r]
  · rw [Nat.sub_le_iff_le_add, Nat.ceil_le, Nat.cast_add]
    linarith [Nat.le_ceil (r - (ν : ℝ))]

/-- Bucket state at Neumann-series step `ν` (`1 ≤ ν ≤ K + 1`, where `K = ⌈r⌉ - 1`):
current parametrix `b ∈ Γ^{-m}_{symResidReg r}` plus unresolved lower-order error buckets
`err j ∈ Γ^{-j}_{r - j}` for `ν ≤ j ≤ K`. -/
structure ParametrixState (n : ℕ) (m r : ℝ) (ν : ℕ) where
  /-- Current parametrix symbol in `Γ^{-m}_{symResidReg r}(𝕋ⁿ)`. -/
  sym : SymbolClass n (-m) (symResidReg r)
  /-- Unresolved error symbol in bucket `j` (`ν ≤ j ≤ ⌈r⌉ - 1`) of order `-j` and regularity
  `r - j`. -/
  err : ∀ j : ℕ, ν ≤ j → j ≤ Nat.ceil r - 1 → SymbolClass n (-(j : ℝ)) (r - (j : ℝ))

/-- Positive bucket regularity `r - j > 0` for `j ≤ ⌈r⌉ - 1`. -/
theorem bucket_reg_pos {r : ℝ} (hr : 0 < r) {j : ℕ} (hj : j ≤ Nat.ceil r - 1) :
    0 < r - (j : ℝ) := by
  have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
  have hlt : (j : ℝ) < r := Nat.lt_ceil.mp (by omega)
  linarith

/-- Sum of unresolved bucket operators `∑_{j = ν}^{⌈r⌉ - 1} T_{err j} u`. -/
def bucketErrOp {n : ℕ} {m r : ℝ} (hr : 0 < r) {ν : ℕ}
    (st : ParametrixState n m r ν) (u : PeriodicDist n) : PeriodicDist n :=
  ∑ j ∈ (Finset.Icc ν (Nat.ceil r - 1)).attach,
    paraOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
      (st.err j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2) u

/-- Helper: restrict a symbol from `Γ^{o}_{r - ν}` to `Γ^{-m}_{symResidReg r}` when `o ≤ -m`. -/
def restrictToParametrixReg {n : ℕ} {m r o : ℝ} (hr : 0 < r) (ν : ℕ)
    (hν : ν ≤ Nat.ceil r - 1) (ho : o ≤ -m) (w : SymbolClass n o (r - (ν : ℝ))) :
    SymbolClass n (-m) (symResidReg r) := by
  set d : ℕ := (Nat.ceil r - 1) - ν
  have hreg_eq : r - (ν : ℝ) - (d : ℝ) = symResidReg r := by
    unfold symResidReg
    have hd : (d : ℝ) = ((Nat.ceil r - 1 : ℕ) : ℝ) - (ν : ℝ) := Nat.cast_sub hν
    linarith
  have hd_lt : (d : ℝ) < r - (ν : ℝ) := by linarith [symResidReg_pos hr]
  exact symWeakenOrder ho (symCastReg hreg_eq (symSubNatReg d hd_lt w))

private theorem restrictToParametrixReg_val_toDist {n : ℕ} {m r o : ℝ} (hr : 0 < r) (ν : ℕ)
    (hν : ν ≤ Nat.ceil r - 1) (ho : o ≤ -m) (w : SymbolClass n o (r - (ν : ℝ)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ((restrictToParametrixReg hr ν hν ho w).val ξ).toDist = (w.val ξ).toDist := by
  unfold restrictToParametrixReg
  change ((symCastReg _ (symSubNatReg _ _ w)).val ξ).toDist = _
  rw [symCastReg_val_toDist]; rfl

/-- Initial left state (`ν = 1`): `b = b^{(0)}|_{symResidReg r}` and `symCompShell b^{(0)} a`. -/
def leftInitState {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) : ParametrixState n m r 1 where
  sym :=
    have hK_lt : ((Nat.ceil r - 1 : ℕ) : ℝ) < r := by
      have hpos := symResidReg_pos hr; unfold symResidReg at hpos; linarith
    symSubNatReg (Nat.ceil r - 1) hK_lt (principalParametrix hr ha)
  err := fun j _ hj =>
    have hj_lt : (j : ℝ) < r := by linarith [bucket_reg_pos hr hj]
    symCastOrder (by ring) (symCompShell (principalParametrix hr ha) a j hj_lt)

/-- Step-0 left invariant: `T_{b^{(0)}} T_a - I - ∑_{j=1}^K T_{E^{(1)}_j} : B^s → B^{s + r}`. -/
private theorem leftInitState_rem_le {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s + r) p q
        (paraOp (symResidReg_pos hr) (leftInitState hr ha).sym (paraOp hr a u) - u -
          bucketErrOp hr (leftInitState hr ha) u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
  let b0 := principalParametrix hr ha
  let q0_raw : SymbolClass n 0 r :=
    symAdd (symCastOrder (by ring) (symMul hr b0 a)) (symSmul (-1) (symOne n r))
  have hq0_supp : ∀ ξ : EuclideanSpace ℝ (Fin n), 2 * R₀ ≤ ‖ξ‖ → q0_raw.val ξ = 0 := fun ξ hξ => by
    apply MetivierSpace.ext
    change ((symCastOrder _ (symMul hr b0 a)).val ξ).toDist +
        (-1 : ℂ) • (metivierOne n r).toDist = 0
    rw [symCastOrder_val_toDist]
    have h1 := principalParametrix_mul_eq_one hr ha hξ
    have h2 : ((symMul hr b0 a).val ξ).toDist = (metivierOne n r).toDist := by
      change (metivierMul n hr (b0.val ξ) (a.val ξ)).toDist = _
      rw [h1]
    rw [h2, neg_one_smul, add_neg_cancel]
  let q0 : SymbolClass n (-r) r := symOfCompactSupport q0_raw (by linarith [ha.2.1]) hq0_supp (-r)
  have hdecomp : ∀ u : PeriodicDist n,
      paraOp (symResidReg_pos hr) (leftInitState hr ha).sym (paraOp hr a u) - u -
        bucketErrOp hr (leftInitState hr ha) u =
      (paraOp hr b0 (paraOp hr a u) - paraOp (symResidReg_pos hr) (symComp hr b0 a) u) +
        (paraOp hr q0 u + (paraOp hr (symOne n r) u - u)) := fun u => by
    have hb0_eq : paraOp (symResidReg_pos hr) (leftInitState hr ha).sym (paraOp hr a u) =
        paraOp hr b0 (paraOp hr a u) :=
      paraOp_eq_of_val_toDist_eq (symResidReg_pos hr) hr _ _ (fun _ => rfl) _
    have hq0_eq : paraOp hr q0 u = paraOp hr (symMul hr b0 a) u - paraOp hr (symOne n r) u := by
      have h1 : paraOp hr q0 u = paraOp hr q0_raw u :=
        paraOp_eq_of_val_toDist_eq hr hr _ _ (fun _ => rfl) u
      rw [h1, paraOp_add_eq, paraOp_smul_eq, neg_one_smul, ← sub_eq_add_neg]
      congr 1
      exact paraOp_eq_of_val_toDist_eq hr hr _ _ (fun ξ => symCastOrder_val_toDist _ _ ξ) u
    have hcomp := paraOp_symComp_eq_mul_add_shells hr b0 a u
    have hbuck : bucketErrOp hr (leftInitState hr ha) u =
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach,
          paraOp (sub_pos.mpr (Nat.lt_ceil.mp (by
            have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
            have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2
            omega)))
            (symCompShell b0 a d.1 (Nat.lt_ceil.mp (by
              have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
              have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2
              omega))) u := by
      unfold bucketErrOp leftInitState
      refine Finset.sum_congr rfl fun j _ => ?_
      exact paraOp_eq_of_val_toDist_eq _ _ _ _ (fun ξ => symCastOrder_val_toDist _ _ ξ) u
    rw [hb0_eq, hq0_eq, hcomp, hbuck]; abel
  have h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      besovNorm (s + r) p q
        (paraOp hr b0 (paraOp hr a u) - paraOp (symResidReg_pos hr) (symComp hr b0 a) u) ≤
      ENNReal.ofReal C * besovNorm s p q u := by
    have h := exists_besovNorm_paraComp_sub_le hr s hp hq b0 a
    rwa [show s - (-m + m - r) = s + r by ring] at h
  have h2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      besovNorm (s + r) p q (paraOp hr q0 u) ≤ ENNReal.ofReal C * besovNorm s p q u := by
    have h := exists_besovNorm_paraOp_le' hr s hp hq q0
    rwa [show s - (-r) = s + r by ring] at h
  have h3 := besovNorm_paraOp_symOne_sub_id_le (n := n) hr s r hp hq
  obtain ⟨C, hC0, hC⟩ := besovNorm_bound_add hp hq h1 (besovNorm_bound_add hp hq h2 h3)
  exact ⟨C, hC0, fun u => by rw [hdecomp u]; exact hC u⟩

/-- Single left Neumann correction symbol `c_ν = -E_ν · b^{(0)}|_{r - ν} ∈ Γ^{-m - ν}_{r - ν}`. -/
def leftStepCorr {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1)
    (st : ParametrixState n m r ν) : SymbolClass n (-m - (ν : ℝ)) (r - (ν : ℝ)) :=
  let hrν : 0 < r - (ν : ℝ) := bucket_reg_pos hr hν
  let hν_lt : (ν : ℝ) < r := by linarith
  let b0ν : SymbolClass n (-m) (r - (ν : ℝ)) := symSubNatReg ν hν_lt (principalParametrix hr ha)
  let eν : SymbolClass n (-(ν : ℝ)) (r - (ν : ℝ)) := st.err ν le_rfl hν
  symSmul (-1) (symCastOrder (by ring) (symMul hrν eν b0ν))

/-- Generic left Neumann step (`ν → ν + 1`) parameterized by an abstract correction symbol `cν`. -/
def leftStepStateOf {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1) (st : ParametrixState n m r ν)
    (cν : SymbolClass n (-m - (ν : ℝ)) (r - (ν : ℝ))) : ParametrixState n m r (ν + 1) :=
  let hν_lt : (ν : ℝ) < r := by linarith [bucket_reg_pos hr hν]
  let aν : SymbolClass n m (r - (ν : ℝ)) := symSubNatReg ν hν_lt a
  let cν_res : SymbolClass n (-m) (symResidReg r) :=
    restrictToParametrixReg hr ν hν (by linarith [Nat.cast_nonneg (α := ℝ) ν]) cν
  { sym := symAdd st.sym cν_res
    err := fun j hj1 hj2 =>
      have hd_lt : ((j - ν : ℕ) : ℝ) < r - (ν : ℝ) := by
        have h1 : 0 < r - (j : ℝ) := bucket_reg_pos hr hj2
        have hsub : ((j - ν : ℕ) : ℝ) = (j : ℝ) - (ν : ℝ) := Nat.cast_sub (by omega)
        linarith
      have hreg_eq : r - (ν : ℝ) - ((j - ν : ℕ) : ℝ) = r - (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; ring
      have hord_eq : -m - (ν : ℝ) + m - ((j - ν : ℕ) : ℝ) = -(j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; ring
      let addTerm : SymbolClass n (-(j : ℝ)) (r - (j : ℝ)) :=
        symCastReg hreg_eq (symCastOrder hord_eq (symCompShell cν aν (j - ν) hd_lt))
      symAdd (st.err j (by omega) hj2) addTerm }

/-- Single left Neumann step (`ν → ν + 1`, for `1 ≤ ν ≤ ⌈r⌉ - 1`): eliminates bucket `ν`
using `c_ν = -E_ν · b^{(0)}|_{r - ν} ∈ Γ^{-m - ν}_{r - ν}` and pushes higher shells into
buckets `j ∈ {ν + 1, ..., ⌈r⌉ - 1}`. -/
def leftStepState {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1)
    (st : ParametrixState n m r ν) : ParametrixState n m r (ν + 1) :=
  leftStepStateOf hr a ν hν st (leftStepCorr hr ha ν hν st)

private theorem bucketErrOp_split_head {n : ℕ} {m r : ℝ} (hr : 0 < r) (ν : ℕ)
    (hν : ν ≤ Nat.ceil r - 1) (st : ParametrixState n m r ν) (u : PeriodicDist n) :
    bucketErrOp hr st u =
      paraOp (bucket_reg_pos hr hν) (st.err ν le_rfl hν) u +
        ∑ j ∈ (Finset.Icc (ν + 1) (Nat.ceil r - 1)).attach,
          paraOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
            (st.err j.1 (by have := (Finset.mem_Icc.mp j.2).1; omega)
              (Finset.mem_Icc.mp j.2).2) u := by
  unfold bucketErrOp
  have hIcc : Finset.Icc ν (Nat.ceil r - 1) =
      insert ν (Finset.Icc (ν + 1) (Nat.ceil r - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : ν ∉ Finset.Icc (ν + 1) (Nat.ceil r - 1) := by simp
  let g : ℕ → PeriodicDist n := fun j =>
    if h : ν ≤ j ∧ j ≤ Nat.ceil r - 1 then
      paraOp (bucket_reg_pos hr h.2) (st.err j h.1 h.2) u
    else 0
  have h1 : ∑ j ∈ (Finset.Icc ν (Nat.ceil r - 1)).attach,
      paraOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
        (st.err j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2) u =
      ∑ j ∈ Finset.Icc ν (Nat.ceil r - 1), g j := by
    rw [← Finset.sum_attach (Finset.Icc ν (Nat.ceil r - 1)) g]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := Finset.mem_Icc.mp j.2
    simp only [g, hj, and_self, ↓reduceDIte]
  have h2 : ∑ j ∈ (Finset.Icc (ν + 1) (Nat.ceil r - 1)).attach,
      paraOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
        (st.err j.1 (by have := (Finset.mem_Icc.mp j.2).1; omega)
          (Finset.mem_Icc.mp j.2).2) u =
      ∑ j ∈ Finset.Icc (ν + 1) (Nat.ceil r - 1), g j := by
    rw [← Finset.sum_attach (Finset.Icc (ν + 1) (Nat.ceil r - 1)) g]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := Finset.mem_Icc.mp j.2
    have hcond : ν ≤ j.1 ∧ j.1 ≤ Nat.ceil r - 1 := ⟨by have := hj.1; omega, hj.2⟩
    simp only [g, hcond, and_self, ↓reduceDIte]
  rw [h1, h2, hIcc, Finset.sum_insert hnot]
  congr 1
  have hcond0 : ν ≤ ν ∧ ν ≤ Nat.ceil r - 1 := ⟨le_rfl, hν⟩
  simp only [g, hcond0, and_self, ↓reduceDIte]

private theorem leftStepStateOf_decomp {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1) (st : ParametrixState n m r ν)
    (cν : SymbolClass n (-m - (ν : ℝ)) (r - (ν : ℝ)))
    (qν : SymbolClass n (-r) (r - (ν : ℝ)))
    (hqν : ∀ u : PeriodicDist n,
      paraOp (bucket_reg_pos hr hν) qν u =
        paraOp (bucket_reg_pos hr hν)
          (symMul (bucket_reg_pos hr hν) cν
            (symSubNatReg ν (by linarith [bucket_reg_pos hr hν]) a)) u +
          paraOp (bucket_reg_pos hr hν) (st.err ν le_rfl hν) u)
    (u : PeriodicDist n) :
    paraOp (symResidReg_pos hr) (leftStepStateOf hr a ν hν st cν).sym (paraOp hr a u) - u -
      bucketErrOp hr (leftStepStateOf hr a ν hν st cν) u =
    (paraOp (symResidReg_pos hr) st.sym (paraOp hr a u) - u - bucketErrOp hr st u) +
      ((paraOp (bucket_reg_pos hr hν) cν
          (paraOp (bucket_reg_pos hr hν)
            (symSubNatReg ν (by linarith [bucket_reg_pos hr hν]) a) u) -
        paraOp (symResidReg_pos (bucket_reg_pos hr hν))
          (symComp (bucket_reg_pos hr hν) cν
            (symSubNatReg ν (by linarith [bucket_reg_pos hr hν]) a)) u) +
        paraOp (bucket_reg_pos hr hν) qν u) := by
  set hrν : 0 < r - (ν : ℝ) := bucket_reg_pos hr hν
  set hν_lt : (ν : ℝ) < r := by linarith
  set aν : SymbolClass n m (r - (ν : ℝ)) := symSubNatReg ν hν_lt a
  have hsym_add :
      paraOp (symResidReg_pos hr) (leftStepStateOf hr a ν hν st cν).sym (paraOp hr a u) =
      paraOp (symResidReg_pos hr) st.sym (paraOp hr a u) + paraOp hrν cν (paraOp hrν aν u) := by
    have hadd : paraOp (symResidReg_pos hr) (leftStepStateOf hr a ν hν st cν).sym (paraOp hr a u) =
        paraOp (symResidReg_pos hr) st.sym (paraOp hr a u) +
          paraOp (symResidReg_pos hr)
            (restrictToParametrixReg (m := m) hr ν hν
              (by linarith [Nat.cast_nonneg (α := ℝ) ν]) cν)
            (paraOp hr a u) :=
      paraOp_add_eq (symResidReg_pos hr) st.sym _ (paraOp hr a u)
    rw [hadd]
    refine congrArg (paraOp (symResidReg_pos hr) st.sym (paraOp hr a u) + ·) ?_
    have ha_eq : paraOp hr a u = paraOp hrν aν u :=
      paraOp_eq_of_val_toDist_eq hr hrν a aν (fun _ => rfl) u
    rw [ha_eq]
    exact paraOp_eq_of_val_toDist_eq (symResidReg_pos hr) hrν
      (restrictToParametrixReg (m := m) hr ν hν (by linarith [Nat.cast_nonneg (α := ℝ) ν]) cν) cν
      (fun ξ => restrictToParametrixReg_val_toDist (m := m) hr ν hν _ cν ξ) (paraOp hrν aν u)
  have hcomp := paraOp_symComp_eq_mul_add_shells hrν cν aν u
  have hbuck_old := bucketErrOp_split_head hr ν hν st u
  have hbuck_new : bucketErrOp hr (leftStepStateOf hr a ν hν st cν) u =
      (∑ j ∈ (Finset.Icc (ν + 1) (Nat.ceil r - 1)).attach,
        paraOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
          (st.err j.1 (by have := (Finset.mem_Icc.mp j.2).1; omega)
            (Finset.mem_Icc.mp j.2).2) u) +
      ∑ d ∈ (Finset.Icc 1 (Nat.ceil (r - (ν : ℝ)) - 1)).attach,
        paraOp (sub_pos.mpr (Nat.lt_ceil.mp (by
          have h1 : 1 ≤ Nat.ceil (r - (ν : ℝ)) :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hrν).ne'
          have hle : d.1 ≤ Nat.ceil (r - (ν : ℝ)) - 1 := (Finset.mem_Icc.mp d.2).2
          omega)))
          (symCompShell cν aν d.1 (Nat.lt_ceil.mp (by
            have h1 : 1 ≤ Nat.ceil (r - (ν : ℝ)) :=
              Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hrν).ne'
            have hle : d.1 ≤ Nat.ceil (r - (ν : ℝ)) - 1 := (Finset.mem_Icc.mp d.2).2
            omega))) u := by
    unfold bucketErrOp leftStepStateOf
    simp_rw [paraOp_add_eq]
    rw [Finset.sum_add_distrib]
    refine congrArg (_ + ·) ?_
    have hceil_eq : Nat.ceil (r - (ν : ℝ)) - 1 = (Nat.ceil r - 1) - ν := by
      rw [ceil_sub_nat]; omega
    refine Finset.sum_bij (fun j _ => ⟨j.1 - ν, by
        have hj := Finset.mem_Icc.mp j.2
        rw [Finset.mem_Icc, hceil_eq]; omega⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun j₁ _ j₂ _ hEq => by
        have h1 := (Finset.mem_Icc.mp j₁.2).1
        have h2 := (Finset.mem_Icc.mp j₂.2).1
        have hval : j₁.1 - ν = j₂.1 - ν := congrArg Subtype.val hEq
        exact Subtype.ext (by omega))
      (fun d _ => ⟨⟨ν + d.1, by
          have hd1 := (Finset.mem_Icc.mp d.2).1
          have hd2 := (Finset.mem_Icc.mp d.2).2
          rw [Finset.mem_Icc]; omega⟩, Finset.mem_attach _ _,
        Subtype.ext (by simp)⟩)
      (fun j _ => paraOp_eq_of_val_toDist_eq _ _ _ _ (fun ξ => by
        rw [symCastReg_val_toDist, symCastOrder_val_toDist]) u)
  rw [hsym_add, hqν u, hcomp, hbuck_old, hbuck_new]; abel

/-- Left Neumann step preserves the `B^s → B^{s + r}` remainder bound. -/
private theorem leftStepState_rem_le {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1)
    (st : ParametrixState n m r ν)
    (hprev : ∀ (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
        besovNorm (s + r) p q
          (paraOp (symResidReg_pos hr) st.sym (paraOp hr a u) - u - bucketErrOp hr st u) ≤
          ENNReal.ofReal C * besovNorm s p q u)
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s + r) p q
        (paraOp (symResidReg_pos hr) (leftStepState hr ha ν hν st).sym (paraOp hr a u) - u -
          bucketErrOp hr (leftStepState hr ha ν hν st) u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
  have hrν : 0 < r - (ν : ℝ) := bucket_reg_pos hr hν
  have hν_lt : (ν : ℝ) < r := by linarith
  let aν : SymbolClass n m (r - (ν : ℝ)) := symSubNatReg ν hν_lt a
  let b0ν : SymbolClass n (-m) (r - (ν : ℝ)) := symSubNatReg ν hν_lt (principalParametrix hr ha)
  let eν : SymbolClass n (-(ν : ℝ)) (r - (ν : ℝ)) := st.err ν le_rfl hν
  let cν : SymbolClass n (-m - (ν : ℝ)) (r - (ν : ℝ)) := leftStepCorr hr ha ν hν st
  let prodν : SymbolClass n (-(ν : ℝ)) (r - (ν : ℝ)) :=
    symCastOrder (by ring) (symMul hrν cν aν)
  let qν_raw : SymbolClass n (-(ν : ℝ)) (r - (ν : ℝ)) := symAdd prodν eν
  have hqν_supp : ∀ ξ : EuclideanSpace ℝ (Fin n), 2 * R₀ ≤ ‖ξ‖ → qν_raw.val ξ = 0 := fun ξ hξ => by
    apply MetivierSpace.ext
    change (prodν.val ξ).toDist + (eν.val ξ).toDist = 0
    have hprod_eq : (prodν.val ξ).toDist = ((symMul hrν cν aν).val ξ).toDist :=
      symCastOrder_val_toDist _ _ ξ
    rw [hprod_eq]
    have hba1 : metivierMul n hrν (b0ν.val ξ) (aν.val ξ) = metivierOne n (r - (ν : ℝ)) := by
      apply MetivierSpace.ext
      change continuousToDist n (metivierToContinuous n hrν (b0ν.val ξ) *
        metivierToContinuous n hrν (aν.val ξ)) = (metivierOne n (r - (ν : ℝ))).toDist
      have hba_r := principalParametrix_mul_eq_one hr ha hξ
      have hC1 : metivierToContinuous n hrν (b0ν.val ξ) =
          metivierToContinuous n hr ((principalParametrix hr ha).val ξ) :=
        continuousToDist_injective n
          ((continuousToDist_metivierToContinuous hrν _).trans
            (continuousToDist_metivierToContinuous hr _).symm)
      have hC2 : metivierToContinuous n hrν (aν.val ξ) = metivierToContinuous n hr (a.val ξ) :=
        continuousToDist_injective n
          ((continuousToDist_metivierToContinuous hrν _).trans
            (continuousToDist_metivierToContinuous hr _).symm)
      rw [hC1, hC2]
      exact congrArg MetivierSpace.toDist hba_r
    have hc_val : cν.val ξ = (-1 : ℂ) • metivierMul n hrν (eν.val ξ) (b0ν.val ξ) := by
      dsimp only [cν, leftStepCorr]
      apply MetivierSpace.ext
      change (-1 : ℂ) • ((symCastOrder _ (symMul hrν eν b0ν)).val ξ).toDist = _
      rw [symCastOrder_val_toDist]; rfl
    have hmul : metivierMul n hrν (cν.val ξ) (aν.val ξ) = - (eν.val ξ) := by
      rw [hc_val, map_smul, FunLike.coe_smul, Pi.smul_apply, metivierMul_assoc hrν, hba1,
        metivierMul_one_right hrν, neg_one_smul]
    change (metivierMul n hrν (cν.val ξ) (aν.val ξ)).toDist + (eν.val ξ).toDist = 0
    rw [hmul]; exact neg_add_cancel _
  let qν : SymbolClass n (-r) (r - (ν : ℝ)) :=
    symOfCompactSupport qν_raw (by linarith [ha.2.1]) hqν_supp (-r)
  have hqν_eq : ∀ u : PeriodicDist n,
      paraOp hrν qν u = paraOp hrν (symMul hrν cν aν) u + paraOp hrν eν u := fun u => by
    have h1 : paraOp hrν qν u = paraOp hrν qν_raw u :=
      paraOp_eq_of_val_toDist_eq hrν hrν qν qν_raw (fun _ => rfl) u
    have h2 : paraOp hrν qν_raw u = paraOp hrν prodν u + paraOp hrν eν u :=
      paraOp_add_eq hrν prodν eν u
    have h3 : paraOp hrν prodν u = paraOp hrν (symMul hrν cν aν) u :=
      paraOp_symCastOrder hrν _ (symMul hrν cν aν) u
    rw [h1, h2, h3]
  have hdecomp : ∀ u : PeriodicDist n,
      paraOp (symResidReg_pos hr) (leftStepState hr ha ν hν st).sym (paraOp hr a u) - u -
        bucketErrOp hr (leftStepState hr ha ν hν st) u =
      (paraOp (symResidReg_pos hr) st.sym (paraOp hr a u) - u - bucketErrOp hr st u) +
        ((paraOp hrν cν (paraOp hrν aν u) - paraOp (symResidReg_pos hrν) (symComp hrν cν aν) u) +
          paraOp hrν qν u) :=
    fun u => leftStepStateOf_decomp hr a ν hν st cν qν hqν_eq u
  have h1 := hprev s hp hq
  have h2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      besovNorm (s + r) p q
        (paraOp hrν cν (paraOp hrν aν u) - paraOp (symResidReg_pos hrν) (symComp hrν cν aν) u) ≤
      ENNReal.ofReal C * besovNorm s p q u := by
    have h := exists_besovNorm_paraComp_sub_le hrν s hp hq cν aν
    rwa [show s - (-m - (ν : ℝ) + m - (r - (ν : ℝ))) = s + r by ring] at h
  have h3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      besovNorm (s + r) p q (paraOp hrν qν u) ≤ ENNReal.ofReal C * besovNorm s p q u := by
    have h := exists_besovNorm_paraOp_le' hrν s hp hq qν
    rwa [show s - (-r) = s + r by ring] at h
  obtain ⟨C, hC0, hC⟩ := besovNorm_bound_add hp hq h1 (besovNorm_bound_add hp hq h2 h3)
  exact ⟨C, hC0, fun u => by rw [hdecomp u]; exact hC u⟩

/-- Recursive left Neumann loop for `k` steps starting from `ν = 1`. -/
def leftLoop {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) :
    ∀ (k : ℕ), k ≤ Nat.ceil r - 1 → ParametrixState n m r (k + 1)
  | 0, _ => leftInitState hr ha
  | k + 1, hk => leftStepState hr ha (k + 1) hk (leftLoop hr ha k (by omega))

private theorem leftLoop_rem_le {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) :
    ∀ (k : ℕ) (hk : k ≤ Nat.ceil r - 1) (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
        besovNorm (s + r) p q
          (paraOp (symResidReg_pos hr) (leftLoop hr ha k hk).sym (paraOp hr a u) - u -
            bucketErrOp hr (leftLoop hr ha k hk) u) ≤
          ENNReal.ofReal C * besovNorm s p q u
  | 0, _, s, _, _, hp, hq => leftInitState_rem_le hr ha s hp hq
  | k + 1, hk, s, _, _, hp, hq =>
      leftStepState_rem_le hr ha (k + 1) hk (leftLoop hr ha k (by omega))
        (fun s' _ _ hp' hq' => leftLoop_rem_le hr ha k (by omega) s' hp' hq') s hp hq

/-- **Explicit elliptic parametrix symbol** `b_r ∈ Γ^{-m}_{symResidReg r}(𝕋ⁿ)` constructed via
the finite Neumann-series bucket recursion (`⌈r⌉` stages). -/
def ellipticParametrix {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) : SymbolClass n (-m) (symResidReg r) :=
  (leftLoop hr ha (Nat.ceil r - 1) le_rfl).sym

/-- When `0 < r ≤ 1`, `symResidReg r = r`, so `ellipticParametrixOfLeOne` lives directly in
`Γ^{-m}_r(𝕋ⁿ)`. -/
def ellipticParametrixOfLeOne {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀) : SymbolClass n (-m) r :=
  symCastReg (by
    unfold symResidReg
    have hceil1 : Nat.ceil r = 1 :=
      le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hr1))
        (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne')
    rw [hceil1]; simp) (ellipticParametrix hr ha)

/-- **Left parametrix remainder bound:**
`T_{b_r} ∘ T_a - I : B^s_{p, q}(𝕋ⁿ) → B^{s + r}_{p, q}(𝕋ⁿ)` for all `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`. -/
theorem ellipticParametrix_left_remainder_le {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s + r) p q
        (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u) - u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
  obtain ⟨C, hC0, hC⟩ := leftLoop_rem_le hr ha (Nat.ceil r - 1) le_rfl s hp hq
  refine ⟨C, hC0, fun u => ?_⟩
  have hemp : bucketErrOp hr (leftLoop hr ha (Nat.ceil r - 1) le_rfl) u = 0 := by
    unfold bucketErrOp
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := Finset.mem_Icc.mp j.2
    omega
  have h := hC u
  rwa [hemp, sub_zero] at h

/-! ### 3. Mirror right parametrix recursion and two-sided remainder bound for `b_r` -/

/-- Initial right state (`ν = 1`): `b = b^{(0)}|_{symResidReg r}`,
`err j = symCompShell a b^{(0)} j`. -/
private def rightInitState {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) : ParametrixState n m r 1 where
  sym :=
    have hK_lt : ((Nat.ceil r - 1 : ℕ) : ℝ) < r := by
      have hpos := symResidReg_pos hr; unfold symResidReg at hpos; linarith
    symSubNatReg (Nat.ceil r - 1) hK_lt (principalParametrix hr ha)
  err := fun j _ hj =>
    have hj_lt : (j : ℝ) < r := by linarith [bucket_reg_pos hr hj]
    symCastOrder (by ring) (symCompShell a (principalParametrix hr ha) j hj_lt)

private theorem rightInitState_rem_le {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s + r) p q
        (paraOp hr a (paraOp (symResidReg_pos hr) (rightInitState hr ha).sym u) - u -
          bucketErrOp hr (rightInitState hr ha) u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
  let b0 := principalParametrix hr ha
  let q0_raw : SymbolClass n 0 r :=
    symAdd (symCastOrder (by ring) (symMul hr a b0)) (symSmul (-1) (symOne n r))
  have hq0_supp : ∀ ξ : EuclideanSpace ℝ (Fin n), 2 * R₀ ≤ ‖ξ‖ → q0_raw.val ξ = 0 := fun ξ hξ => by
    apply MetivierSpace.ext
    change ((symCastOrder _ (symMul hr a b0)).val ξ).toDist +
        (-1 : ℂ) • (metivierOne n r).toDist = 0
    rw [symCastOrder_val_toDist]
    have h1 := principalParametrix_mul_eq_one hr ha hξ
    rw [metivierMul_comm hr] at h1
    have h2 : ((symMul hr a b0).val ξ).toDist = (metivierOne n r).toDist := by
      change (metivierMul n hr (a.val ξ) (b0.val ξ)).toDist = _
      rw [h1]
    rw [h2, neg_one_smul, add_neg_cancel]
  let q0 : SymbolClass n (-r) r := symOfCompactSupport q0_raw (by linarith [ha.2.1]) hq0_supp (-r)
  have hdecomp : ∀ u : PeriodicDist n,
      paraOp hr a (paraOp (symResidReg_pos hr) (rightInitState hr ha).sym u) - u -
        bucketErrOp hr (rightInitState hr ha) u =
      (paraOp hr a (paraOp hr b0 u) - paraOp (symResidReg_pos hr) (symComp hr a b0) u) +
        (paraOp hr q0 u + (paraOp hr (symOne n r) u - u)) := fun u => by
    have hb0_eq : paraOp (symResidReg_pos hr) (rightInitState hr ha).sym u = paraOp hr b0 u :=
      paraOp_eq_of_val_toDist_eq (symResidReg_pos hr) hr _ _ (fun _ => rfl) u
    have hq0_eq : paraOp hr q0 u = paraOp hr (symMul hr a b0) u - paraOp hr (symOne n r) u := by
      have h1 : paraOp hr q0 u = paraOp hr q0_raw u :=
        paraOp_eq_of_val_toDist_eq hr hr _ _ (fun _ => rfl) u
      rw [h1, paraOp_add_eq, paraOp_smul_eq, neg_one_smul, ← sub_eq_add_neg]
      congr 1
      exact paraOp_eq_of_val_toDist_eq hr hr _ _ (fun ξ => symCastOrder_val_toDist _ _ ξ) u
    have hcomp := paraOp_symComp_eq_mul_add_shells hr a b0 u
    have hbuck : bucketErrOp hr (rightInitState hr ha) u =
        ∑ d ∈ (Finset.Icc 1 (Nat.ceil r - 1)).attach,
          paraOp (sub_pos.mpr (Nat.lt_ceil.mp (by
            have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
            have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2
            omega)))
            (symCompShell a b0 d.1 (Nat.lt_ceil.mp (by
              have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
              have hle : d.1 ≤ Nat.ceil r - 1 := (Finset.mem_Icc.mp d.2).2
              omega))) u := by
      unfold bucketErrOp rightInitState
      refine Finset.sum_congr rfl fun j _ => ?_
      exact paraOp_eq_of_val_toDist_eq _ _ _ _ (fun ξ => symCastOrder_val_toDist _ _ ξ) u
    rw [hb0_eq, hq0_eq, hcomp, hbuck]; abel
  have h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      besovNorm (s + r) p q
        (paraOp hr a (paraOp hr b0 u) - paraOp (symResidReg_pos hr) (symComp hr a b0) u) ≤
      ENNReal.ofReal C * besovNorm s p q u := by
    have h := exists_besovNorm_paraComp_sub_le hr s hp hq a b0
    rwa [show s - (m + -m - r) = s + r by ring] at h
  have h2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      besovNorm (s + r) p q (paraOp hr q0 u) ≤ ENNReal.ofReal C * besovNorm s p q u := by
    have h := exists_besovNorm_paraOp_le' hr s hp hq q0
    rwa [show s - (-r) = s + r by ring] at h
  have h3 := besovNorm_paraOp_symOne_sub_id_le (n := n) hr s r hp hq
  obtain ⟨C, hC0, hC⟩ := besovNorm_bound_add hp hq h1 (besovNorm_bound_add hp hq h2 h3)
  exact ⟨C, hC0, fun u => by rw [hdecomp u]; exact hC u⟩

/-- Single right Neumann correction symbol `c_ν^R = -b^{(0)}|_{r - ν} · E_ν`. -/
private def rightStepCorr {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1)
    (st : ParametrixState n m r ν) : SymbolClass n (-m - (ν : ℝ)) (r - (ν : ℝ)) :=
  let hrν : 0 < r - (ν : ℝ) := bucket_reg_pos hr hν
  let hν_lt : (ν : ℝ) < r := by linarith
  let b0ν : SymbolClass n (-m) (r - (ν : ℝ)) := symSubNatReg ν hν_lt (principalParametrix hr ha)
  let eν : SymbolClass n (-(ν : ℝ)) (r - (ν : ℝ)) := st.err ν le_rfl hν
  symSmul (-1) (symCastOrder (by ring) (symMul hrν b0ν eν))

/-- Generic right Neumann step (`ν → ν + 1`) parameterized by an abstract correction symbol `cν`. -/
private def rightStepStateOf {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1) (st : ParametrixState n m r ν)
    (cν : SymbolClass n (-m - (ν : ℝ)) (r - (ν : ℝ))) : ParametrixState n m r (ν + 1) :=
  let hν_lt : (ν : ℝ) < r := by linarith [bucket_reg_pos hr hν]
  let aν : SymbolClass n m (r - (ν : ℝ)) := symSubNatReg ν hν_lt a
  let cν_res : SymbolClass n (-m) (symResidReg r) :=
    restrictToParametrixReg hr ν hν (by linarith [Nat.cast_nonneg (α := ℝ) ν]) cν
  { sym := symAdd st.sym cν_res
    err := fun j hj1 hj2 =>
      have hd_lt : ((j - ν : ℕ) : ℝ) < r - (ν : ℝ) := by
        have h1 : 0 < r - (j : ℝ) := bucket_reg_pos hr hj2
        have hsub : ((j - ν : ℕ) : ℝ) = (j : ℝ) - (ν : ℝ) := Nat.cast_sub (by omega)
        linarith
      have hreg_eq : r - (ν : ℝ) - ((j - ν : ℕ) : ℝ) = r - (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; ring
      have hord_eq : m + (-m - (ν : ℝ)) - ((j - ν : ℕ) : ℝ) = -(j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; ring
      let addTerm : SymbolClass n (-(j : ℝ)) (r - (j : ℝ)) :=
        symCastReg hreg_eq (symCastOrder hord_eq (symCompShell aν cν (j - ν) hd_lt))
      symAdd (st.err j (by omega) hj2) addTerm }

/-- Single right Neumann step (`ν → ν + 1`, for `1 ≤ ν ≤ ⌈r⌉ - 1`). -/
private def rightStepState {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1)
    (st : ParametrixState n m r ν) : ParametrixState n m r (ν + 1) :=
  rightStepStateOf hr a ν hν st (rightStepCorr hr ha ν hν st)

private theorem rightStepStateOf_decomp {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1) (st : ParametrixState n m r ν)
    (cν : SymbolClass n (-m - (ν : ℝ)) (r - (ν : ℝ)))
    (qν : SymbolClass n (-r) (r - (ν : ℝ)))
    (hqν : ∀ u : PeriodicDist n,
      paraOp (bucket_reg_pos hr hν) qν u =
        paraOp (bucket_reg_pos hr hν)
          (symMul (bucket_reg_pos hr hν)
            (symSubNatReg ν (by linarith [bucket_reg_pos hr hν]) a) cν) u +
          paraOp (bucket_reg_pos hr hν) (st.err ν le_rfl hν) u)
    (u : PeriodicDist n) :
    paraOp hr a (paraOp (symResidReg_pos hr) (rightStepStateOf hr a ν hν st cν).sym u) - u -
      bucketErrOp hr (rightStepStateOf hr a ν hν st cν) u =
    (paraOp hr a (paraOp (symResidReg_pos hr) st.sym u) - u - bucketErrOp hr st u) +
      ((paraOp (bucket_reg_pos hr hν)
          (symSubNatReg ν (by linarith [bucket_reg_pos hr hν]) a)
          (paraOp (bucket_reg_pos hr hν) cν u) -
        paraOp (symResidReg_pos (bucket_reg_pos hr hν))
          (symComp (bucket_reg_pos hr hν)
            (symSubNatReg ν (by linarith [bucket_reg_pos hr hν]) a) cν) u) +
        paraOp (bucket_reg_pos hr hν) qν u) := by
  set hrν : 0 < r - (ν : ℝ) := bucket_reg_pos hr hν
  set hν_lt : (ν : ℝ) < r := by linarith
  set aν : SymbolClass n m (r - (ν : ℝ)) := symSubNatReg ν hν_lt a
  have hsym_add :
      paraOp hr a (paraOp (symResidReg_pos hr) (rightStepStateOf hr a ν hν st cν).sym u) =
      paraOp hr a (paraOp (symResidReg_pos hr) st.sym u) + paraOp hrν aν (paraOp hrν cν u) := by
    have hadd : paraOp (symResidReg_pos hr) (rightStepStateOf hr a ν hν st cν).sym u =
        paraOp (symResidReg_pos hr) st.sym u +
          paraOp (symResidReg_pos hr)
            (restrictToParametrixReg (m := m) hr ν hν
              (by linarith [Nat.cast_nonneg (α := ℝ) ν]) cν) u :=
      paraOp_add_eq (symResidReg_pos hr) st.sym _ u
    rw [hadd, (paraOp hr a).map_add]
    refine congrArg (paraOp hr a (paraOp (symResidReg_pos hr) st.sym u) + ·) ?_
    have hc_eq : paraOp (symResidReg_pos hr)
        (restrictToParametrixReg (m := m) hr ν hν (by linarith [Nat.cast_nonneg (α := ℝ) ν]) cν) u =
        paraOp hrν cν u :=
      paraOp_eq_of_val_toDist_eq (symResidReg_pos hr) hrν
        (restrictToParametrixReg (m := m) hr ν hν (by linarith [Nat.cast_nonneg (α := ℝ) ν]) cν) cν
        (fun ξ => restrictToParametrixReg_val_toDist (m := m) hr ν hν _ cν ξ) u
    rw [hc_eq]
    exact paraOp_eq_of_val_toDist_eq hr hrν a aν (fun _ => rfl) (paraOp hrν cν u)
  have hcomp := paraOp_symComp_eq_mul_add_shells hrν aν cν u
  have hbuck_old := bucketErrOp_split_head hr ν hν st u
  have hbuck_new : bucketErrOp hr (rightStepStateOf hr a ν hν st cν) u =
      (∑ j ∈ (Finset.Icc (ν + 1) (Nat.ceil r - 1)).attach,
        paraOp (bucket_reg_pos hr (Finset.mem_Icc.mp j.2).2)
          (st.err j.1 (by have := (Finset.mem_Icc.mp j.2).1; omega)
            (Finset.mem_Icc.mp j.2).2) u) +
      ∑ d ∈ (Finset.Icc 1 (Nat.ceil (r - (ν : ℝ)) - 1)).attach,
        paraOp (sub_pos.mpr (Nat.lt_ceil.mp (by
          have h1 : 1 ≤ Nat.ceil (r - (ν : ℝ)) :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hrν).ne'
          have hle : d.1 ≤ Nat.ceil (r - (ν : ℝ)) - 1 := (Finset.mem_Icc.mp d.2).2
          omega)))
          (symCompShell aν cν d.1 (Nat.lt_ceil.mp (by
            have h1 : 1 ≤ Nat.ceil (r - (ν : ℝ)) :=
              Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hrν).ne'
            have hle : d.1 ≤ Nat.ceil (r - (ν : ℝ)) - 1 := (Finset.mem_Icc.mp d.2).2
            omega))) u := by
    unfold bucketErrOp rightStepStateOf
    simp_rw [paraOp_add_eq]
    rw [Finset.sum_add_distrib]
    refine congrArg (_ + ·) ?_
    have hceil_eq : Nat.ceil (r - (ν : ℝ)) - 1 = (Nat.ceil r - 1) - ν := by
      rw [ceil_sub_nat]; omega
    refine Finset.sum_bij (fun j _ => ⟨j.1 - ν, by
        have hj := Finset.mem_Icc.mp j.2
        rw [Finset.mem_Icc, hceil_eq]; omega⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun j₁ _ j₂ _ hEq => by
        have h1 := (Finset.mem_Icc.mp j₁.2).1
        have h2 := (Finset.mem_Icc.mp j₂.2).1
        have hval : j₁.1 - ν = j₂.1 - ν := congrArg Subtype.val hEq
        exact Subtype.ext (by omega))
      (fun d _ => ⟨⟨ν + d.1, by
          have hd1 := (Finset.mem_Icc.mp d.2).1
          have hd2 := (Finset.mem_Icc.mp d.2).2
          rw [Finset.mem_Icc]; omega⟩, Finset.mem_attach _ _,
        Subtype.ext (by simp)⟩)
      (fun j _ => paraOp_eq_of_val_toDist_eq _ _ _ _ (fun ξ => by
        rw [symCastReg_val_toDist, symCastOrder_val_toDist]) u)
  rw [hsym_add, hqν u, hcomp, hbuck_old, hbuck_new]; abel

private theorem rightStepState_rem_le {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) (ν : ℕ) (hν : ν ≤ Nat.ceil r - 1)
    (st : ParametrixState n m r ν)
    (hprev : ∀ (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
        besovNorm (s + r) p q
          (paraOp hr a (paraOp (symResidReg_pos hr) st.sym u) - u - bucketErrOp hr st u) ≤
          ENNReal.ofReal C * besovNorm s p q u)
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s + r) p q
        (paraOp hr a (paraOp (symResidReg_pos hr) (rightStepState hr ha ν hν st).sym u) - u -
          bucketErrOp hr (rightStepState hr ha ν hν st) u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
  have hrν : 0 < r - (ν : ℝ) := bucket_reg_pos hr hν
  have hν_lt : (ν : ℝ) < r := by linarith
  let aν : SymbolClass n m (r - (ν : ℝ)) := symSubNatReg ν hν_lt a
  let b0ν : SymbolClass n (-m) (r - (ν : ℝ)) := symSubNatReg ν hν_lt (principalParametrix hr ha)
  let eν : SymbolClass n (-(ν : ℝ)) (r - (ν : ℝ)) := st.err ν le_rfl hν
  let cν : SymbolClass n (-m - (ν : ℝ)) (r - (ν : ℝ)) := rightStepCorr hr ha ν hν st
  let prodν : SymbolClass n (-(ν : ℝ)) (r - (ν : ℝ)) :=
    symCastOrder (by ring) (symMul hrν aν cν)
  let qν_raw : SymbolClass n (-(ν : ℝ)) (r - (ν : ℝ)) := symAdd prodν eν
  have hqν_supp : ∀ ξ : EuclideanSpace ℝ (Fin n), 2 * R₀ ≤ ‖ξ‖ → qν_raw.val ξ = 0 := fun ξ hξ => by
    apply MetivierSpace.ext
    change (prodν.val ξ).toDist + (eν.val ξ).toDist = 0
    have hprod_eq : (prodν.val ξ).toDist = ((symMul hrν aν cν).val ξ).toDist :=
      symCastOrder_val_toDist _ _ ξ
    rw [hprod_eq]
    have hab1 : metivierMul n hrν (aν.val ξ) (b0ν.val ξ) = metivierOne n (r - (ν : ℝ)) := by
      apply MetivierSpace.ext
      change continuousToDist n (metivierToContinuous n hrν (aν.val ξ) *
        metivierToContinuous n hrν (b0ν.val ξ)) = (metivierOne n (r - (ν : ℝ))).toDist
      have hba_r := principalParametrix_mul_eq_one hr ha hξ
      rw [metivierMul_comm hr] at hba_r
      have hC1 : metivierToContinuous n hrν (aν.val ξ) = metivierToContinuous n hr (a.val ξ) :=
        continuousToDist_injective n
          ((continuousToDist_metivierToContinuous hrν _).trans
            (continuousToDist_metivierToContinuous hr _).symm)
      have hC2 : metivierToContinuous n hrν (b0ν.val ξ) =
          metivierToContinuous n hr ((principalParametrix hr ha).val ξ) :=
        continuousToDist_injective n
          ((continuousToDist_metivierToContinuous hrν _).trans
            (continuousToDist_metivierToContinuous hr _).symm)
      rw [hC1, hC2]
      exact congrArg MetivierSpace.toDist hba_r
    have hc_val : cν.val ξ = (-1 : ℂ) • metivierMul n hrν (b0ν.val ξ) (eν.val ξ) := by
      dsimp only [cν, rightStepCorr]
      apply MetivierSpace.ext
      change (-1 : ℂ) • ((symCastOrder _ (symMul hrν b0ν eν)).val ξ).toDist = _
      rw [symCastOrder_val_toDist]; rfl
    have hmul : metivierMul n hrν (aν.val ξ) (cν.val ξ) = - (eν.val ξ) := by
      rw [hc_val, map_smul, ← metivierMul_assoc hrν, hab1, metivierMul_one_left hrν, neg_one_smul]
    change (metivierMul n hrν (aν.val ξ) (cν.val ξ)).toDist + (eν.val ξ).toDist = 0
    rw [hmul]; exact neg_add_cancel _
  let qν : SymbolClass n (-r) (r - (ν : ℝ)) :=
    symOfCompactSupport qν_raw (by linarith [ha.2.1]) hqν_supp (-r)
  have hqν_eq : ∀ u : PeriodicDist n,
      paraOp hrν qν u = paraOp hrν (symMul hrν aν cν) u + paraOp hrν eν u := fun u => by
    have h1 : paraOp hrν qν u = paraOp hrν qν_raw u :=
      paraOp_eq_of_val_toDist_eq hrν hrν qν qν_raw (fun _ => rfl) u
    have h2 : paraOp hrν qν_raw u = paraOp hrν prodν u + paraOp hrν eν u :=
      paraOp_add_eq hrν prodν eν u
    have h3 : paraOp hrν prodν u = paraOp hrν (symMul hrν aν cν) u :=
      paraOp_symCastOrder hrν _ (symMul hrν aν cν) u
    rw [h1, h2, h3]
  have hdecomp : ∀ u : PeriodicDist n,
      paraOp hr a (paraOp (symResidReg_pos hr) (rightStepState hr ha ν hν st).sym u) - u -
        bucketErrOp hr (rightStepState hr ha ν hν st) u =
      (paraOp hr a (paraOp (symResidReg_pos hr) st.sym u) - u - bucketErrOp hr st u) +
        ((paraOp hrν aν (paraOp hrν cν u) - paraOp (symResidReg_pos hrν) (symComp hrν aν cν) u) +
          paraOp hrν qν u) :=
    fun u => rightStepStateOf_decomp hr a ν hν st cν qν hqν_eq u
  have h1 := hprev s hp hq
  have h2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      besovNorm (s + r) p q
        (paraOp hrν aν (paraOp hrν cν u) - paraOp (symResidReg_pos hrν) (symComp hrν aν cν) u) ≤
      ENNReal.ofReal C * besovNorm s p q u := by
    have h := exists_besovNorm_paraComp_sub_le hrν s hp hq aν cν
    rwa [show s - (m + (-m - (ν : ℝ)) - (r - (ν : ℝ))) = s + r by ring] at h
  have h3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      besovNorm (s + r) p q (paraOp hrν qν u) ≤ ENNReal.ofReal C * besovNorm s p q u := by
    have h := exists_besovNorm_paraOp_le' hrν s hp hq qν
    rwa [show s - (-r) = s + r by ring] at h
  obtain ⟨C, hC0, hC⟩ := besovNorm_bound_add hp hq h1 (besovNorm_bound_add hp hq h2 h3)
  exact ⟨C, hC0, fun u => by rw [hdecomp u]; exact hC u⟩

private def rightLoop {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) :
    ∀ (k : ℕ), k ≤ Nat.ceil r - 1 → ParametrixState n m r (k + 1)
  | 0, _ => rightInitState hr ha
  | k + 1, hk => rightStepState hr ha (k + 1) hk (rightLoop hr ha k (by omega))

private theorem rightLoop_rem_le {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) :
    ∀ (k : ℕ) (hk : k ≤ Nat.ceil r - 1) (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
        besovNorm (s + r) p q
          (paraOp hr a (paraOp (symResidReg_pos hr) (rightLoop hr ha k hk).sym u) - u -
            bucketErrOp hr (rightLoop hr ha k hk) u) ≤
          ENNReal.ofReal C * besovNorm s p q u
  | 0, _, s, _, _, hp, hq => rightInitState_rem_le hr ha s hp hq
  | k + 1, hk, s, _, _, hp, hq =>
      rightStepState_rem_le hr ha (k + 1) hk (rightLoop hr ha k (by omega))
        (fun s' _ _ hp' hq' => rightLoop_rem_le hr ha k (by omega) s' hp' hq') s hp hq

/-- **Right parametrix remainder bound for the SAME symbol `b_r := ellipticParametrix hr ha`:**
`T_a ∘ T_{b_r} - I : B^s_{p, q}(𝕋ⁿ) → B^{s + r}_{p, q}(𝕋ⁿ)` for all `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`. -/
theorem ellipticParametrix_right_remainder_le {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s + r) p q
        (paraOp hr a (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) u) - u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
  let bL := ellipticParametrix hr ha
  let bR := (rightLoop hr ha (Nat.ceil r - 1) le_rfl).sym
  have hRR : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s + r) p q (paraOp hr a (paraOp (symResidReg_pos hr) bR u) - u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
    obtain ⟨C, hC0, hC⟩ := rightLoop_rem_le hr ha (Nat.ceil r - 1) le_rfl s hp hq
    refine ⟨C, hC0, fun u => ?_⟩
    have hemp : bucketErrOp hr (rightLoop hr ha (Nat.ceil r - 1) le_rfl) u = 0 := by
      unfold bucketErrOp
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := Finset.mem_Icc.mp j.2
      omega
    have h := hC u
    rwa [hemp, sub_zero] at h
  -- `T_{b_L} - T_{b_R} = (T_{b_L} T_a - I) T_{b_R} - T_{b_L} (T_a T_{b_R} - I) : B^s → B^{s+m+r}`.
  have hdiff : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s + m + r) p q
        (paraOp (symResidReg_pos hr) bL u - paraOp (symResidReg_pos hr) bR u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
    obtain ⟨C1, hC10, hC1⟩ := ellipticParametrix_left_remainder_le hr ha (s + m) hp hq
    obtain ⟨C2, hC20, hC2⟩ := exists_besovNorm_paraOp_le' (symResidReg_pos hr) s hp hq bR
    rw [show s - (-m) = s + m by ring] at hC2
    obtain ⟨C3, hC30, hC3⟩ := exists_besovNorm_paraOp_le' (symResidReg_pos hr) (s + r) hp hq bL
    rw [show s + r - (-m) = s + m + r by ring] at hC3
    obtain ⟨C4, hC40, hC4⟩ := hRR
    refine ⟨C1 * C2 + C3 * C4, add_nonneg (mul_nonneg hC10 hC20) (mul_nonneg hC30 hC40),
      fun u => ?_⟩
    have hid : paraOp (symResidReg_pos hr) bL u - paraOp (symResidReg_pos hr) bR u =
        (paraOp (symResidReg_pos hr) bL (paraOp hr a (paraOp (symResidReg_pos hr) bR u)) -
          paraOp (symResidReg_pos hr) bR u) -
        paraOp (symResidReg_pos hr) bL (paraOp hr a (paraOp (symResidReg_pos hr) bR u) - u) := by
      rw [map_sub]; abel
    rw [hid]
    refine (besovNorm_sub_le_add (s + m + r) hp hq _ _).trans ?_
    have ht1 : besovNorm (s + m + r) p q
          (paraOp (symResidReg_pos hr) bL (paraOp hr a (paraOp (symResidReg_pos hr) bR u)) -
            paraOp (symResidReg_pos hr) bR u) ≤
        ENNReal.ofReal (C1 * C2) * besovNorm s p q u := by
      refine (hC1 (paraOp (symResidReg_pos hr) bR u)).trans ?_
      rw [ENNReal.ofReal_mul hC10, mul_assoc]
      exact mul_le_mul_right (hC2 u) _
    have ht2 : besovNorm (s + m + r) p q
          (paraOp (symResidReg_pos hr) bL (paraOp hr a (paraOp (symResidReg_pos hr) bR u) - u)) ≤
        ENNReal.ofReal (C3 * C4) * besovNorm s p q u := by
      refine (hC3 (paraOp hr a (paraOp (symResidReg_pos hr) bR u) - u)).trans ?_
      rw [ENNReal.ofReal_mul hC30, mul_assoc]
      exact mul_le_mul_right (hC4 u) _
    calc _ ≤ ENNReal.ofReal (C1 * C2) * besovNorm s p q u +
            ENNReal.ofReal (C3 * C4) * besovNorm s p q u := add_le_add ht1 ht2
      _ = ENNReal.ofReal (C1 * C2 + C3 * C4) * besovNorm s p q u := by
          rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hC10 hC20) (mul_nonneg hC30 hC40)]
  obtain ⟨Ca, hCa0, hCa⟩ := exists_besovNorm_paraOp_le' hr (s + m + r) hp hq a
  rw [show s + m + r - m = s + r by ring] at hCa
  obtain ⟨Cd, hCd0, hCd⟩ := hdiff
  obtain ⟨Cr, hCr0, hCr⟩ := hRR
  refine ⟨Ca * Cd + Cr, add_nonneg (mul_nonneg hCa0 hCd0) hCr0, fun u => ?_⟩
  have hid : paraOp hr a (paraOp (symResidReg_pos hr) bL u) - u =
      paraOp hr a (paraOp (symResidReg_pos hr) bL u - paraOp (symResidReg_pos hr) bR u) +
        (paraOp hr a (paraOp (symResidReg_pos hr) bR u) - u) := by
    rw [map_sub]; abel
  rw [hid]
  refine (besovNorm_add_le (s + r) hp hq _ _).trans ?_
  have ht1 : besovNorm (s + r) p q
        (paraOp hr a (paraOp (symResidReg_pos hr) bL u - paraOp (symResidReg_pos hr) bR u)) ≤
      ENNReal.ofReal (Ca * Cd) * besovNorm s p q u := by
    refine (hCa _).trans ?_
    rw [ENNReal.ofReal_mul hCa0, mul_assoc]
    exact mul_le_mul_right (hCd u) _
  calc _ ≤ ENNReal.ofReal (Ca * Cd) * besovNorm s p q u + ENNReal.ofReal Cr * besovNorm s p q u :=
        add_le_add ht1 (hCr u)
    _ = ENNReal.ofReal (Ca * Cd + Cr) * besovNorm s p q u := by
        rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hCa0 hCd0) hCr0]

/-! ### 4. Bundled remainder CLMs, elliptic a priori estimate, and regularity lifting -/

/-- Bundled left parametrix remainder CLM
`T_{b_r} ∘ T_a - I : BesovSpace n s p q →L[ℂ] BesovSpace n (s + r) p q`. -/
def ellipticParametrixLeftRemCLM {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    (s : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace n s p q →L[ℂ] BesovSpace n (s + r) p q := by
  have hex := ellipticParametrix_left_remainder_le hr ha s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q)
  set C : ℝ := Classical.choose hex
  have hC0 : 0 ≤ C := (Classical.choose_spec hex).1
  have hC_bd := (Classical.choose_spec hex).2
  exact LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u.toDist) - u.toDist,
          (hC_bd u.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => BesovSpace.ext (by
        change paraOp (symResidReg_pos hr) (ellipticParametrix hr ha)
            (paraOp hr a (u.toDist + v.toDist)) - (u.toDist + v.toDist) =
          (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u.toDist) -
              u.toDist) +
            (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a v.toDist) -
              v.toDist)
        simp only [map_add]; abel)
      map_smul' := fun z u => BesovSpace.ext (by
        change paraOp (symResidReg_pos hr) (ellipticParametrix hr ha)
            (paraOp hr a (z • u.toDist)) - z • u.toDist =
          z • (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u.toDist) -
            u.toDist)
        simp only [map_smul, smul_sub]) }
    C fun u => by
      change (besovNorm (s + r) p q _).toReal ≤ C * ‖u‖
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
        (hC_bd u.toDist)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr

theorem ellipticParametrixLeftRemCLM_toDist {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    (s : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace n s p q) :
    (ellipticParametrixLeftRemCLM hr ha s u).toDist =
      paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u.toDist) - u.toDist :=
  rfl

/-- Bundled right parametrix remainder CLM
`T_a ∘ T_{b_r} - I : BesovSpace n s p q →L[ℂ] BesovSpace n (s + r) p q`. -/
def ellipticParametrixRightRemCLM {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    (s : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace n s p q →L[ℂ] BesovSpace n (s + r) p q := by
  have hex := ellipticParametrix_right_remainder_le hr ha s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q)
  set C : ℝ := Classical.choose hex
  have hC0 : 0 ≤ C := (Classical.choose_spec hex).1
  have hC_bd := (Classical.choose_spec hex).2
  exact LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨paraOp hr a (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) u.toDist) - u.toDist,
          (hC_bd u.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => BesovSpace.ext (by
        change paraOp hr a (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha)
            (u.toDist + v.toDist)) - (u.toDist + v.toDist) =
          (paraOp hr a (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) u.toDist) -
              u.toDist) +
            (paraOp hr a (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) v.toDist) -
              v.toDist)
        simp only [map_add]; abel)
      map_smul' := fun z u => BesovSpace.ext (by
        change paraOp hr a (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha)
            (z • u.toDist)) - z • u.toDist =
          z • (paraOp hr a (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) u.toDist) -
            u.toDist)
        simp only [map_smul, smul_sub]) }
    C fun u => by
      change (besovNorm (s + r) p q _).toReal ≤ C * ‖u‖
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
        (hC_bd u.toDist)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr

theorem ellipticParametrixRightRemCLM_toDist {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    (s : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace n s p q) :
    (ellipticParametrixRightRemCLM hr ha s u).toDist =
      paraOp hr a (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) u.toDist) - u.toDist :=
  rfl

/-- **Theorem 4.4 (1) — Elliptic A Priori Besov Estimate:**
For uniformly elliptic `a ∈ Γ^m_r(𝕋ⁿ)` (`r > 0`), `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`:
`‖u‖_{B^{s + m}_{p, q}} ≤ C (‖T_a u‖_{B^s_{p, q}} + ‖u‖_{B^{s + m - r}_{p, q}})`. -/
theorem elliptic_apriori_estimate {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s + m) p q u ≤
        ENNReal.ofReal C *
          (besovNorm s p q (paraOp hr a u) + besovNorm (s + m - r) p q u) := by
  obtain ⟨C1, hC10, hC1⟩ :=
    exists_besovNorm_paraOp_le' (symResidReg_pos hr) s hp hq (ellipticParametrix hr ha)
  rw [show s - (-m) = s + m by ring] at hC1
  obtain ⟨C2, hC20, hC2⟩ := ellipticParametrix_left_remainder_le hr ha (s + m - r) hp hq
  rw [show s + m - r + r = s + m by ring] at hC2
  set C : ℝ := max C1 C2
  refine ⟨C, le_trans hC10 (le_max_left _ _), fun u => ?_⟩
  have hid : u = paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u) -
      (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u) - u) :=
    (sub_sub_cancel _ _).symm
  calc besovNorm (s + m) p q u
      = besovNorm (s + m) p q
          (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u) -
            (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u) - u)) :=
        congrArg (besovNorm (s + m) p q) hid
    _ ≤ besovNorm (s + m) p q
          (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u)) +
        besovNorm (s + m) p q
          (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u) - u) :=
        besovNorm_sub_le_add (s + m) hp hq _ _
    _ ≤ ENNReal.ofReal C1 * besovNorm s p q (paraOp hr a u) +
          ENNReal.ofReal C2 * besovNorm (s + m - r) p q u :=
        add_le_add (hC1 (paraOp hr a u)) (hC2 u)
    _ ≤ ENNReal.ofReal C * besovNorm s p q (paraOp hr a u) +
          ENNReal.ofReal C * besovNorm (s + m - r) p q u :=
        add_le_add
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C1 C2)) le_rfl)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right C1 C2)) le_rfl)
    _ = ENNReal.ofReal C * (besovNorm s p q (paraOp hr a u) + besovNorm (s + m - r) p q u) :=
        (mul_add _ _ _).symm

/-- **Elliptic regularity lifting:** if `u ∈ B^{s + m - r}_{p, q}(𝕋ⁿ)` and
`T_a u ∈ B^s_{p, q}(𝕋ⁿ)`, then `u ∈ B^{s + m}_{p, q}(𝕋ⁿ)`. -/
theorem memBesov_of_paraOp_elliptic {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    {s : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {u : PeriodicDist n}
    (hu_low : MemBesov (s + m - r) p q u) (hTau : MemBesov s p q (paraOp hr a u)) :
    MemBesov (s + m) p q u := by
  obtain ⟨C, _, hC⟩ := elliptic_apriori_estimate hr ha s hp hq
  exact (hC u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hTau, hu_low⟩))

end BotgeAnalysis3Lean.Paradifferential
