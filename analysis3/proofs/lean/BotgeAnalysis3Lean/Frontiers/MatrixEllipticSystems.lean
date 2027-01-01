/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.MatrixParametrix
public import BotgeAnalysis3Lean.Paradifferential.EllipticRegularity

/-!
# Nonlinear Second-Order Elliptic Systems and Capstone Theorem 5.1

Completes **Theorem 5.1** (`thm:book-matrix-systems`) of Analysis Book Three:

* Multi-component 2-jet dimension `sysJetDim n N := N * jetDim n` and augmented periodic jet
  `augSysJetLp` for real vector distributions `u : VecPeriodicDist n N`.
* `nonlinearSys2` and exact linearized matrix symbol `linearizedMatSymbol2 ∈ Γ^2_r(𝕋ⁿ; ℂ^{N × N})`.
* Determinant perturbation bound `norm_det_sub_det_le` and uniform ellipticity transfer
  `isEllipticMatrixSymbol_linearizedMatSymbol2` (from `IsEllipticNonlinearSys2`).
* Row-by-row paralinearization error `nonlinearSys2_sub_matParaOp_memBesov` in
  `B^{s - 2 + r}_{p,q}`.
* One-step gain `min(t + 2, s + r)`, iterated bootstrap `t + 2`, and `C^∞` bootstrap for
  nonlinear 2nd-order elliptic systems `F(x, u, ∇u, D²u) = f`.
* Capstone theorem `thm_matrix_paradifferential_systems`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.TriebelLizorkin
open BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Determinant perturbation bound -/

private theorem norm_finset_prod_sub_le {ι : Type*} (S : Finset ι) (f g : ι → ℂ)
    {M : ℝ} (hM : 1 ≤ M) (hf : ∀ i ∈ S, ‖f i‖ ≤ M) (hg : ∀ i ∈ S, ‖g i‖ ≤ M) :
    ‖∏ i ∈ S, f i - ∏ i ∈ S, g i‖ ≤
      M ^ S.card * ∑ i ∈ S, ‖f i - g i‖ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, pow_succ]
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hsplit]
    have hp1 : ‖∏ i ∈ s, f i‖ ≤ M ^ s.card := by
      have hsub : ∀ T : Finset ι, (∀ i ∈ T, ‖f i‖ ≤ M) → ‖∏ i ∈ T, f i‖ ≤ M ^ T.card := fun T => by
        induction T using Finset.induction with
        | empty => intro _; simp
        | @insert x t hx iht =>
          intro hfT
          rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ', norm_mul]
          exact mul_le_mul (hfT x (Finset.mem_insert_self x t))
            (iht fun i hi => hfT i (Finset.mem_insert_of_mem hi))
            (norm_nonneg _) (le_trans zero_le_one hM)
      exact hsub s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ht1 : ‖(f a - g a) * ∏ i ∈ s, f i‖ ≤ M ^ s.card * M * ‖f a - g a‖ := by
      rw [norm_mul, mul_comm]
      calc ‖∏ i ∈ s, f i‖ * ‖f a - g a‖
          ≤ M ^ s.card * ‖f a - g a‖ := mul_le_mul_of_nonneg_right hp1 (norm_nonneg _)
        _ ≤ M ^ s.card * M * ‖f a - g a‖ := by
            have : M ^ s.card ≤ M ^ s.card * M := le_mul_of_one_le_right (by positivity) hM
            gcongr
    have ht2 : ‖g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ ≤
        M ^ s.card * M * ∑ i ∈ s, ‖f i - g i‖ := by
      rw [norm_mul]
      calc ‖g a‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖
          ≤ M * (M ^ s.card * ∑ i ∈ s, ‖f i - g i‖) :=
            mul_le_mul (hg a (Finset.mem_insert_self a s))
              (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
                (fun i hi => hg i (Finset.mem_insert_of_mem hi)))
              (norm_nonneg _) (by positivity)
        _ = M ^ s.card * M * ∑ i ∈ s, ‖f i - g i‖ := by ring
    exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

/-- Elementary Lipschitz bound for complex matrix determinants:
`‖det A - det B‖ ≤ N! · N · M^N · max_{i,j} ‖A i j - B i j‖` whenever `M ≥ 1` dominates all
entries of `A` and `B`. -/
theorem norm_det_sub_det_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) {M δ : ℝ}
    (hM : 1 ≤ M) (_hδ : 0 ≤ δ)
    (hA : ∀ i j, ‖A i j‖ ≤ M) (hB : ∀ i j, ‖B i j‖ ≤ M)
    (hd : ∀ i j, ‖A i j - B i j‖ ≤ δ) :
    ‖A.det - B.det‖ ≤ (Nat.factorial N : ℝ) * (N : ℝ) * M ^ N * δ := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin N),
          ‖Equiv.Perm.sign σ • ∏ i : Fin N, A (σ i) i -
            Equiv.Perm.sign σ • ∏ i : Fin N, B (σ i) i‖
      ≤ ∑ _σ : Equiv.Perm (Fin N), (N : ℝ) * M ^ N * δ :=
        Finset.sum_le_sum fun σ _ => by
          rw [← smul_sub]
          have hsign : ‖Equiv.Perm.sign σ • (∏ i : Fin N, A (σ i) i -
              ∏ i : Fin N, B (σ i) i)‖ =
              ‖∏ i : Fin N, A (σ i) i - ∏ i : Fin N, B (σ i) i‖ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_sub_rev]
          rw [hsign]
          refine (norm_finset_prod_sub_le Finset.univ (fun i => A (σ i) i)
            (fun i => B (σ i) i) hM (fun i _ => hA _ _) (fun i _ => hB _ _)).trans ?_
          rw [Finset.card_univ, Fintype.card_fin]
          calc M ^ N * ∑ i : Fin N, ‖A (σ i) i - B (σ i) i‖
              ≤ M ^ N * ∑ _i : Fin N, δ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hd _ _) (by positivity)
            _ = (N : ℝ) * M ^ N * δ := by simp; ring
    _ = (Nat.factorial N : ℝ) * (N : ℝ) * M ^ N * δ := by
        simp [Fintype.card_perm, Fintype.card_fin]; ring

/-! ### 2. Vector 2-jets, nonlinear 2nd-order systems, and linearized matrix symbol -/

/-- Total 2-jet dimension `N * jetDim n` for an `N`-component system on `𝕋ⁿ`. -/
def sysJetDim (n N : ℕ) : ℕ := N * jetDim n

/-- Index of component `b`'s jet slot `ℓ` inside `Fin (sysJetDim n N)`. -/
def idxSysJet {n N : ℕ} (b : Fin N) (ℓ : Fin (jetDim n)) : Fin (sysJetDim n N) :=
  ⟨b.1 * jetDim n + ℓ.1, by
    unfold sysJetDim
    calc b.1 * jetDim n + ℓ.1 < b.1 * jetDim n + jetDim n := Nat.add_lt_add_left ℓ.2 _
      _ = (b.1 + 1) * jetDim n := by ring
      _ ≤ N * jetDim n := Nat.mul_le_mul_right (jetDim n) b.2⟩

/-- Flatten an `N`-component 2-jet `Fin N → Fin (jetDim n) → ℝ` into `Fin (sysJetDim n N) → ℝ`. -/
def flattenSysJet {n N : ℕ} (y : Fin N → Fin (jetDim n) → ℝ) : Fin (sysJetDim n N) → ℝ :=
  fun q =>
    have hD : 0 < jetDim n := by unfold jetDim; omega
    have hN : q.1 / jetDim n < N := Nat.div_lt_of_lt_mul (by
      have := q.2; unfold sysJetDim at this; rwa [mul_comm])
    y ⟨q.1 / jetDim n, hN⟩ ⟨q.1 % jetDim n, Nat.mod_lt q.1 hD⟩

theorem flattenSysJet_idxSysJet {n N : ℕ} (y : Fin N → Fin (jetDim n) → ℝ)
    (b : Fin N) (ℓ : Fin (jetDim n)) :
    flattenSysJet y (idxSysJet b ℓ) = y b ℓ := by
  have hD : 0 < jetDim n := by unfold jetDim; omega
  unfold flattenSysJet idxSysJet
  have hd : (b.1 * jetDim n + ℓ.1) / jetDim n = b.1 := by
    rw [mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt ℓ.2, add_zero]
  have hm : (b.1 * jetDim n + ℓ.1) % jetDim n = ℓ.1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.2]
  exact congrArg₂ y (Fin.ext hd) (Fin.ext hm)

/-- Componentwise reality predicate on `VecPeriodicDist n N`. -/
def IsRealVecDist {n N : ℕ} (u : VecPeriodicDist n N) : Prop :=
  ∀ b : Fin N, IsRealDist (u b)

/-- Augmented real `L^∞` vector `(cos(2π x), sin(2π x), (u_b, ∇u_b, D²u_b)_b)` in
`(L^∞(𝕋ⁿ, ℝ))^{2n + N * jetDim n}`. -/
def augSysJetLp {n N : ℕ} {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_reg : ∀ b : Fin N, MemBesov (2 + r) ∞ ∞ (u b)) :
    Fin (2 * n + sysJetDim n N) → Lp ℝ ∞ (torusMeasure n) := fun idx =>
  if h : idx.1 < 2 * n then
    if idx.1 % 2 = 0 then continuousRealToLp (cosCont ⟨idx.1 / 2, by omega⟩)
    else continuousRealToLp (sinCont ⟨idx.1 / 2, by omega⟩)
  else
    have hD : 0 < jetDim n := by unfold jetDim; omega
    let q : ℕ := idx.1 - 2 * n
    have hq : q < N * jetDim n := by
      have h2 : idx.1 < 2 * n + N * jetDim n := idx.2; dsimp only [q]; omega
    let b : Fin N := ⟨q / jetDim n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let ℓ : Fin (jetDim n) := ⟨q % jetDim n, Nat.mod_lt q hD⟩
    continuousRealToLp (realC2JetCont hr hnot (hu_real b) (hu_reg b) ℓ)

theorem augSysJetLp_idxFiber {n N : ℕ} {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_reg : ∀ b : Fin N, MemBesov (2 + r) ∞ ∞ (u b))
    (b : Fin N) (ℓ : Fin (jetDim n)) :
    augSysJetLp hr hnot hu_real hu_reg (idxFiber (idxSysJet b ℓ)) =
      augJetLp hr hnot (hu_real b) (hu_reg b) (idxFiber ℓ) := by
  have hD : 0 < jetDim n := by unfold jetDim; omega
  unfold augSysJetLp augJetLp idxFiber idxSysJet
  have hnot1 : ¬(2 * n + (b.1 * jetDim n + ℓ.1) < 2 * n) := by omega
  have hnot2 : ¬(2 * n + ℓ.1 < 2 * n) := by omega
  simp only [hnot1, hnot2, ↓reduceDIte]
  have hq : 2 * n + (b.1 * jetDim n + ℓ.1) - 2 * n = b.1 * jetDim n + ℓ.1 := by omega
  have hd : (2 * n + (b.1 * jetDim n + ℓ.1) - 2 * n) / jetDim n = b.1 := by
    rw [hq, mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt ℓ.2, add_zero]
  have hm : (2 * n + (b.1 * jetDim n + ℓ.1) - 2 * n) % jetDim n = ℓ.1 := by
    rw [hq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.2]
  have hℓ : 2 * n + ℓ.1 - 2 * n = ℓ.1 := by omega
  congr 1; exact congrArg₂ (fun b' ℓ' =>
    realC2JetCont hr hnot (hu_real b') (hu_reg b') ℓ') (Fin.ext hd) (Fin.ext (hm.trans hℓ.symm))

theorem augSysJetLp_memBesov_top {n N : ℕ} {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_reg : ∀ b : Fin N, MemBesov (2 + r) ∞ ∞ (u b))
    (idx : Fin (2 * n + sysJetDim n N)) :
    MemBesov r ∞ ∞ (realLpToDist (augSysJetLp hr hnot hu_real hu_reg idx)) := by
  by_cases h1 : idx.1 < 2 * n
  · have hsame : augSysJetLp hr hnot hu_real hu_reg idx =
        if idx.1 % 2 = 0 then continuousRealToLp (cosCont ⟨idx.1 / 2, by omega⟩)
        else continuousRealToLp (sinCont ⟨idx.1 / 2, by omega⟩) := by
      unfold augSysJetLp; simp only [h1, ↓reduceDIte]
    rw [hsame]
    have hmem_cos : ∀ i : Fin n, MemBesov r ∞ ∞ (realLpToDist (continuousRealToLp (cosCont i))) :=
      fun i => by
        rw [realLpToDist_continuousRealToLp]
        have heq : continuousToDist n ⟨fun t => (cosCont i t : ℂ),
            Complex.continuous_ofReal.comp (cosCont i).continuous⟩ =
            smoothToDist n (smoothCos i) := by
          apply (PeriodicDist.distFourierEquiv n).injective; ext m
          change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
            PeriodicDist.fourierCoeff n (smoothToDist n _) m
          rw [fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
          unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          obtain ⟨x, rfl⟩ := torusMk_surjective n t
          refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
          change ((cosCont i (torusMk x) : ℝ) : ℂ) = (smoothCos i).onTorus (torusMk x)
          rw [cosCont_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl
        rw [heq]; exact memBesov_smoothToDist _ r le_top le_top
    have hmem_sin : ∀ i : Fin n, MemBesov r ∞ ∞ (realLpToDist (continuousRealToLp (sinCont i))) :=
      fun i => by
        rw [realLpToDist_continuousRealToLp]
        have heq : continuousToDist n ⟨fun t => (sinCont i t : ℂ),
            Complex.continuous_ofReal.comp (sinCont i).continuous⟩ =
            smoothToDist n (smoothSin i) := by
          apply (PeriodicDist.distFourierEquiv n).injective; ext m
          change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
            PeriodicDist.fourierCoeff n (smoothToDist n _) m
          rw [fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
          unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          obtain ⟨x, rfl⟩ := torusMk_surjective n t
          refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
          change ((sinCont i (torusMk x) : ℝ) : ℂ) = (smoothSin i).onTorus (torusMk x)
          rw [sinCont_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl
        rw [heq]; exact memBesov_smoothToDist _ r le_top le_top
    split_ifs
    · exact hmem_cos _
    · exact hmem_sin _
  · have hD : 0 < jetDim n := by unfold jetDim; omega
    let q : ℕ := idx.1 - 2 * n
    have hq : q < N * jetDim n := by
      have h2 : idx.1 < 2 * n + N * jetDim n := idx.2; dsimp only [q]; omega
    let b : Fin N := ⟨q / jetDim n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let ℓ : Fin (jetDim n) := ⟨q % jetDim n, Nat.mod_lt q hD⟩
    have hidx : idx = idxFiber (idxSysJet b ℓ) := Fin.ext (by
      dsimp only [idxFiber, idxSysJet, b, ℓ, q]
      have hdm := Nat.div_add_mod (idx.1 - 2 * n) (jetDim n)
      rw [mul_comm] at hdm; omega)
    rw [hidx, augSysJetLp_idxFiber]
    exact augJetLp_memBesov_top hr hnot (hu_real b) (hu_reg b) (idxFiber ℓ)

/-- Nonlinear 2nd-order system operator `F_a(x, u, ∇u, D²u)` (`a : Fin N`). -/
def nonlinearSys2 {n N : ℕ}
    (F : Fin N → (Fin n → ℝ) → (Fin (sysJetDim n N) → ℝ) → ℝ)
    (hF : ∀ a : Fin N, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin n → ℝ) × (Fin (sysJetDim n N) → ℝ) => F a p.1 p.2))
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_reg : ∀ b : Fin N, MemBesov (2 + r) ∞ ∞ (u b)) : VecPeriodicDist n N := fun a =>
  compDist (periodicLift (F a)) (contDiff_periodicLift (hF a)).continuous
    (augSysJetLp hr hnot hu_real hu_reg)

/-- Exact 2nd-order linearized matrix symbol `A ∈ Γ^2_r(𝕋ⁿ; ℂ^{N × N})` of `F(x, u, ∇u, D²u)`. -/
def linearizedMatSymbol2 {n N : ℕ}
    (F : Fin N → (Fin n → ℝ) → (Fin (sysJetDim n N) → ℝ) → ℝ)
    (hF : ∀ a : Fin N, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin n → ℝ) × (Fin (sysJetDim n N) → ℝ) => F a p.1 p.2))
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_reg : ∀ b : Fin N, MemBesov (2 + r) ∞ ∞ (u b)) : MatrixSymbol n N 2 r :=
  fun a b =>
    let Flift := periodicLift (F a)
    let hFlift := contDiff_periodicLift (hF a)
    let v := augSysJetLp hr hnot hu_real hu_reg
    let hv := augSysJetLp_memBesov_top hr hnot hu_real hu_reg
    let coeff : Fin (jetDim n) → MetivierSpace n r := fun ℓ =>
      metivierCompNotNat (contDiff_partialCoord (idxFiber (idxSysJet b ℓ)) hFlift) hr hnot v hv
    let hessSum : SymbolClass n 2 r :=
      symFinsetSum Finset.univ fun p : Fin n × Fin n => symQuadXi p.1 p.2 (coeff (idxHess p.1 p.2))
    let gradSum : SymbolClass n 2 r :=
      symFinsetSum Finset.univ fun j : Fin n =>
        symWeakenOrder (by norm_num : (1 : ℝ) ≤ 2) (symLinearXi j (coeff (idxGrad j)))
    let valTerm : SymbolClass n 2 r :=
      symWeakenOrder (by norm_num : (0 : ℝ) ≤ 2) (symOfSpatial (coeff (idxVal n)))
    symAdd (symAdd hessSum gradSum) valTerm

/-- Pointwise real 2-jet vector of `u : VecPeriodicDist n N` at `x : Fin n → ℝ`. -/
def sysJetAt {n N : ℕ} {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_reg : ∀ b : Fin N, MemBesov (2 + r) ∞ ∞ (u b)) (x : Fin n → ℝ) :
    Fin (sysJetDim n N) → ℝ :=
  flattenSysJet fun b ℓ => realC2JetCont hr hnot (hu_real b) (hu_reg b) ℓ (torusMk x)

/-- **Uniform ellipticity of a nonlinear 2nd-order system** along a real `u ∈ (B^{2+r}_{∞,∞})^N`:
there exists `c > 0` such that the principal symbol matrix
`H_{a b}(x, ξ) = ∑_{j, k} (∂_{p_{b, jk}} F_a)(x, u, ∇u, D²u) ξ_j ξ_k` satisfies
`c ‖ξ‖^{2 N} ≤ |det H(x, ξ)|` for all `x ∈ ℝⁿ` and `ξ ∈ ℝⁿ`. -/
def IsEllipticNonlinearSys2 {n N : ℕ}
    (F : Fin N → (Fin n → ℝ) → (Fin (sysJetDim n N) → ℝ) → ℝ)
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_reg : ∀ b : Fin N, MemBesov (2 + r) ∞ ∞ (u b)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (x : Fin n → ℝ) (ξ : EuclideanSpace ℝ (Fin n)),
    c * ‖ξ‖ ^ (2 * N) ≤
      ‖(Matrix.of fun a b : Fin N =>
        ∑ j : Fin n, ∑ k : Fin n,
          ((partialCoord (idxSysJet b (idxHess j k)) (F a x)
            (sysJetAt hr hnot hu_real hu_reg x) * ξ j * ξ k : ℝ) : ℂ)).det‖

/-- `linearizedMatSymbol2` is uniformly elliptic in `Γ^2_r(𝕋ⁿ; ℂ^{N × N})` whenever `F` is
uniformly elliptic along `u`. -/
theorem isEllipticMatrixSymbol_linearizedMatSymbol2 {n N : ℕ}
    (F : Fin N → (Fin n → ℝ) → (Fin (sysJetDim n N) → ℝ) → ℝ)
    (hF : ∀ a : Fin N, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin n → ℝ) × (Fin (sysJetDim n N) → ℝ) => F a p.1 p.2))
    (hper : ∀ (a : Fin N) (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (sysJetDim n N) → ℝ),
      F a (fun i => x i + (m i : ℝ)) y = F a x y)
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_reg : ∀ b : Fin N, MemBesov (2 + r) ∞ ∞ (u b))
    (hell : IsEllipticNonlinearSys2 F hr hnot hu_real hu_reg) :
    ∃ c' R₀ : ℝ, IsEllipticMatrixSymbol hr
      (linearizedMatSymbol2 F hF hr hnot hu_real hu_reg) c' R₀ := by
  obtain ⟨c, hc_pos, hcell⟩ := hell
  let v := augSysJetLp hr hnot hu_real hu_reg
  let hv := augSysJetLp_memBesov_top hr hnot hu_real hu_reg
  let coeff (a b : Fin N) (ℓ : Fin (jetDim n)) : MetivierSpace n r :=
    metivierCompNotNat (contDiff_partialCoord (idxFiber (idxSysJet b ℓ))
      (contDiff_periodicLift (hF a))) hr hnot v hv
  have hcoeff_C : ∀ (a b : Fin N) (ℓ : Fin (jetDim n)) (x : Fin n → ℝ),
      metivierToContinuous n hr (coeff a b ℓ) (torusMk x) =
        ((partialCoord (idxSysJet b ℓ) (F a x) (sysJetAt hr hnot hu_real hu_reg x) : ℝ) : ℂ) :=
    fun a b ℓ x => by
      let Flift := periodicLift (F a); let hFlift := contDiff_periodicLift (hF a)
      let g_cont : C(Torus n, ℂ) :=
        ⟨fun t => ((partialCoord (idxFiber (idxSysJet b ℓ)) Flift (fun idx =>
            if h : idx.1 < 2 * n then
              if idx.1 % 2 = 0 then cosCont ⟨idx.1 / 2, by omega⟩ t
              else sinCont ⟨idx.1 / 2, by omega⟩ t
            else
              have hD : 0 < jetDim n := by unfold jetDim; omega
              let q := idx.1 - 2 * n
              let b' : Fin N := ⟨q / jetDim n, Nat.div_lt_of_lt_mul
                (lt_of_lt_of_eq (by
                  have h2 : idx.1 < 2 * n + N * jetDim n := idx.2; dsimp only [q]; omega)
                  (Nat.mul_comm N (jetDim n)))⟩
              let ℓ' : Fin (jetDim n) := ⟨q % jetDim n, Nat.mod_lt q hD⟩
              realC2JetCont hr hnot (hu_real b') (hu_reg b') ℓ' t) : ℝ) : ℂ),
          Complex.continuous_ofReal.comp ((contDiff_partialCoord _ hFlift).continuous.comp
            (continuous_pi fun idx => by
              split_ifs
              · exact (cosCont _).continuous
              · exact (sinCont _).continuous
              · exact (realC2JetCont _ _ _ _ _).continuous))⟩
      have hEq : metivierToContinuous n hr (coeff a b ℓ) = g_cont := by
        apply continuousToDist_injective n
        rw [continuousToDist_metivierToContinuous hr (coeff a b ℓ)]
        apply (PeriodicDist.distFourierEquiv n).injective; ext m
        change PeriodicDist.fourierCoeff n (compDist _ _ v) m =
          PeriodicDist.fourierCoeff n (continuousToDist n g_cont) m
        rw [compDist, fourierCoeff_lpToDist, fourierCoeff_continuousToDist]
        have hae : ∀ᵐ t ∂(torusMeasure n), ∀ idx : Fin (2 * n + sysJetDim n N),
            (v idx : Torus n → ℝ) t =
              if h : idx.1 < 2 * n then
                if idx.1 % 2 = 0 then cosCont ⟨idx.1 / 2, by omega⟩ t
                else sinCont ⟨idx.1 / 2, by omega⟩ t
              else
                have hD : 0 < jetDim n := by unfold jetDim; omega
                let q := idx.1 - 2 * n
                let b' : Fin N := ⟨q / jetDim n, Nat.div_lt_of_lt_mul
                  (lt_of_lt_of_eq (by
                    have h2 : idx.1 < 2 * n + N * jetDim n := idx.2; dsimp only [q]; omega)
                    (Nat.mul_comm N (jetDim n)))⟩
                let ℓ' : Fin (jetDim n) := ⟨q % jetDim n, Nat.mod_lt q hD⟩
                realC2JetCont hr hnot (hu_real b') (hu_reg b') ℓ' t := by
          rw [ae_all_iff]; intro idx; unfold v augSysJetLp
          split_ifs <;> exact MemLp.coeFn_toLp _
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_compFun
          (contDiff_partialCoord _ hFlift).continuous v), hae] with t h1 h2
        dsimp only [compLp]; rw [h1]; dsimp only [compFun, g_cont]
        congr 1; congr 1; congr 1; ext idx; exact h2 idx
      rw [hEq]
      have hvec : (fun idx : Fin (2 * n + sysJetDim n N) =>
          if h : idx.1 < 2 * n then
            if idx.1 % 2 = 0 then cosCont ⟨idx.1 / 2, by omega⟩ (torusMk x)
            else sinCont ⟨idx.1 / 2, by omega⟩ (torusMk x)
          else
            have hD : 0 < jetDim n := by unfold jetDim; omega
            let q := idx.1 - 2 * n
            let b' : Fin N := ⟨q / jetDim n, Nat.div_lt_of_lt_mul
              (lt_of_lt_of_eq (by
                have h2 : idx.1 < 2 * n + N * jetDim n := idx.2; dsimp only [q]; omega)
                (Nat.mul_comm N (jetDim n)))⟩
            let ℓ' : Fin (jetDim n) := ⟨q % jetDim n, Nat.mod_lt q hD⟩
            realC2JetCont hr hnot (hu_real b') (hu_reg b') ℓ' (torusMk x)) =
          liftArg x (sysJetAt hr hnot hu_real hu_reg x) := by
        ext idx; unfold liftArg
        split_ifs
        · exact cosCont_torusMk _ x
        · exact sinCont_torusMk _ x
        · rfl
      change ((partialCoord _ Flift _ : ℝ) : ℂ) = _
      rw [hvec]; congr 1
      exact partialCoord_periodicLift_eq (hF a) (hper a) x _ (idxSysJet b ℓ)
  set K_h : ℝ := ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin n, ∑ k : Fin n,
    ‖metivierToContinuous n hr (coeff a b (idxHess j k))‖
  set K_l : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    ((∑ j : Fin n, ‖metivierToContinuous n hr (coeff a b (idxGrad j))‖) +
      ‖metivierToContinuous n hr (coeff a b (idxVal n))‖)
  set M_tot : ℝ := max 1 (K_h + K_l)
  set K_lip : ℝ := (Nat.factorial N : ℝ) * (N : ℝ) * M_tot ^ N * K_l
  set R₀ : ℝ := max 1 (2 * K_lip / c + 1)
  refine ⟨c / 2, R₀, half_pos hc_pos, le_max_left 1 _, fun ξ hξ t => ?_⟩
  obtain ⟨x, rfl⟩ := torusMk_surjective n t
  have hξ_ge1 : (1 : ℝ) ≤ ‖ξ‖ := (le_max_left 1 _).trans hξ
  have hξ_pos : 0 < ‖ξ‖ := by linarith
  set lam : ℝ := (‖ξ‖ ^ 2)⁻¹
  have hlam_pos : 0 < lam := by positivity
  let A_mat : Matrix (Fin N) (Fin N) ℂ :=
    matEvalAt hr (fun a b => (linearizedMatSymbol2 F hF hr hnot hu_real hu_reg a b).val ξ)
      (torusMk x)
  let H_mat : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b =>
    -(∑ j : Fin n, ∑ k : Fin n,
      ((ξ j * ξ k : ℝ) : ℂ) * metivierToContinuous n hr (coeff a b (idxHess j k)) (torusMk x))
  have hH_det : c * ‖ξ‖ ^ (2 * N) ≤ ‖H_mat.det‖ := by
    have hneg : H_mat = -(Matrix.of fun a b => ∑ j : Fin n, ∑ k : Fin n,
        ((partialCoord (idxSysJet b (idxHess j k)) (F a x)
          (sysJetAt hr hnot hu_real hu_reg x) * ξ j * ξ k : ℝ) : ℂ)) := by
      ext a b; simp only [H_mat, Matrix.neg_apply, Matrix.of_apply, hcoeff_C]
      congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_mul]; congr 1; ring
    rw [hneg, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hcell x ξ
  have hA_entry : ∀ a b : Fin N, A_mat a b = H_mat a b +
      ((∑ j : Fin n, (Complex.I * (ξ j : ℂ)) *
          metivierToContinuous n hr (coeff a b (idxGrad j)) (torusMk x)) +
        metivierToContinuous n hr (coeff a b (idxVal n)) (torusMk x)) := fun a b => by
    change metivierToContinuous n hr
      ((∑ p : Fin n × Fin n, (-((ξ p.1 * ξ p.2 : ℝ) : ℂ)) • coeff a b (idxHess p.1 p.2)) +
        (∑ j : Fin n, (Complex.I * (ξ j : ℂ)) • coeff a b (idxGrad j)) +
        coeff a b (idxVal n)) (torusMk x) = _
    simp only [map_add, map_sum, map_smul, ContinuousMap.add_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, neg_mul, Fintype.sum_prod_type,
      Finset.sum_neg_distrib, H_mat, Matrix.of_apply, add_assoc]
  have hH_bd : ∀ a b : Fin N, ‖(lam : ℂ) • H_mat a b‖ ≤ M_tot := fun a b => by
    rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    have h1 : ‖H_mat a b‖ ≤ ‖ξ‖ ^ 2 * ∑ j : Fin n, ∑ k : Fin n,
        ‖metivierToContinuous n hr (coeff a b (idxHess j k))‖ := by
      rw [show ‖H_mat a b‖ = ‖∑ j : Fin n, ∑ k : Fin n, _‖ from norm_neg _]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hjj : |ξ j| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
      have hkk : |ξ k| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ k
      calc |ξ j| * |ξ k| * ‖metivierToContinuous n hr (coeff a b (idxHess j k)) (torusMk x)‖
          ≤ (‖ξ‖ * ‖ξ‖) * ‖metivierToContinuous n hr (coeff a b (idxHess j k))‖ := by
            gcongr; exact ContinuousMap.norm_coe_le_norm _ _
        _ = _ := by ring
    have hsum_le : ∑ j : Fin n, ∑ k : Fin n,
        ‖metivierToContinuous n hr (coeff a b (idxHess j k))‖ ≤ K_h :=
      (Finset.single_le_sum
        (f := fun b' : Fin N => ∑ j : Fin n, ∑ k : Fin n,
          ‖metivierToContinuous n hr (coeff a b' (idxHess j k))‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ b)).trans
        (Finset.single_le_sum
          (f := fun a' : Fin N => ∑ b' : Fin N, ∑ j : Fin n, ∑ k : Fin n,
            ‖metivierToContinuous n hr (coeff a' b' (idxHess j k))‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ a))
    calc lam * ‖H_mat a b‖ ≤ lam * (‖ξ‖ ^ 2 * K_h) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
            hlam_pos.le
      _ = K_h := by dsimp [lam]; field_simp [hξ_pos.ne']
      _ ≤ M_tot := (le_add_of_nonneg_right (by positivity)).trans (le_max_right 1 _)
  have hE_bd : ∀ a b : Fin N, ‖(lam : ℂ) • (A_mat a b - H_mat a b)‖ ≤ K_l / ‖ξ‖ := fun a b => by
    rw [hA_entry a b, add_sub_cancel_left, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hlam_pos.le]
    have h1 : ‖(∑ j : Fin n, (Complex.I * (ξ j : ℂ)) *
          metivierToContinuous n hr (coeff a b (idxGrad j)) (torusMk x)) +
        metivierToContinuous n hr (coeff a b (idxVal n)) (torusMk x)‖ ≤
        ‖ξ‖ * ((∑ j : Fin n, ‖metivierToContinuous n hr (coeff a b (idxGrad j))‖) +
          ‖metivierToContinuous n hr (coeff a b (idxVal n))‖) := by
      refine (norm_add_le _ _).trans ?_
      have hg : ‖∑ j : Fin n, (Complex.I * (ξ j : ℂ)) *
          metivierToContinuous n hr (coeff a b (idxGrad j)) (torusMk x)‖ ≤
          ‖ξ‖ * ∑ j : Fin n, ‖metivierToContinuous n hr (coeff a b (idxGrad j))‖ := by
        refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact mul_le_mul (PiLp.norm_apply_le ξ j) (ContinuousMap.norm_coe_le_norm _ _)
          (norm_nonneg _) (norm_nonneg _)
      have hv0 : ‖metivierToContinuous n hr (coeff a b (idxVal n)) (torusMk x)‖ ≤
          ‖ξ‖ * ‖metivierToContinuous n hr (coeff a b (idxVal n))‖ :=
        (ContinuousMap.norm_coe_le_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) hξ_ge1)
      linarith
    have hkl : (∑ j : Fin n, ‖metivierToContinuous n hr (coeff a b (idxGrad j))‖) +
        ‖metivierToContinuous n hr (coeff a b (idxVal n))‖ ≤ K_l :=
      (Finset.single_le_sum
        (f := fun b' : Fin N =>
          (∑ j : Fin n, ‖metivierToContinuous n hr (coeff a b' (idxGrad j))‖) +
            ‖metivierToContinuous n hr (coeff a b' (idxVal n))‖)
        (fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ b)).trans
        (Finset.single_le_sum
          (f := fun a' : Fin N => ∑ b' : Fin N,
            ((∑ j : Fin n, ‖metivierToContinuous n hr (coeff a' b' (idxGrad j))‖) +
              ‖metivierToContinuous n hr (coeff a' b' (idxVal n))‖))
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
          (Finset.mem_univ a))
    calc lam * _ ≤ lam * (‖ξ‖ * K_l) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hkl (norm_nonneg _)))
            hlam_pos.le
      _ = K_l / ‖ξ‖ := by dsimp [lam]; field_simp [hξ_pos.ne']
  have hA_bd : ∀ a b : Fin N, ‖(lam : ℂ) • A_mat a b‖ ≤ M_tot := fun a b => by
    have hsplit : (lam : ℂ) • A_mat a b =
        (lam : ℂ) • H_mat a b + (lam : ℂ) • (A_mat a b - H_mat a b) := by
      rw [← smul_add, add_sub_cancel]
    have hh1 : ‖(lam : ℂ) • H_mat a b‖ ≤ K_h := by
      -- reuse bound directly
      rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
      have h1 : ‖H_mat a b‖ ≤ ‖ξ‖ ^ 2 * K_h := by
        rw [show ‖H_mat a b‖ = ‖∑ j : Fin n, ∑ k : Fin n, _‖ from norm_neg _]
        refine (norm_sum_le _ _).trans ?_
        have hsum_le : ∑ j : Fin n, ∑ k : Fin n,
            ‖metivierToContinuous n hr (coeff a b (idxHess j k))‖ ≤ K_h :=
          (Finset.single_le_sum
            (f := fun b' : Fin N => ∑ j : Fin n, ∑ k : Fin n,
              ‖metivierToContinuous n hr (coeff a b' (idxHess j k))‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (Finset.mem_univ b)).trans
            (Finset.single_le_sum
              (f := fun a' : Fin N => ∑ b' : Fin N, ∑ j : Fin n, ∑ k : Fin n,
                ‖metivierToContinuous n hr (coeff a' b' (idxHess j k))‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (Finset.mem_univ a))
        calc _ ≤ ‖ξ‖ ^ 2 * ∑ j : Fin n, ∑ k : Fin n,
                ‖metivierToContinuous n hr (coeff a b (idxHess j k))‖ := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
              refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have hjj : |ξ j| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
              have hkk : |ξ k| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ k
              calc |ξ j| * |ξ k| *
                    ‖metivierToContinuous n hr (coeff a b (idxHess j k)) (torusMk x)‖
                  ≤ (‖ξ‖ * ‖ξ‖) * ‖metivierToContinuous n hr (coeff a b (idxHess j k))‖ := by
                    gcongr; exact ContinuousMap.norm_coe_le_norm _ _
                _ = ‖ξ‖ ^ 2 * ‖metivierToContinuous n hr (coeff a b (idxHess j k))‖ := by ring
          _ ≤ ‖ξ‖ ^ 2 * K_h := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      calc lam * ‖H_mat a b‖ ≤ lam * (‖ξ‖ ^ 2 * K_h) := mul_le_mul_of_nonneg_left h1 hlam_pos.le
        _ = K_h := by dsimp [lam]; field_simp [hξ_pos.ne']
    have he1 : ‖(lam : ℂ) • (A_mat a b - H_mat a b)‖ ≤ K_l :=
      (hE_bd a b).trans (div_le_self (by positivity) hξ_ge1)
    rw [hsplit]
    exact ((norm_add_le _ _).trans (add_le_add hh1 he1)).trans (le_max_right 1 _)
  have hlip := norm_det_sub_det_le ((lam : ℂ) • A_mat) ((lam : ℂ) • H_mat)
    (δ := K_l / ‖ξ‖) (le_max_left 1 _) (by positivity) hA_bd hH_bd fun a b => by
      simp only [Matrix.smul_apply, ← smul_sub]
      exact hE_bd a b
  have hdet_diff : ‖((lam : ℂ) • A_mat).det - ((lam : ℂ) • H_mat).det‖ ≤ c / 2 := by
    refine hlip.trans ?_
    have hrew : (Nat.factorial N : ℝ) * (N : ℝ) * M_tot ^ N * (K_l / ‖ξ‖) = K_lip / ‖ξ‖ := by
      dsimp only [K_lip]; ring
    rw [hrew, div_le_iff₀ hξ_pos]
    have hR : 2 * K_lip / c ≤ ‖ξ‖ := by linarith [(le_max_right 1 _).trans hξ]
    have hmul := mul_le_mul_of_nonneg_left hR hc_pos.le
    rw [show c * (2 * K_lip / c) = 2 * K_lip by field_simp [hc_pos.ne']] at hmul
    linarith
  have hH_sc : c ≤ ‖((lam : ℂ) • H_mat).det‖ := by
    rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hlam_pos.le]
    have h1 := mul_le_mul_of_nonneg_left hH_det (pow_nonneg hlam_pos.le N)
    have hcancel : lam ^ N * (c * ‖ξ‖ ^ (2 * N)) = c := by
      dsimp only [lam]; rw [inv_pow, ← pow_mul]; field_simp [hξ_pos.ne']
    rwa [hcancel] at h1
  have hA_sc : c / 2 ≤ ‖((lam : ℂ) • A_mat).det‖ := by
    have htri := norm_sub_norm_le ((lam : ℂ) • H_mat).det ((lam : ℂ) • A_mat).det
    rw [norm_sub_rev] at htri; linarith
  have hres := mul_le_mul_of_nonneg_left hA_sc (pow_nonneg (sq_nonneg ‖ξ‖) N)
  rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hlam_pos.le, ← mul_assoc] at hres
  have hcancel : (‖ξ‖ ^ 2) ^ N * lam ^ N = 1 := by
    dsimp only [lam]; rw [inv_pow]; field_simp [hξ_pos.ne']
  rw [hcancel, one_mul, show (‖ξ‖ ^ 2) ^ N = ‖ξ‖ ^ ((N : ℝ) * 2) by
    rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring] at hres
  simpa only [mul_comm (‖ξ‖ ^ ((N : ℝ) * 2))] using hres

/-! ### 3. Paralinearization and Bony bootstrap for nonlinear 2nd-order elliptic systems -/

/-- Exact operator equality `(T_A u)_a = ∑_{b, ℓ} T_{∂_{b,ℓ} F_a} (u_{b,ℓ})`. -/
private theorem matParaOp_linearizedMatSymbol2_eq {n N : ℕ}
    (F : Fin N → (Fin n → ℝ) → (Fin (sysJetDim n N) → ℝ) → ℝ)
    (hF : ∀ a : Fin N, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin n → ℝ) × (Fin (sysJetDim n N) → ℝ) => F a p.1 p.2))
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_reg : ∀ b : Fin N, MemBesov (2 + r) ∞ ∞ (u b)) (a : Fin N) :
    matParaOp hr (linearizedMatSymbol2 F hF hr hnot hu_real hu_reg) u a =
      ∑ b : Fin N, ∑ ℓ : Fin (jetDim n),
        paraproduct
          (compDist (partialCoord (idxFiber (idxSysJet b ℓ)) (periodicLift (F a)))
            (contDiff_partialCoord _ (contDiff_periodicLift (hF a))).continuous
            (augSysJetLp hr hnot hu_real hu_reg))
          (realLpToDist (augSysJetLp hr hnot hu_real hu_reg (idxFiber (idxSysJet b ℓ)))) := by
  rw [matParaOp_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  let Flift := periodicLift (F a); let hFlift := contDiff_periodicLift (hF a)
  let v := augSysJetLp hr hnot hu_real hu_reg
  let hv := augSysJetLp_memBesov_top hr hnot hu_real hu_reg
  let coeff : Fin (jetDim n) → MetivierSpace n r := fun ℓ =>
    metivierCompNotNat (contDiff_partialCoord (idxFiber (idxSysJet b ℓ)) hFlift) hr hnot v hv
  let T : Fin (jetDim n) → PeriodicDist n := fun ℓ =>
    paraproduct (coeff ℓ).toDist (realLpToDist (v (idxFiber (idxSysJet b ℓ))))
  have hsum_para : ∀ {ι : Type} [Fintype ι] (g : ι → SymbolClass n 2 r),
      paraOp hr (symFinsetSum Finset.univ g) (u b) = ∑ i : ι, paraOp hr (g i) (u b) := fun g => by
    have h := paraOp_eq_sum_of_val_toDist_eq hr (symFinsetSum Finset.univ g) Finset.univ
      (fun _ => 2) (fun _ => r) (fun _ _ => hr) g (fun ξ => symFinsetSum_val_toDist _ g ξ) (u b)
    rw [h, Finset.sum_attach Finset.univ (fun i => paraOp hr (g i) (u b))]
  have hsym_lin : ∀ (j : Fin n) (f : MetivierSpace n r),
      paraOp hr (symLinearXi j f) (u b) =
        paraproduct f.toDist (PeriodicDist.distDeriv (Pi.single j 1) (u b)) := fun j f => by
    rw [← paraOp_symOfSpatial_eq_paraproduct hr f]
    apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
    change PeriodicDist.fourierCoeff n (paraOp hr _ _) ξm =
      PeriodicDist.fourierCoeff n (paraOp hr _ _) ξm
    rw [fourierCoeff_paraOp, fourierCoeff_paraOp]; unfold paraOpCoeff
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ2 := (Finset.mem_Icc.mp hℓ).1
    rw [fourierCoeff_paraBlockSmooth _ hℓ2, fourierCoeff_paraBlockSmooth _ hℓ2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PeriodicDist.fourierCoeff_distDeriv]
    have hsym : fourierDerivSymbol (Pi.single j 1) k =
        Complex.I * (((((2 * Real.pi) • freqToEuc k) j : ℝ) : ℂ)) := by
      unfold fourierDerivSymbol; rw [Finset.prod_eq_single j]
      · simp [Pi.single_eq_same, freqToEuc, freqToReal]; ring
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hv1 : ((symLinearXi j f).val ((2 * Real.pi) • freqToEuc k)).toDist =
        (Complex.I * (((((2 * Real.pi) • freqToEuc k) j : ℝ) : ℂ))) • f.toDist := rfl
    rw [hv1, map_smul, hsym]
    change (dyadicBump ℓ (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n (u b) k *
        ((dyadicLowBump (ℓ - 2) (freqToEuc (ξm - k)) : ℂ) *
          ((Complex.I * (((((2 * Real.pi) • freqToEuc k) j : ℝ) : ℂ))) *
            PeriodicDist.fourierCoeff n f.toDist (ξm - k))) =
      (dyadicBump ℓ (freqToEuc k) : ℂ) *
        ((Complex.I * (((((2 * Real.pi) • freqToEuc k) j : ℝ) : ℂ))) *
          PeriodicDist.fourierCoeff n (u b) k) *
        ((dyadicLowBump (ℓ - 2) (freqToEuc (ξm - k)) : ℂ) *
          PeriodicDist.fourierCoeff n f.toDist (ξm - k))
    ring
  have hsym_quad : ∀ (j k : Fin n) (f : MetivierSpace n r),
      paraOp hr (symQuadXi j k f) (u b) =
        paraproduct f.toDist (PeriodicDist.distDeriv (Pi.single j 1 + Pi.single k 1) (u b)) :=
    fun j k f => by
      rw [← paraOp_symOfSpatial_eq_paraproduct hr f]
      apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
      change PeriodicDist.fourierCoeff n (paraOp hr _ _) ξm =
        PeriodicDist.fourierCoeff n (paraOp hr _ _) ξm
      rw [fourierCoeff_paraOp, fourierCoeff_paraOp]; unfold paraOpCoeff
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ2 := (Finset.mem_Icc.mp hℓ).1
      rw [fourierCoeff_paraBlockSmooth _ hℓ2, fourierCoeff_paraBlockSmooth _ hℓ2]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [PeriodicDist.fourierCoeff_distDeriv]
      have hsingle : ∀ p : Fin n, fourierDerivSymbol (Pi.single p 1) m =
          Complex.I * (((((2 * Real.pi) • freqToEuc m) p : ℝ) : ℂ)) := fun p => by
        unfold fourierDerivSymbol; rw [Finset.prod_eq_single p]
        · simp [Pi.single_eq_same, freqToEuc, freqToReal]; ring
        · intro i _ hip; simp [Pi.single_eq_of_ne hip]
        · intro h; exact absurd (Finset.mem_univ p) h
      have hsym : fourierDerivSymbol (Pi.single j 1 + Pi.single k 1) m =
          -(((((2 * Real.pi) • freqToEuc m) j * ((2 * Real.pi) • freqToEuc m) k : ℝ) : ℂ)) := by
        have hm : fourierDerivSymbol (Pi.single j 1 + Pi.single k 1) m =
            fourierDerivSymbol (Pi.single j 1) m * fourierDerivSymbol (Pi.single k 1) m := by
          unfold fourierDerivSymbol; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
        rw [hm, hsingle j, hsingle k, Complex.ofReal_mul]
        set xj : ℂ := ((((2 * Real.pi) • freqToEuc m) j : ℝ) : ℂ)
        set xk : ℂ := ((((2 * Real.pi) • freqToEuc m) k : ℝ) : ℂ)
        calc Complex.I * xj * (Complex.I * xk) = Complex.I ^ 2 * (xj * xk) := by ring
          _ = -(xj * xk) := by rw [Complex.I_sq]; ring
      have hv1 : ((symQuadXi j k f).val ((2 * Real.pi) • freqToEuc m)).toDist =
          (-(((((2 * Real.pi) • freqToEuc m) j *
            ((2 * Real.pi) • freqToEuc m) k : ℝ) : ℂ))) • f.toDist := rfl
      rw [hv1, map_smul, hsym]
      change (dyadicBump ℓ (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n (u b) m *
          ((dyadicLowBump (ℓ - 2) (freqToEuc (ξm - m)) : ℂ) *
            ((-(((((2 * Real.pi) • freqToEuc m) j *
              ((2 * Real.pi) • freqToEuc m) k : ℝ) : ℂ))) *
              PeriodicDist.fourierCoeff n f.toDist (ξm - m))) =
        (dyadicBump ℓ (freqToEuc m) : ℂ) *
          ((-(((((2 * Real.pi) • freqToEuc m) j *
            ((2 * Real.pi) • freqToEuc m) k : ℝ) : ℂ))) *
            PeriodicDist.fourierCoeff n (u b) m) *
          ((dyadicLowBump (ℓ - 2) (freqToEuc (ξm - m)) : ℂ) *
            PeriodicDist.fourierCoeff n f.toDist (ξm - m))
      ring
  unfold linearizedMatSymbol2; dsimp only
  rw [paraOp_add_eq, paraOp_add_eq, hsum_para (ι := Fin n × Fin n), hsum_para (ι := Fin n)]
  have hhess : ∑ p : Fin n × Fin n, paraOp hr (symQuadXi p.1 p.2 (coeff (idxHess p.1 p.2)))
      (u b) = ∑ p : Fin n × Fin n, T (idxHess p.1 p.2) :=
    Finset.sum_congr rfl fun p _ => by
      dsimp only [T]
      rw [hsym_quad p.1 p.2, show v (idxFiber (idxSysJet b (idxHess p.1 p.2))) =
        augJetLp hr hnot (hu_real b) (hu_reg b) (idxFiber (idxHess p.1 p.2)) from
          augSysJetLp_idxFiber hr hnot hu_real hu_reg b _,
        realLpToDist_augJet_idxHess]
  have hgrad : ∑ j : Fin n, paraOp hr (symWeakenOrder (by norm_num : (1 : ℝ) ≤ 2)
      (symLinearXi j (coeff (idxGrad j)))) (u b) = ∑ j : Fin n, T (idxGrad j) :=
    Finset.sum_congr rfl fun j _ => by
      dsimp only [T]
      rw [paraOp_eq_of_val_toDist_eq hr hr
            (symWeakenOrder (by norm_num : (1 : ℝ) ≤ 2) (symLinearXi j (coeff (idxGrad j))))
            (symLinearXi j (coeff (idxGrad j))) (fun _ => rfl), hsym_lin j,
        show v (idxFiber (idxSysJet b (idxGrad j))) =
          augJetLp hr hnot (hu_real b) (hu_reg b) (idxFiber (idxGrad j)) from
          augSysJetLp_idxFiber hr hnot hu_real hu_reg b _,
        realLpToDist_augJet_idxGrad]
  have hval : paraOp hr (symWeakenOrder (by norm_num : (0 : ℝ) ≤ 2)
      (symOfSpatial (coeff (idxVal n)))) (u b) = T (idxVal n) := by
    dsimp only [T]
    rw [paraOp_eq_of_val_toDist_eq hr hr
          (symWeakenOrder (by norm_num : (0 : ℝ) ≤ 2) (symOfSpatial (coeff (idxVal n))))
          (symOfSpatial (coeff (idxVal n))) (fun _ => rfl),
      paraOp_symOfSpatial_eq_paraproduct hr,
      show v (idxFiber (idxSysJet b (idxVal n))) =
        augJetLp hr hnot (hu_real b) (hu_reg b) (idxFiber (idxVal n)) from
        augSysJetLp_idxFiber hr hnot hu_real hu_reg b _,
      realLpToDist_augJet_idxVal]
  rw [hhess, hgrad, hval]
  let S_val : Finset (Fin (jetDim n)) := {idxVal n}
  let S_grad : Finset (Fin (jetDim n)) := Finset.univ.image idxGrad
  let S_hess : Finset (Fin (jetDim n)) := Finset.univ.image fun p : Fin n × Fin n =>
    idxHess p.1 p.2
  have hdisj1 : Disjoint S_hess S_grad := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2
    simp only [S_hess, S_grad, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨⟨j, k⟩, rfl⟩; rcases h2 with ⟨i, hi⟩
    have hv := congrArg Fin.val hi; simp only [idxGrad, idxHess] at hv; omega
  have hdisj2 : Disjoint (S_hess ∪ S_grad) S_val := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2
    simp only [S_val, Finset.mem_singleton] at h2; subst h2
    simp only [Finset.mem_union, S_hess, S_grad, Finset.mem_image, Finset.mem_univ, true_and] at h1
    rcases h1 with ⟨⟨j, k⟩, hE⟩ | ⟨i, hE⟩
    · have hv := congrArg Fin.val hE; simp only [idxVal, idxHess] at hv; omega
    · have hv := congrArg Fin.val hE; simp only [idxVal, idxGrad] at hv; omega
  have huniv : (Finset.univ : Finset (Fin (jetDim n))) = (S_hess ∪ S_grad) ∪ S_val := by
    ext ℓ; simp only [Finset.mem_univ, true_iff, Finset.mem_union, S_hess, S_grad, S_val,
      Finset.mem_image, Finset.mem_singleton, true_and]
    by_cases h0 : ℓ.1 = 0
    · right; ext; simp [idxVal, h0]
    · by_cases h1 : ℓ.1 < 1 + n
      · left; right; exact ⟨⟨ℓ.1 - 1, by omega⟩, by ext; simp [idxGrad]; omega⟩
      · left; left
        have hn : 0 < n := by
          by_contra h0n; push Not at h0n
          have hn0 : n = 0 := by omega
          have := ℓ.2; subst hn0; simp [jetDim] at this; omega
        set q := ℓ.1 - (1 + n)
        have hq : q < n * n := by have := ℓ.2; unfold jetDim at this; omega
        refine ⟨(⟨q / n, Nat.div_lt_of_lt_mul hq⟩, ⟨q % n, Nat.mod_lt q hn⟩), ?_⟩
        ext; simp only [idxHess]; have := Nat.div_add_mod q n; rw [mul_comm] at this; omega
  have hinj_grad : Function.Injective (idxGrad (n := n)) := fun i₁ i₂ h =>
    Fin.ext (by have := congrArg Fin.val h; simp only [idxGrad] at this; omega)
  have hinj_hess : Function.Injective (fun p : Fin n × Fin n => idxHess p.1 p.2) :=
    fun ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h => by
      have hv := congrArg Fin.val h; simp only [idxHess] at hv
      have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := j₁.2; omega)
      have hq : j₁.1 * n + k₁.1 = j₂.1 * n + k₂.1 := by omega
      have hj : j₁.1 = j₂.1 := by
        have h1 := congrArg (· / n) hq
        rw [mul_comm j₁.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt k₁.2, add_zero,
          mul_comm j₂.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt k₂.2, add_zero] at h1; exact h1
      have hk : k₁.1 = k₂.1 := by
        have h1 := congrArg (· % n) hq
        rw [mul_comm j₁.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt k₁.2,
          mul_comm j₂.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt k₂.2] at h1; exact h1
      exact Prod.ext (Fin.ext hj) (Fin.ext hk)
  rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
    Finset.sum_image (fun _ _ _ _ h => hinj_hess h),
    Finset.sum_image (fun _ _ _ _ h => hinj_grad h)]
  rfl

/-- Row-by-row paralinearization error for `nonlinearSys2` lies in `B^{s - 2 + r}_{p,q}`. -/
theorem nonlinearSys2_sub_matParaOp_memBesov {n N : ℕ}
    (F : Fin N → (Fin n → ℝ) → (Fin (sysJetDim n N) → ℝ) → ℝ)
    (hF : ∀ a : Fin N, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin n → ℝ) × (Fin (sysJetDim n N) → ℝ) => F a p.1 p.2))
    {s r : ℝ} (hs : 2 < s) (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_s : ∀ b : Fin N, MemBesov s p q (u b))
    (hu_reg : ∀ b : Fin N, MemBesov (2 + r) ∞ ∞ (u b)) (a : Fin N) :
    MemBesov (s - 2 + r) p q
      (nonlinearSys2 F hF hr hnot hu_real hu_reg a -
        matParaOp hr (linearizedMatSymbol2 F hF hr hnot hu_real hu_reg) u a) := by
  have _ : Fact (1 ≤ p) := ⟨hp⟩; have _ : Fact (1 ≤ q) := ⟨hq⟩
  let Flift := periodicLift (F a); have hFlift := contDiff_periodicLift (hF a)
  let F0 : (Fin (2 * n + sysJetDim n N) → ℝ) → ℝ := fun z => Flift z - Flift 0
  have hF0 : ContDiff ℝ (⊤ : ℕ∞) F0 := hFlift.sub contDiff_const
  let v := augSysJetLp hr hnot hu_real hu_reg
  have hv_top := augSysJetLp_memBesov_top hr hnot hu_real hu_reg
  have hcos_eq : ∀ i : Fin n, continuousToDist n ⟨fun t => (cosCont i t : ℂ),
      Complex.continuous_ofReal.comp (cosCont i).continuous⟩ = smoothToDist n (smoothCos i) :=
    fun i => by
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
        PeriodicDist.fourierCoeff n (smoothToDist n _) m
      rw [fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
      unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
      change ((cosCont i (torusMk x) : ℝ) : ℂ) = (smoothCos i).onTorus (torusMk x)
      rw [cosCont_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl
  have hsin_eq : ∀ i : Fin n, continuousToDist n ⟨fun t => (sinCont i t : ℂ),
      Complex.continuous_ofReal.comp (sinCont i).continuous⟩ = smoothToDist n (smoothSin i) :=
    fun i => by
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
        PeriodicDist.fourierCoeff n (smoothToDist n _) m
      rw [fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
      unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
      change ((sinCont i (torusMk x) : ℝ) : ℂ) = (smoothSin i).onTorus (torusMk x)
      rw [sinCont_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl
  have hv_s : ∀ idx : Fin (2 * n + sysJetDim n N), MemBesov (s - 2) p q (realLpToDist (v idx)) :=
    fun idx => by
      by_cases h1 : idx.1 < 2 * n
      · have hsame : v idx =
            if idx.1 % 2 = 0 then continuousRealToLp (cosCont ⟨idx.1 / 2, by omega⟩)
            else continuousRealToLp (sinCont ⟨idx.1 / 2, by omega⟩) := by
          unfold v augSysJetLp; simp only [h1, ↓reduceDIte]
        rw [hsame]; split_ifs
        · rw [realLpToDist_continuousRealToLp, hcos_eq]; exact memBesov_smoothToDist _ _ hp hq
        · rw [realLpToDist_continuousRealToLp, hsin_eq]; exact memBesov_smoothToDist _ _ hp hq
      · have hD : 0 < jetDim n := by unfold jetDim; omega
        let q0 := idx.1 - 2 * n
        have hq0 : q0 < N * jetDim n := by
          have h2 : idx.1 < 2 * n + N * jetDim n := idx.2; dsimp only [q0]; omega
        let b : Fin N := ⟨q0 / jetDim n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        let ℓ : Fin (jetDim n) := ⟨q0 % jetDim n, Nat.mod_lt q0 hD⟩
        have hidx : idx = idxFiber (idxSysJet b ℓ) := Fin.ext (by
          dsimp only [idxFiber, idxSysJet, b, ℓ, q0]
          have := Nat.div_add_mod (idx.1 - 2 * n) (jetDim n); rw [mul_comm] at this; omega)
        rw [hidx, show v (idxFiber (idxSysJet b ℓ)) =
            augJetLp hr hnot (hu_real b) (hu_reg b) (idxFiber ℓ) from
          augSysJetLp_idxFiber hr hnot hu_real hu_reg b ℓ]
        by_cases h0 : ℓ.1 = 0
        · rw [show ℓ = idxVal n from Fin.ext h0, realLpToDist_augJet_idxVal]
          exact (besovNorm_lt_s (by linarith : s - 2 < s) p hq hq _).trans_lt
            (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) (hu_s b))
        · by_cases hlt : ℓ.1 < 1 + n
          · let j : Fin n := ⟨ℓ.1 - 1, by omega⟩
            rw [show ℓ = idxGrad j from Fin.ext (by dsimp [idxGrad, j]; omega),
              realLpToDist_augJet_idxGrad]
            exact (besovNorm_lt_s (by linarith : s - 2 < s - 1) p hq hq _).trans_lt
              (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top)
                (memBesov_distDeriv_one hp hq (hu_s b) j))
          · have hn : 0 < n := by
              by_contra h0n; push Not at h0n
              have hn0 : n = 0 := by omega
              have := ℓ.2; subst hn0; simp [jetDim] at this; omega
            have hq_lt : ℓ.1 - (1 + n) < n * n := by have := ℓ.2; unfold jetDim at this; omega
            let j : Fin n := ⟨(ℓ.1 - (1 + n)) / n, Nat.div_lt_of_lt_mul hq_lt⟩
            let k : Fin n := ⟨(ℓ.1 - (1 + n)) % n, Nat.mod_lt _ hn⟩
            rw [show ℓ = idxHess j k from Fin.ext (by
              dsimp [idxHess, j, k]
              have := Nat.div_add_mod (ℓ.1 - (1 + n)) n; rw [mul_comm] at this; omega),
              realLpToDist_augJet_idxHess]
            exact memBesov_distDeriv_two hp hq (hu_s b) j k
  obtain ⟨C, _, _, hC⟩ := paralinearization_error_le (n := n) hF0 (sub_self _)
    (by linarith : 0 < s - 2) hr
  have herr_mem : MemBesov (s - 2 + r) p q (paralinearizationError F0 hF0 v) :=
    (hC v hv_top).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr fun idx _ => hv_s idx))
  have hpart_eq : ∀ idx, partialCoord idx F0 = partialCoord idx Flift := fun idx => funext fun z =>
    by unfold partialCoord F0; rw [((hFlift.differentiable (by simp)).differentiableAt.hasFDerivAt
      |>.sub_const (Flift 0)).fderiv]
  have h1_sm : (metivierOne n r).toDist =
      smoothToDist n ⟨fun _ => 1, contDiff_const, fun _ _ => rfl⟩ := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (metivierOne n r).toDist m =
      PeriodicDist.fourierCoeff n (smoothToDist n _) m
    rw [← continuousToDist_metivierToContinuous hr, metivierToContinuous_metivierOne hr,
      fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
    unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    obtain ⟨x, rfl⟩ := torusMk_surjective n t
    refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
    rw [SmoothPeriodic.onTorus_torusMk]; rfl
  have hconst_mem : MemBesov (s - 2 + r) p q ((Flift 0 : ℂ) • (metivierOne n r).toDist) := by
    unfold MemBesov; rw [besovNorm_smul (hq := hq), h1_sm]
    exact ENNReal.mul_lt_top eNorm_lt_top (memBesov_smoothToDist _ _ hp hq)
  let dummySum : PeriodicDist n :=
    ∑ i : Fin (2 * n), paraproduct
      (compDist (partialCoord ⟨i.1, by omega⟩ Flift)
        (contDiff_partialCoord ⟨i.1, by omega⟩ hFlift).continuous v)
      (realLpToDist (v ⟨i.1, by omega⟩))
  have hdummy_mem : MemBesov (s - 2 + r) p q dummySum := by
    have hsm : ∀ (S : Finset (Fin (2 * n))) (g : Fin (2 * n) → PeriodicDist n),
        (∀ i ∈ S, MemBesov (s - 2 + r) p q (g i)) → MemBesov (s - 2 + r) p q (∑ i ∈ S, g i) :=
      fun S g hg => by
        classical
        induction S using Finset.induction with
        | empty => simp [MemBesov, besovNorm_zero]
        | @insert x s' hx ih =>
          rw [Finset.sum_insert hx]
          exact (besovNorm_add_le _ hp hq _ _).trans_lt (ENNReal.add_lt_top.mpr
            ⟨hg x (Finset.mem_insert_self x s'),
              ih fun y hy => hg y (Finset.mem_insert_of_mem hy)⟩)
    refine hsm Finset.univ _ fun i _ => ?_
    have hpara := besovNorm_paraproduct_lp_le (s - 2 + r) (p := p) (p₁ := ∞) (p₂ := p) (q := q)
      hp hq (by simp) (compLp (partialCoord ⟨i.1, by omega⟩ Flift)
        (contDiff_partialCoord ⟨i.1, by omega⟩ hFlift).continuous v)
      (realLpToDist (v ⟨i.1, by omega⟩))
    have hvs : MemBesov (s - 2 + r) p q (realLpToDist (v ⟨i.1, by omega⟩)) := by
      have hsame : v ⟨i.1, by omega⟩ =
          if i.1 % 2 = 0 then continuousRealToLp (cosCont ⟨i.1 / 2, by omega⟩)
          else continuousRealToLp (sinCont ⟨i.1 / 2, by omega⟩) := by
        unfold v augSysJetLp; simp only [i.2, ↓reduceDIte]
      rw [hsame]; split_ifs
      · rw [realLpToDist_continuousRealToLp, hcos_eq]; exact memBesov_smoothToDist _ _ hp hq
      · rw [realLpToDist_continuousRealToLp, hsin_eq]; exact memBesov_smoothToDist _ _ hp hq
    exact hpara.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by unfold besovBandedConst; exact ENNReal.ofReal_lt_top)) (Lp.eLpNorm_lt_top _)) hvs)
  have hdecomp : nonlinearSys2 F hF hr hnot hu_real hu_reg a -
      matParaOp hr (linearizedMatSymbol2 F hF hr hnot hu_real hu_reg) u a =
      paralinearizationError F0 hF0 v + ((Flift 0 : ℂ) • (metivierOne n r).toDist) + dummySum := by
    rw [matParaOp_linearizedMatSymbol2_eq]
    unfold nonlinearSys2 paralinearizationError
    have hcomp_split : compDist Flift hFlift.continuous v =
        compDist F0 hF0.continuous v + (Flift 0 : ℂ) • (metivierOne n r).toDist := by
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (compDist Flift _ v) m =
        PeriodicDist.fourierCoeff n (compDist F0 _ v) m +
          (Flift 0 : ℂ) * PeriodicDist.fourierCoeff n (metivierOne n r).toDist m
      rw [compDist, compDist, fourierCoeff_lpToDist, fourierCoeff_lpToDist,
        show PeriodicDist.fourierCoeff n (metivierOne n r).toDist m =
          torusFourierCoeff n (1 : C(Torus n, ℂ)) m by
            rw [← fourierCoeff_continuousToDist, ← metivierToContinuous_metivierOne hr,
              continuousToDist_metivierToContinuous hr]]
      unfold torusFourierCoeff
      have hi1 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t •
          (compLp F0 hF0.continuous v : Torus n → ℂ) t) (torusMeasure n) :=
        ((Lp.memLp _).integrable le_top).bdd_mul (c := 1)
          (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
          (Eventually.of_forall fun t => le_of_eq (by simp [UnitAddTorus.mFourier, fourier_apply]))
      have hi2 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t •
          ((Flift 0 : ℂ) * (1 : C(Torus n, ℂ)) t)) (torusMeasure n) :=
        Continuous.integrable_of_hasCompactSupport
          ((UnitAddTorus.mFourier (-m)).continuous.smul
            (continuous_const.mul (1 : C(Torus n, ℂ)).continuous))
          (HasCompactSupport.of_compactSpace _)
      have hsm : (Flift 0 : ℂ) * ∫ t : Torus n, UnitAddTorus.mFourier (-m) t •
            (1 : C(Torus n, ℂ)) t =
          ∫ t : Torus n, UnitAddTorus.mFourier (-m) t •
            ((Flift 0 : ℂ) * (1 : C(Torus n, ℂ)) t) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun t => by simp [smul_eq_mul]; ring)
      rw [hsm, ← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_compFun hFlift.continuous v),
        MemLp.coeFn_toLp (memLp_compFun hF0.continuous v)] with t h1 h2
      dsimp only [compLp]; rw [h1, h2]; dsimp only [compFun, F0]
      simp only [ContinuousMap.one_apply, mul_one, smul_eq_mul, Complex.ofReal_sub]; ring
    have hsum_split : ∑ idx : Fin (2 * n + sysJetDim n N),
          paraproduct (compDist (partialCoord idx F0) (contDiff_partialCoord idx hF0).continuous v)
            (realLpToDist (v idx)) =
        dummySum + ∑ b : Fin N, ∑ ℓ : Fin (jetDim n),
          paraproduct (compDist (partialCoord (idxFiber (idxSysJet b ℓ)) Flift)
            (contDiff_partialCoord _ hFlift).continuous v)
            (realLpToDist (v (idxFiber (idxSysJet b ℓ)))) := by
      have hcongr : ∀ idx, compDist (partialCoord idx F0)
          (contDiff_partialCoord idx hF0).continuous v =
          compDist (partialCoord idx Flift) (contDiff_partialCoord idx hFlift).continuous v :=
        fun idx => by
          apply (PeriodicDist.distFourierEquiv n).injective; ext m
          change PeriodicDist.fourierCoeff n (compDist _ _ v) m =
            PeriodicDist.fourierCoeff n (compDist _ _ v) m
          rw [compDist, compDist, fourierCoeff_lpToDist, fourierCoeff_lpToDist]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_compFun
            (contDiff_partialCoord idx hF0).continuous v),
            MemLp.coeFn_toLp (memLp_compFun (contDiff_partialCoord idx hFlift).continuous v)]
            with t h1 h2
          dsimp only [compLp]; rw [h1, h2]; dsimp only [compFun]; rw [hpart_eq idx]
      simp_rw [hcongr]; rw [Fin.sum_univ_add]
      refine congrArg (dummySum + ·) ?_
      have hbij : ∑ k : Fin (sysJetDim n N),
          paraproduct (compDist (partialCoord (idxFiber k) Flift)
            (contDiff_partialCoord _ hFlift).continuous v) (realLpToDist (v (idxFiber k))) =
        ∑ p : Fin N × Fin (jetDim n),
          paraproduct (compDist (partialCoord (idxFiber (idxSysJet p.1 p.2)) Flift)
            (contDiff_partialCoord _ hFlift).continuous v)
            (realLpToDist (v (idxFiber (idxSysJet p.1 p.2)))) := by
        symm
        refine Fintype.sum_equiv
          { toFun := fun p => idxSysJet p.1 p.2
            invFun := fun k =>
              have hD : 0 < jetDim n := by unfold jetDim; omega
              have hk : k.1 < jetDim n * N :=
                lt_of_lt_of_eq k.2 (Nat.mul_comm N (jetDim n))
              (⟨k.1 / jetDim n, Nat.div_lt_of_lt_mul hk⟩,
               ⟨k.1 % jetDim n, Nat.mod_lt k.1 hD⟩)
            left_inv := fun ⟨b, ℓ⟩ => by
              have hD : 0 < jetDim n := by unfold jetDim; omega
              refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
              · change (b.1 * jetDim n + ℓ.1) / jetDim n = b.1
                rw [mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt ℓ.2, add_zero]
              · change (b.1 * jetDim n + ℓ.1) % jetDim n = ℓ.1
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.2]
            right_inv := fun k => Fin.ext (by
              have hdm := Nat.div_add_mod k.1 (jetDim n)
              dsimp only [idxSysJet]; rw [mul_comm] at hdm; exact hdm) }
          _ _ (fun _ => rfl)
      change ∑ k : Fin (sysJetDim n N),
          paraproduct (compDist (partialCoord (idxFiber k) Flift)
            (contDiff_partialCoord _ hFlift).continuous v) (realLpToDist (v (idxFiber k))) = _
      rw [hbij, Fintype.sum_prod_type]
    rw [hcomp_split, hsum_split]; abel
  rw [hdecomp]
  exact (besovNorm_add_le _ hp hq _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨(besovNorm_add_le _ hp hq _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨herr_mem, hconst_mem⟩),
      hdummy_mem⟩)

/-- One-step elliptic regularity gain for nonlinear 2nd-order systems (non-integer `r > 0`). -/
private theorem sys_elliptic_one_step_not_nat {n N : ℕ}
    (F : Fin N → (Fin n → ℝ) → (Fin (sysJetDim n N) → ℝ) → ℝ)
    (hF : ∀ a : Fin N, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin n → ℝ) × (Fin (sysJetDim n N) → ℝ) => F a p.1 p.2))
    (hper : ∀ (a : Fin N) (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (sysJetDim n N) → ℝ),
      F a (fun i => x i + (m i : ℝ)) y = F a x y)
    {s t r : ℝ} (_hs : 2 ≤ s) (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u f : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
    (hu_s : ∀ b, MemBesov s p q (u b)) (hu_reg : ∀ b, MemBesov (2 + r) ∞ ∞ (u b))
    (hf : ∀ a, MemBesov t p q (f a))
    (heq : nonlinearSys2 F hF hr hnot hu_real hu_reg = f)
    (hell : IsEllipticNonlinearSys2 F hr hnot hu_real hu_reg) :
    ∀ b : Fin N, MemBesov (min (t + 2) (s + r)) p q (u b) := by
  set s' : ℝ := max s (2 + r / 2)
  have hs'_gt : 2 < s' := lt_of_lt_of_le (by linarith) (le_max_right s _)
  have hu_s' : ∀ b, MemBesov s' p q (u b) := fun b => by
    by_cases hle : s ≤ 2 + r / 2
    · rw [show s' = 2 + r / 2 from max_eq_right hle]
      exact (besovNorm_mono_p _ (le_top : p ≤ ∞) q _).trans_lt
        ((besovNorm_lt_s (by linarith : 2 + r / 2 < 2 + r) ∞ le_top hq _).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) (hu_reg b)))
    · rw [show s' = s from max_eq_left (le_of_not_ge hle)]; exact hu_s b
  obtain ⟨c', R₀, hA_ell⟩ :=
    isEllipticMatrixSymbol_linearizedMatSymbol2 F hF hper hr hnot hu_real hu_reg hell
  let A := linearizedMatSymbol2 F hF hr hnot hu_real hu_reg
  set σ : ℝ := min t (s' - 2 + r)
  have hTAu : ∀ a, MemBesov σ p q (matParaOp hr A u a) := fun a => by
    have hg := nonlinearSys2_sub_matParaOp_memBesov F hF hs'_gt hr hnot hp hq hu_real hu_s' hu_reg a
    have hsplit : matParaOp hr A u a =
        f a - (nonlinearSys2 F hF hr hnot hu_real hu_reg a - matParaOp hr A u a) := by
      rw [← congrFun heq a]; abel
    rw [hsplit, sub_eq_add_neg]
    have hfσ : MemBesov σ p q (f a) := by
      rcases eq_or_lt_of_le (min_le_left t (s' - 2 + r)) with hE | hlt
      · dsimp [σ]; rw [hE]; exact hf a
      · exact (besovNorm_lt_s hlt p hq hq _).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) (hf a))
    have hgσ : MemBesov σ p q
        (nonlinearSys2 F hF hr hnot hu_real hu_reg a - matParaOp hr A u a) := by
      rcases eq_or_lt_of_le (min_le_right t (s' - 2 + r)) with hE | hlt
      · dsimp [σ]; rw [hE]; exact hg
      · exact (besovNorm_lt_s hlt p hq hq _).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hg)
    exact (besovNorm_add_le σ hp hq _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hfσ, by rwa [besovNorm_neg]⟩)
  have hlow : ∀ b, MemBesov (σ + 2 - r) p q (u b) := fun b => by
    have hle : σ + 2 - r ≤ s' := by linarith [min_le_right t (s' - 2 + r)]
    rcases eq_or_lt_of_le hle with hE | hlt
    · rw [hE]; exact hu_s' b
    · exact (besovNorm_lt_s hlt p hq hq _).trans_lt
        (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) (hu_s' b))
  obtain ⟨C, _, hC⟩ := matElliptic_apriori_besov_le hr hA_ell σ hp hq
  intro b
  have hgain : MemBesov (σ + 2) p q (u b) :=
    (hC u b).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.sum_lt_top.mpr fun a _ => hTAu a, ENNReal.sum_lt_top.mpr fun j _ => hlow j⟩))
  have hle : min (t + 2) (s + r) ≤ σ + 2 := by
    have hs_le : s ≤ s' := le_max_left _ _; dsimp only [σ]
    rcases le_total t (s' - 2 + r) with h | h
    · rw [min_eq_left h]; linarith [min_le_left (t + 2) (s + r)]
    · rw [min_eq_right h]; linarith [min_le_right (t + 2) (s + r)]
  rcases eq_or_lt_of_le hle with hE | hlt
  · rw [hE]; exact hgain
  · exact (besovNorm_lt_s hlt p hq hq _).trans_lt
      (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hgain)

/-- **Theorem 5.1 (Matrix-Valued Paradifferential Calculus and Nonlinear Elliptic Systems)**
(`thm:book-matrix-systems` of Analysis Book Three):

1. **Symbolic calculus & duality:** Matrix operators `T_A` act boundedly on `(B^s_{p,q})^N` and
   `(F^s_{p,q})^N` (`1 < p < ∞`, `1 < q ≤ ∞`), satisfy `T_A T_B - T_{A #_r B}` of order
   `m₁ + m₂ - r`, `(T_A)^* - T_{A^{*_r}}` of order `m - r` (with exact `L^2` Parseval duality),
   and `[T_A, T_B] - T_{[A, B]}` of order `m₁ + m₂ - min 1 r`.
2. **Coercive-to-determinant ellipticity & two-sided parametrix:** Coercive operator lower bounds
   imply determinant ellipticity; every uniformly elliptic `A ∈ Γ^m_r(𝕋ⁿ; ℂ^{N × N})` (`r > 0`)
   admits an explicit parametrix `B_r ∈ Γ^{-m}_{symResidReg r}` with two-sided Besov remainders
   of order `-r`, yielding Besov and Triebel–Lizorkin elliptic a priori estimates (sharp at
   `δ = r` when `p = q`).
3. **Nonlinear 2nd-order elliptic systems bootstrap:** Every uniformly elliptic real solution
   `u ∈ (B^s_{p,q} ∩ B^{2 + r}_{∞,∞})^N` (`s ≥ 2`, `r > 0`) of
   `F(x, u, ∇u, D²u) = f ∈ (B^t_{p,q})^N` satisfies the one-step gain
   `(B^{min(t+2, s+r)}_{p,q})^N`, iterated bootstrap `(B^{t+2}_{p,q})^N`,
   and `C^∞` bootstrap when `f ∈ (C^∞)^N`. -/
theorem thm_matrix_paradifferential_systems (n N : ℕ) :
    (∀ {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r),
      (∀ u : VecBesovSpace n N s p q, ∀ i : Fin N,
        (matParaOpBesovCLM hr s A u i).toDist = matParaOp hr A (fun j => (u j).toDist) i) ∧
      (∀ u : VecBesovSpace n N s p q, ∀ i : Fin N,
        (matParaCompRemainderCLM hr s A B u i).toDist =
          matParaOp hr A (matParaOp hr B (fun j => (u j).toDist)) i -
            matParaOp (symResidReg_pos hr) (matSymComp hr A B) (fun j => (u j).toDist) i) ∧
      (∀ v : VecBesovSpace n N s p q, ∀ i : Fin N,
        (matParaAdjointRemainderBesovCLM hr s A v i).toDist =
          matParaAdjoint hr A (fun j => (v j).toDist) i -
            matParaOp (symResidReg_pos hr) (matSymAdjoint hr A) (fun j => (v j).toDist) i) ∧
      (∀ u : VecBesovSpace n N s p q, ∀ i : Fin N,
        (matParaCommRemainderCLM hr s A B u i).toDist =
          (matParaOp hr A (matParaOp hr B (fun j => (u j).toDist)) i -
            matParaOp hr B (matParaOp hr A (fun j => (u j).toDist)) i) -
          matParaOp hr (matSymComm hr A B) (fun j => (u j).toDist) i)) ∧
    (∀ {m r c R₀ : ℝ} (hr : 0 < r) (A : MatrixSymbol n N m r)
      (hA : IsEllipticMatrixSymbol hr A c R₀) (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      (∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ u i, besovNorm (s + r) p q
        (matParaOp (symResidReg_pos hr) (matEllipticParametrix hr hA) (matParaOp hr A u) i - u i) ≤
        ENNReal.ofReal C_L * ∑ j : Fin N, besovNorm s p q (u j)) ∧
      (∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ u i, besovNorm (s + r) p q
        (matParaOp hr A (matParaOp (symResidReg_pos hr) (matEllipticParametrix hr hA) u) i - u i) ≤
        ENNReal.ofReal C_R * ∑ j : Fin N, besovNorm s p q (u j)) ∧
      (∃ C_ap : ℝ, 0 ≤ C_ap ∧ ∀ u i, besovNorm (s + m) p q (u i) ≤
        ENNReal.ofReal C_ap * ((∑ j : Fin N, besovNorm s p q (matParaOp hr A u j)) +
          ∑ j : Fin N, besovNorm (s + m - r) p q (u j)))) ∧
    (∀ {m r c R₀ : ℝ} (hr : 0 < r) (A : MatrixSymbol n N m r)
      (_hA : IsEllipticMatrixSymbol hr A c R₀) (s : ℝ) {p q : ℝ≥0∞},
      1 < p → p < ∞ → 1 < q →
      (∀ {δ : ℝ}, 0 < δ → δ < r → ∃ C : ℝ, 0 < C ∧ ∀ u i,
        triebelLizorkinNorm (s + m) p q (u i) ≤ ENNReal.ofReal C *
          ((∑ j : Fin N, triebelLizorkinNorm s p q (matParaOp hr A u j)) +
            ∑ j : Fin N, triebelLizorkinNorm (s + m - δ) p q (u j))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ u i,
        triebelLizorkinNorm (s + m) p p (u i) ≤ ENNReal.ofReal C *
          ((∑ j : Fin N, triebelLizorkinNorm s p p (matParaOp hr A u j)) +
            ∑ j : Fin N, triebelLizorkinNorm (s + m - r) p p (u j)))) ∧
    (∀ (F : Fin N → (Fin n → ℝ) → (Fin (sysJetDim n N) → ℝ) → ℝ)
      (hF : ∀ a : Fin N, ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin n → ℝ) × (Fin (sysJetDim n N) → ℝ) => F a p.1 p.2))
      (_hper : ∀ (a : Fin N) (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (sysJetDim n N) → ℝ),
        F a (fun i => x i + (m i : ℝ)) y = F a x y)
      {s t r : ℝ} (_hs : 2 ≤ s) (hr : 0 < r) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∀ {u f : VecPeriodicDist n N} (hu_real : IsRealVecDist u)
        (_hu_s : ∀ b, MemBesov s p q (u b)) (hu_reg : ∀ b, MemBesov (2 + r) ∞ ∞ (u b)),
        (∀ a, MemBesov t p q (f a)) →
        nonlinearSys2 F hF (nonNatSubReg_pos hr) nonNatSubReg_not_nat hu_real
          (fun b => memBesov_nonNatSubReg (hu_reg b)) = f →
        IsEllipticNonlinearSys2 F (nonNatSubReg_pos hr) nonNatSubReg_not_nat hu_real
          (fun b => memBesov_nonNatSubReg (hu_reg b)) →
        (∀ b, MemBesov (min (t + 2) (s + r)) p q (u b)) ∧
        (∀ b, MemBesov (t + 2) p q (u b)) ∧
        (∀ φ_f : Fin N → SmoothPeriodic n, (∀ a, smoothToDist n (φ_f a) = f a) →
          ∀ b, ∃ φ_u : SmoothPeriodic n, smoothToDist n φ_u = u b)) := by
  refine ⟨fun hr s _ _ _ _ A B =>
      ⟨matParaOpBesovCLM_toDist hr s A, matParaCompRemainderCLM_toDist hr s A B,
        matParaAdjointRemainderBesovCLM_toDist hr s A, matParaCommRemainderCLM_toDist hr s A B⟩,
    fun hr _ hA s _ _ hp hq =>
      ⟨matEllipticParametrix_left_remainder_le hr hA s hp hq,
        matEllipticParametrix_right_remainder_le hr hA s hp hq,
        matElliptic_apriori_besov_le hr hA s hp hq⟩,
    fun hr _ hA s _ _ hp hpt hq =>
      ⟨fun hδ hδr => matElliptic_apriori_tl_le hr hA s hδ hδr hp hpt hq,
        matElliptic_apriori_tl_diag_le hr hA s hp.le hpt⟩,
    fun F hF hper {s t r} hs hr {p q} hp hq {u f} hu_real hu_s hu_reg hf heq hell => ?_⟩
  set r' := nonNatSubReg r
  have hr' : 0 < r' := nonNatSubReg_pos hr
  have hreg' : ∀ b, MemBesov (2 + r') ∞ ∞ (u b) := fun b => memBesov_nonNatSubReg (hu_reg b)
  have hone : ∀ {s₀ t₀ : ℝ} (_hs₀ : 2 ≤ s₀) (_hu₀ : ∀ b, MemBesov s₀ p q (u b))
      (_hf₀ : ∀ a, MemBesov t₀ p q (f a)),
      ∀ b, MemBesov (min (t₀ + 2) (s₀ + r)) p q (u b) := fun {s₀ t₀} hs₀ hu₀ hf₀ => by
    have h1 := sys_elliptic_one_step_not_nat F hF hper hs₀ hr' nonNatSubReg_not_nat hp hq
      hu_real hu₀ hreg' hf₀ heq hell
    by_cases ht_low : t₀ + 2 ≤ s₀ + r'
    · intro b; rw [min_eq_left (ht_low.trans (by linarith [nonNatSubReg_le r]))]
      have hb := h1 b; rwa [min_eq_left ht_low] at hb
    · push Not at ht_low
      have h1' : ∀ b, MemBesov (s₀ + r') p q (u b) := fun b => by
        have hb := h1 b; rwa [min_eq_right ht_low.le] at hb
      have h2 := sys_elliptic_one_step_not_nat F hF hper (by linarith) hr' nonNatSubReg_not_nat
        hp hq hu_real h1' hreg' hf₀ heq hell
      intro b
      have hle : min (t₀ + 2) (s₀ + r) ≤ min (t₀ + 2) (s₀ + r' + r') :=
        min_le_min le_rfl (by linarith [two_mul_nonNatSubReg_ge hr])
      rcases eq_or_lt_of_le hle with hE | hlt
      · rw [hE]; exact h2 b
      · exact (besovNorm_lt_s hlt p hq hq _).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) (h2 b))
  have hboot : ∀ {t₀ : ℝ} (_hf₀ : ∀ a, MemBesov t₀ p q (f a)),
      ∀ b, MemBesov (t₀ + 2) p q (u b) := fun {t₀} hf₀ => by
    by_cases hts : t₀ + 2 ≤ s
    · intro b; rcases eq_or_lt_of_le hts with hE | hlt
      · rw [hE]; exact hu_s b
      · exact (besovNorm_lt_s hlt p hq hq _).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) (hu_s b))
    · push Not at hts
      have hind : ∀ K : ℕ, ∀ b, MemBesov (min (t₀ + 2) (s + (K : ℝ) * r)) p q (u b) := fun K => by
        induction K with
        | zero => intro b; simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hts.le]
                  exact hu_s b
        | succ K ih =>
          by_cases hd : t₀ + 2 ≤ s + (K : ℝ) * r
          · intro b; rw [min_eq_left (by push_cast; linarith)]
            have hb := ih b; rwa [min_eq_left hd] at hb
          · push Not at hd
            have ih' : ∀ b, MemBesov (s + (K : ℝ) * r) p q (u b) := fun b => by
              have hb := ih b; rwa [min_eq_right hd.le] at hb
            have hstep := hone (by have : 0 ≤ (K : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr.le
                                   linarith) ih' hf₀
            intro b; have hb := hstep b
            rwa [show s + (K : ℝ) * r + r = s + ((K + 1 : ℕ) : ℝ) * r by push_cast; ring] at hb
      set K : ℕ := Nat.ceil ((t₀ + 2 - s) / r)
      have hK : t₀ + 2 ≤ s + (K : ℝ) * r := by
        linarith [(div_le_iff₀ hr).mp (Nat.le_ceil ((t₀ + 2 - s) / r))]
      intro b; have hb := hind K b; rwa [min_eq_left hK] at hb
  refine ⟨hone hs hu_s hf, hboot hf, fun φ_f hφ b =>
    exists_smoothPeriodic_of_forall_memBesov hp hq fun τ => ?_⟩
  have h := hboot (t₀ := τ - 2) (fun a => by rw [← hφ a]; exact memBesov_smoothToDist _ _ hp hq) b
  rwa [show τ - 2 + 2 = τ by ring] at h

end BotgeAnalysis3Lean.Frontiers
