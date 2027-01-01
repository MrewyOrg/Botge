/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.TriebelLizorkinParaCore

/-!
# Triebel–Lizorkin Paradifferential Calculus & Theorem 4.5 (`thm:book-tl-paradifferential`)

Completes Theorem 4.5 of Analysis Book Three by proving:

* **Part 3 (`Γ^m_r(𝕋ⁿ)` quantization on `F^s_{p,q}(𝕋ⁿ)`)**:
  `triebelLizorkinNorm_paraOp_le` and `paraOpTLCLM : F^s_{p,q}(𝕋ⁿ) →L[ℂ] F^{s-m}_{p,q}(𝕋ⁿ)`
  for all `r > 0`, `s ∈ ℝ`, `1 < p < ∞`, `1 < q ≤ ∞`, via elementary symbols at order `2n + 2`,
  the periodic Peetre maximal inequality (`peetre_maximal_le` with `ρ = 1, a = n + 1`), and
  Fefferman–Stein vector-valued maximal boundedness (`fefferman_stein_global_maximal`).
* **Part 4 (Elliptic a priori estimate on `F^s_{p,q}(𝕋ⁿ)`)**:
  `tl_elliptic_apriori_estimate` (for every `0 < δ < r`) and `tl_elliptic_apriori_estimate_diag`
  (sharp `δ = r` when `p = q`), using `ellipticParametrix hr ha` and Minkowski comparisons.
* **Part 5 (Theorem 4.5 capstone)**:
  `BotgeAnalysis3Lean.Paradifferential.thm_tl_paradifferential` (`thm:book-tl-paradifferential`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.TriebelLizorkin

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### Part 3: `Γ^m_r(𝕋ⁿ)` quantization on `F^s_{p,q}(𝕋ⁿ)` -/

section ParaOpTL

/-- Torus distance bound for the elementary-symbol shift `shiftTorus j ℓ = 2^{-j} ℓ / 8`. -/
theorem torusDist_neg_shiftTorus_le {n : ℕ} (j : ℤ) (ℓ : Fin n → ℤ) :
    torusDist (-shiftTorus j ℓ) 0 ≤ (2 : ℝ) ^ (-j) / 8 * ‖symFreqToEuc ℓ‖ := by
  let x₀ : Fin n → ℝ := fun i => -((2 : ℝ) ^ (-j) * (ℓ i : ℝ) / 8)
  have hx : torusProj x₀ = -shiftTorus j ℓ := by
    ext i; change ((x₀ i : ℝ) : UnitAddCircle) = -(((2 : ℝ) ^ (-j) * (ℓ i : ℝ) / 8 : ℝ) :
      UnitAddCircle)
    simp [x₀]
  have h0 : torusProj (0 : Fin n → ℝ) = (0 : Torus n) := by
    ext i; change ((0 : ℝ) : UnitAddCircle) = 0; rfl
  rw [← hx, ← h0, torusDist_eq_iInf]
  have hbdd : BddBelow (Set.range fun m : Fin n → ℤ =>
      Real.sqrt (∑ i : Fin n, (x₀ i - (0 : Fin n → ℝ) i + (m i : ℝ)) ^ 2)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine (ciInf_le hbdd 0).trans_eq ?_
  have hsq : ∑ i : Fin n, (x₀ i - (0 : Fin n → ℝ) i + ((0 : Fin n → ℤ) i : ℝ)) ^ 2 =
      ((2 : ℝ) ^ (-j) / 8) ^ 2 * ‖symFreqToEuc ℓ‖ ^ 2 := by
    rw [symFreqToEuc_norm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [x₀]; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_nonneg (zpow_nonneg zero_le_two _) (by norm_num)),
    Real.sqrt_sq (norm_nonneg _)]

/-- Pointwise domination of `‖(lpBlockFun j u)(x + shiftTorus j ℓ)‖ₑ` by the Peetre maximal
function at scale `λ = (8 / 3) * 2^j` and exponent `a = n + 1`. -/
private theorem eNorm_lpBlockFun_shift_le_peetre {n : ℕ} {j : ℤ} (ℓ : Fin n → ℤ)
    (u : PeriodicDist n) (x : Torus n) :
    ‖lpBlockFun j u (x + shiftTorus j ℓ)‖ₑ ≤
      ENNReal.ofReal ((Real.sqrt 2 * symBracket ℓ) ^ (n + 1)) *
        peetreMaximalENN ((n + 1 : ℕ) : ℝ) ((8 / 3 : ℝ) * (2 : ℝ) ^ j) (lpBlockFun j u) x := by
  set lam : ℝ := (8 / 3 : ℝ) * (2 : ℝ) ^ j
  set y : Torus n := -shiftTorus j ℓ
  have hlam0 : 0 ≤ lam := by positivity
  have hdist : 1 + lam * torusDist y 0 ≤ Real.sqrt 2 * symBracket ℓ := by
    have hd := torusDist_neg_shiftTorus_le j ℓ
    have hmul : lam * torusDist y 0 ≤ ‖symFreqToEuc ℓ‖ := by
      have h1 : lam * torusDist y 0 ≤ lam * ((2 : ℝ) ^ (-j) / 8 * ‖symFreqToEuc ℓ‖) :=
        mul_le_mul_of_nonneg_left hd hlam0
      have hcancel : lam * ((2 : ℝ) ^ (-j) / 8 * ‖symFreqToEuc ℓ‖) =
          (1 / 3 : ℝ) * ‖symFreqToEuc ℓ‖ := by
        dsimp [lam]; rw [zpow_neg]
        have hpos : (2 : ℝ) ^ j ≠ 0 := (zpow_pos two_pos j).ne'
        field_simp [hpos]
      linarith [norm_nonneg (symFreqToEuc ℓ)]
    have hcs : 1 + ‖symFreqToEuc ℓ‖ ≤ Real.sqrt 2 * symBracket ℓ := by
      have hsq : (1 + ‖symFreqToEuc ℓ‖) ^ 2 ≤ (Real.sqrt 2 * symBracket ℓ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), symBracket_sq]
        nlinarith [sq_nonneg (1 - ‖symFreqToEuc ℓ‖)]
      exact (sq_le_sq₀ (add_nonneg zero_le_one (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (symBracket_pos _).le)).mp hsq
    linarith
  have hbase_pos : 0 < 1 + lam * torusDist y 0 := by
    linarith [mul_nonneg hlam0 (torusDist_nonneg y 0)]
  have hpow_le : (1 + lam * torusDist y 0) ^ (n + 1) ≤ (Real.sqrt 2 * symBracket ℓ) ^ (n + 1) :=
    pow_le_pow_left₀ hbase_pos.le hdist (n + 1)
  have hsup : ‖lpBlockFun j u (x - y)‖ₑ / ENNReal.ofReal ((1 + lam * torusDist y 0) ^ (n + 1)) ≤
      peetreMaximalENN ((n + 1 : ℕ) : ℝ) lam (lpBlockFun j u) x := by
    unfold peetreMaximalENN
    have : ENNReal.ofReal ((1 + lam * torusDist y 0) ^ ((n + 1 : ℕ) : ℝ)) =
        ENNReal.ofReal ((1 + lam * torusDist y 0) ^ (n + 1)) := by rw [Real.rpow_natCast]
    rw [← this]
    exact le_iSup (fun z : Torus n =>
      ‖lpBlockFun j u (x - z)‖ₑ / ENNReal.ofReal ((1 + lam * torusDist z 0) ^ ((n + 1 : ℕ) : ℝ))) y
  have hxy : x - y = x + shiftTorus j ℓ := by simp [y]
  have hden0 : ENNReal.ofReal ((1 + lam * torusDist y 0) ^ (n + 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hbase_pos _)).ne'
  rw [← hxy]
  calc ‖lpBlockFun j u (x - y)‖ₑ
      = ENNReal.ofReal ((1 + lam * torusDist y 0) ^ (n + 1)) *
          (‖lpBlockFun j u (x - y)‖ₑ / ENNReal.ofReal ((1 + lam * torusDist y 0) ^ (n + 1))) := by
        rw [mul_comm, ENNReal.div_mul_cancel hden0 ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ((Real.sqrt 2 * symBracket ℓ) ^ (n + 1)) *
          peetreMaximalENN ((n + 1 : ℕ) : ℝ) lam (lpBlockFun j u) x :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hpow_le) hsup

/-- Explicit constant in the single-block Peetre/maximal bound for `paraBlockFun a j u`. -/
def paraBlockTLConst (n : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) : ℝ :=
  lpUniformConst n * ‖metivierToContinuous n hr‖ *
    elemSymbolConst n (2 * n + 2) m (shellCutoffBound n (2 * n + 2)) *
    physScaleConst m (2 * n + 2) * (Real.sqrt 2) ^ (n + 1) *
    (∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 1 : ℝ))) *
    peetreMaximalConst n ((n + 1 : ℕ) : ℝ) 1

theorem paraBlockTLConst_nonneg (n : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ paraBlockTLConst n m hr := by
  unfold paraBlockTLConst elemSymbolConst symDecayConst
  have hU0 : 0 ≤ lpUniformConst n := lpUniformConst_nonneg n
  have hB0 : 0 ≤ shellCutoffBound n (2 * n + 2) := (isShellCutoff_shellCutoff n (2 * n + 2)).nonneg
  have hS0 : 0 ≤ ∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 1 : ℝ)) :=
    tsum_nonneg fun _ => Real.rpow_nonneg (symBracket_pos _).le _
  have hP0 : 0 ≤ peetreMaximalConst n ((n + 1 : ℕ) : ℝ) 1 := (peetreMaximalConst_pos n _).le
  positivity [hU0, hB0, hS0, hP0, physScaleConst_pos m (2 * n + 2)]

/-- Pointwise maximal domination of `‖paraBlockFun a j u x‖ₑ` (`j ≥ 2`, `r > 0`) via
elementary symbols at order `2n + 2` and `peetre_maximal_le` at `ρ = 1, a = n + 1`. -/
theorem eNorm_paraBlockFun_le_globalMaximal {n : ℕ} {m r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m r) {j : ℤ} (hj : 2 ≤ j) (u : PeriodicDist n) (x : Torus n) :
    ‖paraBlockFun a j u x‖ₑ ≤
      ENNReal.ofReal (paraBlockTLConst n m hr * symbolSeminorm (2 * n + 2) a *
        (2 : ℝ) ^ ((j : ℝ) * m)) *
        torusGlobalMaximalENN (lpBlockFun j u) x := by
  set N : ℕ := 2 * n + 2
  have hdec := elemCoeff_decay_and_reconstruct N a
  rcases hdec.2 (by omega) j hj with ⟨hsum_c, hrec⟩
  let cFun : (Fin n → ℤ) → Torus n → ℂ := fun ℓ t =>
    (lpLowSmooth (j - 2) (elemCoeff a j ℓ).toDist).onTorus t
  have hc_le : ∀ ℓ : Fin n → ℤ, ∀ t : Torus n,
      ‖cFun ℓ t‖ ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff a j ℓ‖ :=
    fun ℓ t => (ContinuousMap.norm_coe_le_norm _ t).trans
      (((lpLowMetivierCLM n hr (j - 2)).le_opNorm (elemCoeff a j ℓ)).trans
        (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (j - 2)) (norm_nonneg _)))
  have hc_sum : ∀ t : Torus n, Summable (fun ℓ : Fin n → ℤ => ‖cFun ℓ t‖) := fun t =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => hc_le ℓ t) (hsum_c.mul_left _)
  let S : Finset (Freq n) := (freqBox n (lpFreqBound j)).filter
    (fun k => dyadicBump j (freqToEuc k) ≠ 0)
  let vHat : Freq n → ℂ := fun k =>
    (dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k
  have htrig_eq : ∀ t : Torus n, trigPoly S vHat t = lpBlockFun j u t := fun t => by
    obtain ⟨y, rfl⟩ := torusMk_surjective n t
    unfold trigPoly lpBlockFun
    rw [SmoothPeriodic.onTorus_torusMk]
    change ∑ k ∈ S, vHat k * UnitAddTorus.mFourier k (torusMk y) =
      (∑ k ∈ freqBox n (lpFreqBound j), vHat k • SmoothPeriodic.fourierChar k) y
    have heval : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
        (∑ k ∈ F, g k) y = ∑ k ∈ F, g k y := fun F g => by
      classical
      induction F using Finset.induction with
      | empty => simp
      | @insert b s hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.add_apply, ih]
    rw [heval]
    have hfilt : ∑ k ∈ S, vHat k * UnitAddTorus.mFourier k (torusMk y) =
        ∑ k ∈ freqBox n (lpFreqBound j), vHat k * UnitAddTorus.mFourier k (torusMk y) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hkS => ?_
      simp only [S, Finset.mem_filter, not_and, not_not] at hkS
      simp [vHat, hkS (by assumption)]
    rw [hfilt]
    exact Finset.sum_congr rfl fun k _ => by
      rw [SmoothPeriodic.smul_apply, ← SmoothPeriodic.onTorus_torusMk,
        SmoothPeriodic.fourierChar_onTorus]
  have hop_eq : paraBlockFun a j u x =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
        ∑' ℓ : Fin n → ℤ, cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ) := by
    rw [paraBlockFun_eq_opTrigPoly a hj u x]
    have hfilt_op :
        opTrigPoly (freqBox n (lpFreqBound j))
          (fun t k =>
            (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus t)
          vHat x =
        opTrigPoly S
          (fun t k =>
            (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus t)
          vHat x := by
      unfold opTrigPoly; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS => ?_
      simp only [S, Finset.mem_filter, hk, true_and, not_not] at hkS; simp [vHat, hkS]
    rw [hfilt_op]
    have hb : ∀ k ∈ S,
        (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus x =
          ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
            ∑' ℓ : Fin n → ℤ, symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) * cFun ℓ x :=
      fun k hk => by
        have hne : dyadicBump j (freqToEuc k) ≠ 0 := (Finset.mem_filter.mp hk).2
        have hk_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc k‖ := by
          by_contra hle; push Not at hle
          exact hne (dyadicBump_eq_zero_of_norm_le (by omega) hle)
        have hk_hi : ‖freqToEuc k‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
          by_contra hge; push Not at hge
          exact hne (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
        have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
        have hrec_k := hrec k (by linarith) (by linarith)
        let evX : MetivierSpace n r →L[ℂ] ℂ :=
          (ContinuousMap.evalCLM ℂ x).comp (lpLowMetivierCLM n hr (j - 2))
        have hterm_sum : Summable (fun ℓ : Fin n → ℤ =>
            symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff a j ℓ) :=
          Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hsum_c)
        have hev := congrArg evX hrec_k
        change (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus x = _
          at hev
        rw [hev, ← algebraMap_smul ℂ ((2 : ℝ) ^ ((j : ℝ) * m)), map_smul, smul_eq_mul,
          ← (evX.hasSum hterm_sum.hasSum).tsum_eq]
        congr 1; exact tsum_congr fun ℓ => by rw [map_smul, smul_eq_mul]; rfl
    rw [(opTrigPoly_eq_tsum_translate S
      (b := fun t k =>
        (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus t)
      (c := cFun) vHat (hc_sum x) hb).2]
    congr 1; exact tsum_congr fun ℓ => by rw [htrig_eq]
  have hsum_x : Summable (fun ℓ : Fin n → ℤ => ‖cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm (lpBlockSmooth j u).onTorus _) (norm_nonneg _))
      ((hc_sum x).mul_right _)
  have hlam1 : (1 : ℝ) ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_zpow₀ one_le_two (by omega)
    linarith
  have hpeetre := peetre_maximal_le (n := n) (a := ((n + 1 : ℕ) : ℝ))
    (lam := (8 / 3 : ℝ) * (2 : ℝ) ^ j) (r := 1) hlam1 one_pos
    (by push_cast; linarith) (u := lpBlockSmooth j u)
    (fun k hk => fourierCoeff_lpBlockSmooth_eq_zero_of_gt (by omega) u hk) x
  simp only [Real.rpow_one, one_div_one] at hpeetre
  have hbr_sum : Summable (fun ℓ : Fin n → ℤ => (symBracket ℓ) ^ (-(n + 1 : ℝ))) :=
    summable_symBracket_rpow_neg (by linarith)
  set K0 : ℝ := lpUniformConst n * ‖metivierToContinuous n hr‖ *
    elemSymbolConst n N m (shellCutoffBound n N) *
    physScaleConst m N * symbolSeminorm N a * (Real.sqrt 2) ^ (n + 1)
  have hK0_nn : 0 ≤ K0 := by
    dsimp [K0]
    have hU0 := lpUniformConst_nonneg n
    have hB0 := (isShellCutoff_shellCutoff n N).nonneg
    have hE0 : 0 ≤ elemSymbolConst n N m (shellCutoffBound n N) := by
      unfold elemSymbolConst symDecayConst; positivity [hB0]
    positivity [hU0, hE0, physScaleConst_pos m N, symbolSeminorm_nonneg N a]
  have hterm : ∀ ℓ : Fin n → ℤ,
      ‖cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)‖ₑ ≤
        ENNReal.ofReal (K0 * (symBracket ℓ) ^ (-(n + 1 : ℝ))) *
          peetreMaximalENN ((n + 1 : ℕ) : ℝ) ((8 / 3 : ℝ) * (2 : ℝ) ^ j) (lpBlockFun j u) x :=
    fun ℓ => by
      have hd := hdec.1 j hj ℓ
      have hpos_br : 0 < (symBracket ℓ) ^ N := pow_pos (symBracket_pos ℓ) N
      have hle_c : ‖elemCoeff a j ℓ‖ ≤
          elemSymbolConst n N m (shellCutoffBound n N) *
            (physScaleConst m N * symbolSeminorm N a) * (symBracket ℓ) ^ (-(N : ℝ)) := by
        rw [Real.rpow_neg (symBracket_pos ℓ).le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ hpos_br, mul_comm]; exact hd
      have hpow_comb : (symBracket ℓ) ^ (-(N : ℝ)) * (symBracket ℓ) ^ (n + 1) =
          (symBracket ℓ) ^ (-(n + 1 : ℝ)) := by
        rw [← Real.rpow_natCast (symBracket ℓ) (n + 1), ← Real.rpow_add (symBracket_pos ℓ)]
        congr 1; dsimp [N]; push_cast; ring
      have hc_bd : ‖cFun ℓ x‖ₑ ≤ ENNReal.ofReal (lpUniformConst n * ‖metivierToContinuous n hr‖ *
          (elemSymbolConst n N m (shellCutoffBound n N) *
            (physScaleConst m N * symbolSeminorm N a) * (symBracket ℓ) ^ (-(N : ℝ)))) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hc_le ℓ x).trans
          (mul_le_mul_of_nonneg_left hle_c
            (mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg _))))
      rw [eNorm_mul]
      calc ‖cFun ℓ x‖ₑ * ‖lpBlockFun j u (x + shiftTorus j ℓ)‖ₑ
          ≤ ENNReal.ofReal (lpUniformConst n * ‖metivierToContinuous n hr‖ *
                (elemSymbolConst n N m (shellCutoffBound n N) *
                  (physScaleConst m N * symbolSeminorm N a) * (symBracket ℓ) ^ (-(N : ℝ)))) *
              (ENNReal.ofReal ((Real.sqrt 2 * symBracket ℓ) ^ (n + 1)) *
                peetreMaximalENN ((n + 1 : ℕ) : ℝ) ((8 / 3 : ℝ) * (2 : ℝ) ^ j)
                  (lpBlockFun j u) x) :=
            mul_le_mul' hc_bd (eNorm_lpBlockFun_shift_le_peetre ℓ u x)
        _ = ENNReal.ofReal (K0 * (symBracket ℓ) ^ (-(n + 1 : ℝ))) *
              peetreMaximalENN ((n + 1 : ℕ) : ℝ) ((8 / 3 : ℝ) * (2 : ℝ) ^ j)
                (lpBlockFun j u) x := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by
              have hU0 := lpUniformConst_nonneg n
              have hE0 : 0 ≤ elemSymbolConst n N m (shellCutoffBound n N) := by
                unfold elemSymbolConst symDecayConst
                positivity [(isShellCutoff_shellCutoff n N).nonneg]
              positivity [hU0, hE0, physScaleConst_pos m N, symbolSeminorm_nonneg N a,
                symBracket_pos ℓ])]
            congr 2; rw [mul_pow, ← hpow_comb]; dsimp [K0]; ring
  rw [hop_eq, eNorm_mul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
  have hts_le : ‖∑' ℓ : Fin n → ℤ, cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)‖ₑ ≤
      ∑' ℓ : Fin n → ℤ, ‖cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)‖ₑ := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum_x)).trans_eq (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum_x]
      exact tsum_congr fun _ => ofReal_norm _)
  calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * m)) *
          ‖∑' ℓ : Fin n → ℤ, cFun ℓ x * lpBlockFun j u (x + shiftTorus j ℓ)‖ₑ
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * m)) *
          (ENNReal.ofReal (K0 * ∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 1 : ℝ))) *
            (ENNReal.ofReal (peetreMaximalConst n ((n + 1 : ℕ) : ℝ) 1) *
              torusGlobalMaximalENN (lpBlockFun j u) x)) := by
        refine mul_le_mul' le_rfl (hts_le.trans ((tsum_le_tsum hterm).trans ?_))
        rw [ENNReal.tsum_mul_right,
          ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ => by positivity [hK0_nn, symBracket_pos ℓ])
            (hbr_sum.mul_left K0), tsum_mul_left]
        refine mul_le_mul' le_rfl (hpeetre.trans_eq ?_)
        rw [ENNReal.rpow_one]
        congr 1; unfold torusGlobalMaximalENN
        simp_rw [Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]; rfl
    _ = ENNReal.ofReal (paraBlockTLConst n m hr * symbolSeminorm N a *
          (2 : ℝ) ^ ((j : ℝ) * m)) * torusGlobalMaximalENN (lpBlockFun j u) x := by
        have hS_nn : 0 ≤ ∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 1 : ℝ)) :=
          tsum_nonneg fun _ => Real.rpow_nonneg (symBracket_pos _).le _
        rw [← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
          ← ENNReal.ofReal_mul (by positivity [hK0_nn, hS_nn])]
        congr 2; unfold paraBlockTLConst; dsimp [K0]; ring

/-- **Mapping Theorem for `Γ^m_r(𝕋ⁿ)` on Triebel–Lizorkin spaces `F^s_{p,q}(𝕋ⁿ)`**:
for all `r > 0`, `m, s ∈ ℝ`, `1 < p < ∞`, `1 < q ≤ ∞`, and `a ∈ Γ^m_r(𝕋ⁿ)`,
`‖T_a u‖_{F^{s-m}_{p,q}} ≤ C · symbolSeminorm (2n + 2) a · ‖u‖_{F^s_{p,q}}`. -/
theorem triebelLizorkinNorm_paraOp_le {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : SymbolClass n m r) (u : PeriodicDist n),
      triebelLizorkinNorm (s - m) p q (paraOp hr a u) ≤
        ENNReal.ofReal (C * symbolSeminorm (2 * n + 2) a) * triebelLizorkinNorm s p q u := by
  have hp_r : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt.ne).mpr hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_r
  obtain ⟨Cband, hCband_pos, hCband⟩ :=
    triebelLizorkinNorm_banded_le (n := n) (s := s - m) (p := p) (q := q) hp hpt hq 2
  set C0 : ℝ := paraBlockTLConst n m hr
  set Cfs : ℝ := feffermanSteinGlobalConst n p.toReal q
  have hCfs_pos : 0 < Cfs := feffermanSteinGlobalConst_pos n hp_r hq
  set C : ℝ := Cband * max 1 C0 * Cfs
  refine ⟨C, by positivity [hCband_pos, hCfs_pos], fun a u => ?_⟩
  let g : ℤ → SmoothPeriodic n := fun j => paraBlockSmooth a j u
  have hsum : ∀ ℓ : ℤ, -1 ≤ ℓ → ∀ x : Torus n,
      lpBlockFun ℓ (paraOp hr a u) x =
        ∑ d ∈ Finset.Icc (-2 : ℤ) 2,
          if -1 ≤ ℓ + d then lpBlockFun ℓ (smoothToDist n (g (ℓ + d))) x else 0 := fun ℓ _ x => by
    have hsp := lpBlockSmooth_paraOp hr a ℓ u
    change (lpBlockSmooth ℓ (paraOp hr a u)).onTorus x = _
    rw [hsp, finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]
    have hsub : ∑ j ∈ Finset.Icc (max 2 (ℓ - 1)) (ℓ + 2),
          (lpBlockSmooth ℓ (smoothToDist n (g j))).onTorus x =
        ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
          (lpBlockSmooth ℓ (smoothToDist n (g j))).onTorus x := by
      refine Finset.sum_subset
        (Finset.Icc_subset_Icc (le_trans (by omega) (le_max_right 2 (ℓ - 1))) le_rfl)
        fun j hj hnot => ?_
      simp only [Finset.mem_Icc] at hj hnot
      have hsmall_or : j < 2 ∨ (2 ≤ j ∧ j < ℓ - 1) := by
        by_contra hno; push Not at hno
        exact hnot ⟨max_le (by omega) (hno.2 (by omega)), hj.2⟩
      rcases hsmall_or with hj2 | ⟨hj2, hjℓ⟩
      · have h0 : g j = 0 := by dsimp [g, paraBlockSmooth]; simp [not_le.mpr hj2]
        rw [h0, map_zero, map_zero, smoothPeriodic_onTorus_zero]; rfl
      · have hzero : lpBlockSmooth ℓ (smoothToDist n (g j)) = 0 := by
          apply (smoothFourierEquiv n).injective; ext ξm
          change (lpBlockSmooth ℓ (smoothToDist n (g j))).fourierCoeff ξm = (smoothToSchw n 0) ξm
          rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist]
          by_cases hbump : dyadicBump ℓ (freqToEuc ξm) = 0
          · simp [hbump]
          · have hℓ0 : 0 ≤ ℓ := by omega
            have hlo : (3 / 4 : ℝ) * (2 : ℝ) ^ ℓ < ‖freqToEuc ξm‖ := by
              by_contra hle; push Not at hle
              exact hbump (dyadicBump_eq_zero_of_norm_le hℓ0 hle)
            have h2 : (2 : ℝ) ^ j ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ ℓ := by
              have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (ℓ - 2) := zpow_le_zpow_right₀ one_le_two (by omega)
              rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
            rw [fourierCoeff_paraBlockSmooth_eq_zero_of_ge a u (by linarith), mul_zero]
        rw [hzero, smoothPeriodic_onTorus_zero]; rfl
    rw [hsub]
    have hre : ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
          (lpBlockSmooth ℓ (smoothToDist n (g j))).onTorus x =
        ∑ d ∈ Finset.Icc (-2 : ℤ) 2,
          (lpBlockSmooth ℓ (smoothToDist n (g (ℓ + d)))).onTorus x :=
      Finset.sum_bij (fun j _ => j - ℓ) (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun d hd => ⟨ℓ + d, by simp only [Finset.mem_Icc] at hd ⊢; omega, by omega⟩)
        (fun j _ => by rw [show ℓ + (j - ℓ) = j by omega])
    rw [hre]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hge
    · rfl
    · have h0 : g (ℓ + d) = 0 := by dsimp [g, paraBlockSmooth]; simp [show ¬ 2 ≤ ℓ + d by omega]
      rw [h0, map_zero]
      change ((lpBlockSmooth ℓ 0).onTorus x) = 0
      rw [map_zero, smoothPeriodic_onTorus_zero]; rfl
  let fseq : ℕ → Torus n → ℂ := fun k x =>
    (((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) : ℝ) : ℂ) * lpBlockFun (dyadicIdx k) u x
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (fseq k) (torusMeasure n) := fun k =>
    (continuous_const.mul (lpBlockFun_continuous (dyadicIdx k) u)).aestronglyMeasurable
  have hpt_max : ∀ (k : ℕ) (x : Torus n),
      dyadicWeight (s - m) (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ ≤
        ENNReal.ofReal (max 1 C0 * symbolSeminorm (2 * n + 2) a) *
          torusGlobalMaximalENN (fseq k) x := fun k x => by
    by_cases hj : 2 ≤ dyadicIdx k
    · have hdom := eNorm_paraBlockFun_le_globalMaximal hr a hj u x
      have hscale : torusGlobalMaximalENN (fseq k) x =
          ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) *
            torusGlobalMaximalENN (lpBlockFun (dyadicIdx k) u) x := by
        unfold torusGlobalMaximalENN
        have hsm : ∀ y : Torus n, ‖fseq k y‖ₑ =
            ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) *
              ‖lpBlockFun (dyadicIdx k) u y‖ₑ := fun y => by
          dsimp [fseq]; rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg two_pos.le _)]
        simp_rw [hsm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [ENNReal.mul_iSup]
        refine iSup_congr fun r0 => ?_
        rw [ENNReal.mul_iSup]
        exact iSup_congr fun _ => by ring
      rw [hscale, dyadicWeight_of_ge (dyadicIdx_ge k)]
      calc ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * (s - m))) *
              ‖paraBlockFun a (dyadicIdx k) u x‖ₑ
          ≤ ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * (s - m))) *
              (ENNReal.ofReal (C0 * symbolSeminorm (2 * n + 2) a *
                (2 : ℝ) ^ ((dyadicIdx k : ℝ) * m)) *
                torusGlobalMaximalENN (lpBlockFun (dyadicIdx k) u) x) :=
            mul_le_mul' le_rfl hdom
        _ ≤ ENNReal.ofReal (max 1 C0 * symbolSeminorm (2 * n + 2) a) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) *
                torusGlobalMaximalENN (lpBlockFun (dyadicIdx k) u) x) := by
            rw [← mul_assoc, ← mul_assoc,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
              ← ENNReal.ofReal_mul (by positivity [symbolSeminorm_nonneg (2 * n + 2) a])]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have hpow : (2 : ℝ) ^ ((dyadicIdx k : ℝ) * (s - m)) *
                (2 : ℝ) ^ ((dyadicIdx k : ℝ) * m) = (2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
            rw [show (2 : ℝ) ^ ((dyadicIdx k : ℝ) * (s - m)) *
                (C0 * symbolSeminorm (2 * n + 2) a * (2 : ℝ) ^ ((dyadicIdx k : ℝ) * m)) =
              C0 * symbolSeminorm (2 * n + 2) a * (2 : ℝ) ^ ((dyadicIdx k : ℝ) * s) by
                rw [← hpow]; ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right 1 C0)
                (symbolSeminorm_nonneg (2 * n + 2) a))
              (Real.rpow_nonneg two_pos.le _)
    · have h0 : g (dyadicIdx k) = 0 := by dsimp [g, paraBlockSmooth]; simp [hj]
      rw [h0, smoothPeriodic_onTorus_zero]; simp
  have hfs := fefferman_stein_global_maximal (n := n) hp_r hq hf_meas
  have hfeq : (fun x : Torus n => lqSeqNormENN q (fun k => ‖fseq k x‖ₑ)) =
      tlSeqNormENN s q u := funext fun x => by
    unfold tlSeqNormENN; congr 1; ext k
    dsimp [fseq]; rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg two_pos.le _), dyadicWeight_of_ge (dyadicIdx_ge k)]
  refine (hCband (paraOp hr a u) g hsum).trans ?_
  calc ENNReal.ofReal Cband *
          (∫⁻ x, lqSeqNormENN q (fun k =>
            dyadicWeight (s - m) (dyadicIdx k) * ‖(g (dyadicIdx k)).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal)
      ≤ ENNReal.ofReal Cband *
          (ENNReal.ofReal (max 1 C0 * symbolSeminorm (2 * n + 2) a) *
            (∫⁻ x, lqSeqNormENN q (fun k => torusGlobalMaximalENN (fseq k) x) ^ p.toReal
              ∂(torusMeasure n)) ^ (1 / p.toReal)) := by
        refine mul_le_mul_right ((ENNReal.rpow_le_rpow
          (lintegral_mono fun x => ENNReal.rpow_le_rpow
            (lqSeqNormENN_mono' hq.le fun k => hpt_max k x) hp_pos.le)
          (one_div_nonneg.mpr hp_pos.le)).trans_eq ?_) _
        simp_rw [lqSeqNormENN_smul hq.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal Cband *
          (ENNReal.ofReal (max 1 C0 * symbolSeminorm (2 * n + 2) a) *
            (ENNReal.ofReal Cfs * triebelLizorkinNorm s p q u)) := by
        gcongr
        rw [triebelLizorkinNorm_of_ne_zero_ne_top s (zero_lt_one.trans hp).ne' hpt.ne, ← hfeq]
        exact hfs
    _ = ENNReal.ofReal (C * symbolSeminorm (2 * n + 2) a) * triebelLizorkinNorm s p q u := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hCband_pos.le,
          ← ENNReal.ofReal_mul (by positivity [hCband_pos, symbolSeminorm_nonneg (2 * n + 2) a])]
        congr 2; dsimp [C]; ring

/-- Bounded linear paradifferential operator `T_a : F^s_{p,q}(𝕋ⁿ) →L[ℂ] F^{s-m}_{p,q}(𝕋ⁿ)` for
`r > 0`, `m, s ∈ ℝ`, `1 < p < ∞`, `1 < q ≤ ∞`. -/
def paraOpTLCLM {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hq : 1 < q) (a : SymbolClass n m r) :
    TriebelLizorkinSpace n s p q →L[ℂ] TriebelLizorkinSpace n (s - m) p q :=
  let C : ℝ := (triebelLizorkinNorm_paraOp_le (n := n) (m := m) hr s hp Fact.out hq).choose
  let hC := (triebelLizorkinNorm_paraOp_le (n := n) (m := m) hr s hp Fact.out hq).choose_spec
  LinearMap.mkContinuous
    { toFun := fun u => ⟨paraOp hr a u.toDist,
        (hC.2 a u.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => TriebelLizorkinSpace.ext (map_add (paraOp hr a) u.toDist v.toDist)
      map_smul' := fun c u => TriebelLizorkinSpace.ext (map_smul (paraOp hr a) c u.toDist) }
    (C * symbolSeminorm (2 * n + 2) a) fun u => by
      change (triebelLizorkinNorm (s - m) p q (paraOp hr a u.toDist)).toReal ≤
        C * symbolSeminorm (2 * n + 2) a * (triebelLizorkinNorm s p q u.toDist).toReal
      rw [← ENNReal.toReal_ofReal (mul_nonneg hC.1.le (symbolSeminorm_nonneg _ a)),
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
        (hC.2 a u.toDist)

@[simp]
theorem paraOpTLCLM_toDist {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hq : 1 < q) (a : SymbolClass n m r)
    (u : TriebelLizorkinSpace n s p q) :
    (paraOpTLCLM hr s hp hq a u).toDist = paraOp hr a u.toDist := rfl

end ParaOpTL

/-! ### Part 4: Elliptic a priori estimates on `F^s_{p,q}(𝕋ⁿ)` -/

section EllipticTL

/-- **Elliptic a priori estimate on `F^s_{p,q}(𝕋ⁿ)`** for every `0 < δ < r`:
`‖u‖_{F^{s+m}_{p,q}} ≤ C (‖T_a u‖_{F^s_{p,q}} + ‖u‖_{F^{s+m-δ}_{p,q}})`. -/
theorem tl_elliptic_apriori_estimate {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicDist n,
      triebelLizorkinNorm (s + m) p q u ≤
        ENNReal.ofReal C *
          (triebelLizorkinNorm s p q (paraOp hr a u) +
            triebelLizorkinNorm (s + m - δ) p q u) := by
  let b := ellipticParametrix hr ha
  obtain ⟨Cb, hCb_pos, hCb⟩ :=
    triebelLizorkinNorm_paraOp_le (n := n) (m := -m) (symResidReg_pos hr) s (p := p) (q := q)
      hp hpt hq
  obtain ⟨Cr, hCr0, hCr⟩ :=
    ellipticParametrix_left_remainder_le hr ha (s + m - δ) hp.le (le_trans hp.le (le_max_left _ _))
  set C1 : ℝ := Cb * symbolSeminorm (2 * n + 2) b
  set C2 : ℝ := (besovScaleConst (s + m - δ + r) (s + m)).toReal * Cr
  set C : ℝ := max 1 (max C1 C2)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u => ?_⟩
  have hsplit : u = paraOp (symResidReg_pos hr) b (paraOp hr a u) -
      (paraOp (symResidReg_pos hr) b (paraOp hr a u) - u) := by abel
  have htri : triebelLizorkinNorm (s + m) p q u ≤
      triebelLizorkinNorm (s + m) p q (paraOp (symResidReg_pos hr) b (paraOp hr a u)) +
      triebelLizorkinNorm (s + m) p q (paraOp (symResidReg_pos hr) b (paraOp hr a u) - u) := by
    conv_lhs => rw [hsplit]
    rw [sub_eq_add_neg]
    exact (triebelLizorkinNorm_add_le (s + m) hp.le hpt.ne hq.le _ _).trans_eq
      (by rw [triebelLizorkinNorm_neg])
  have hterm1 : triebelLizorkinNorm (s + m) p q
        (paraOp (symResidReg_pos hr) b (paraOp hr a u)) ≤
      ENNReal.ofReal C1 * triebelLizorkinNorm s p q (paraOp hr a u) := by
    have h := hCb b (paraOp hr a u)
    rwa [sub_neg_eq_add] at h
  have hlt : s + m < s + m - δ + r := by linarith
  have hterm2 : triebelLizorkinNorm (s + m) p q
        (paraOp (symResidReg_pos hr) b (paraOp hr a u) - u) ≤
      ENNReal.ofReal C2 * triebelLizorkinNorm (s + m - δ) p q u := by
    have hsc_ne : besovScaleConst (s + m - δ + r) (s + m) ≠ ⊤ := by
      unfold besovScaleConst; exact ENNReal.ofReal_ne_top
    calc triebelLizorkinNorm (s + m) p q (paraOp (symResidReg_pos hr) b (paraOp hr a u) - u)
        ≤ besovNorm (s + m) p (min p q) (paraOp (symResidReg_pos hr) b (paraOp hr a u) - u) :=
          triebelLizorkinNorm_le_besovNorm_min (s + m) hp.le hpt.ne hq.le _
      _ ≤ besovScaleConst (s + m - δ + r) (s + m) *
            besovNorm (s + m - δ + r) p (max p q)
              (paraOp (symResidReg_pos hr) b (paraOp hr a u) - u) :=
          besovNorm_lt_s hlt p (le_trans hp.le (le_max_left _ _))
            (le_min hp.le hq.le) _
      _ ≤ besovScaleConst (s + m - δ + r) (s + m) *
            (ENNReal.ofReal Cr * besovNorm (s + m - δ) p (max p q) u) :=
          mul_le_mul_right (hCr u) _
      _ ≤ ENNReal.ofReal C2 * triebelLizorkinNorm (s + m - δ) p q u := by
          rw [← mul_assoc, ← ENNReal.ofReal_toReal hsc_ne,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          exact mul_le_mul_right
            (besovNorm_max_le_triebelLizorkinNorm (s + m - δ) hp.le hpt.ne hq.le u) _
  have _ := hδ
  refine htri.trans ((add_le_add hterm1 hterm2).trans ?_)
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_left C1 C2).trans (le_max_right 1 _))) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_right C1 C2).trans (le_max_right 1 _))) _)

/-- **Sharp elliptic a priori estimate on `F^s_{p,p}(𝕋ⁿ) = B^s_{p,p}(𝕋ⁿ)`** (`δ = r`). -/
theorem tl_elliptic_apriori_estimate_diag {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    (s : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      triebelLizorkinNorm (s + m) p p u ≤
        ENNReal.ofReal C *
          (triebelLizorkinNorm s p p (paraOp hr a u) +
            triebelLizorkinNorm (s + m - r) p p u) := by
  obtain ⟨C, hC0, hC⟩ := elliptic_apriori_estimate hr ha s hp hp
  refine ⟨C, hC0, fun u => ?_⟩
  rw [triebelLizorkinNorm_eq_besovNorm_diag (s + m) hp hpt.ne,
    triebelLizorkinNorm_eq_besovNorm_diag s hp hpt.ne,
    triebelLizorkinNorm_eq_besovNorm_diag (s + m - r) hp hpt.ne]
  exact hC u

end EllipticTL

/-! ### Part 5: Capstone Theorem 4.5 (`thm_tl_paradifferential`) -/

/-- **Theorem 4.5 (Triebel–Lizorkin Paradifferential Calculus)**
(`thm:book-tl-paradifferential` of Analysis Book Three):

For all `1 < p < ∞`, `1 < q ≤ ∞`, and `s ∈ ℝ`:
1. **Bony paraproduct:** `L^∞ × F^s_{p,q} → F^s_{p,q}` and `C_*^t × F^s_{p,q} → F^{s+t}_{p,q}`
   (`t < 0`).
2. **Bony resonant remainder:** `C_*^t × F^s_{p,q} → F^{s+t}_{p,q}` (`s + t > 0`).
3. **Moser tame product & Banach algebra:** tame product for `s > 0`, embedding `F^s_{p,q} ↪ L^∞`
   and Banach-algebra closure for `s > n / p`.
4. **`Γ^m_r` quantization mapping:** `T_a : F^s_{p,q}(𝕋ⁿ) →L[ℂ] F^{s-m}_{p,q}(𝕋ⁿ)` for `r > 0`.
5. **Elliptic a priori estimates:** for uniformly elliptic `a ∈ Γ^m_r(𝕋ⁿ)` (`r > 0`),
   `‖u‖_{F^{s+m}_{p,q}} ≤ C (‖T_a u‖_{F^s_{p,q}} + ‖u‖_{F^{s+m-δ}_{p,q}})` for every `0 < δ < r`,
   and sharply at `δ = r` when `p = q` (`H^{s,p} = F^s_{p,2}`, `W^{k,p} = F^k_{p,2}`). -/
theorem thm_tl_paradifferential (n : ℕ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ⊤)]
    (hp : 1 < p) (hq : 1 < q) :
    (∀ s : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (a : Lp ℂ ∞ (torusMeasure n)) (u : PeriodicDist n),
      triebelLizorkinNorm s p q (paraproduct (lpToDist n ∞ a) u) ≤
        ENNReal.ofReal C * eLpNorm (a : Torus n → ℂ) ∞ (torusMeasure n) *
          triebelLizorkinNorm s p q u) ∧
    (∀ {s t : ℝ}, t < 0 → ∃ C : ℝ, 0 < C ∧ ∀ (a u : PeriodicDist n),
      triebelLizorkinNorm (s + t) p q (paraproduct a u) ≤
        ENNReal.ofReal C * besovNorm t ∞ ∞ a * triebelLizorkinNorm s p q u) ∧
    (∀ {s t : ℝ}, 0 < s + t → ∃ C : ℝ, 0 < C ∧ ∀ (a u : PeriodicDist n),
      MemBesov t ∞ ∞ a → MemTriebelLizorkin s p q u →
      triebelLizorkinNorm (s + t) p q (resonantRem a u) ≤
        ENNReal.ofReal C * besovNorm t ∞ ∞ a * triebelLizorkinNorm s p q u) ∧
    (∀ {s : ℝ}, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ (u v : Lp ℂ ∞ (torusMeasure n)),
      MemTriebelLizorkin s p q (lpToDist n ∞ u) → MemTriebelLizorkin s p q (lpToDist n ∞ v) →
      triebelLizorkinNorm s p q (lpToDist n ∞ (lpMulTop u v)) ≤
        ENNReal.ofReal C *
          (eLpNorm (u : Torus n → ℂ) ∞ (torusMeasure n) *
              triebelLizorkinNorm s p q (lpToDist n ∞ v) +
           eLpNorm (v : Torus n → ℂ) ∞ (torusMeasure n) *
              triebelLizorkinNorm s p q (lpToDist n ∞ u))) ∧
    (∀ {s : ℝ}, (n : ℝ) * p⁻¹.toReal < s →
      (∃ C : ℝ, 0 < C ∧ ∀ (u v : PeriodicDist n),
        MemTriebelLizorkin s p q u → MemTriebelLizorkin s p q v →
        ∃ (fu fv : Lp ℂ ∞ (torusMeasure n)),
          lpToDist n ∞ fu = u ∧ lpToDist n ∞ fv = v ∧
          triebelLizorkinNorm s p q (lpToDist n ∞ (lpMulTop fu fv)) ≤
            ENNReal.ofReal C * triebelLizorkinNorm s p q u * triebelLizorkinNorm s p q v)) ∧
    (∀ {m r : ℝ} (hr : 0 < r) (s : ℝ),
      ∃ C : ℝ, 0 < C ∧ ∀ (a : SymbolClass n m r) (u : PeriodicDist n),
        triebelLizorkinNorm (s - m) p q (paraOp hr a u) ≤
          ENNReal.ofReal (C * symbolSeminorm (2 * n + 2) a) * triebelLizorkinNorm s p q u) ∧
    (∀ {m r c R₀ : ℝ} (hr : 0 < r) (a : SymbolClass n m r),
      IsEllipticSymbol hr a c R₀ →
      ∀ (s : ℝ) {δ : ℝ}, 0 < δ → δ < r →
      ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicDist n,
        triebelLizorkinNorm (s + m) p q u ≤
          ENNReal.ofReal C *
            (triebelLizorkinNorm s p q (paraOp hr a u) +
              triebelLizorkinNorm (s + m - δ) p q u)) ∧
    (∀ {m r c R₀ : ℝ} (hr : 0 < r) (a : SymbolClass n m r),
      IsEllipticSymbol hr a c R₀ → ∀ s : ℝ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
        triebelLizorkinNorm (s + m) p p u ≤
          ENNReal.ofReal C *
            (triebelLizorkinNorm s p p (paraOp hr a u) +
              triebelLizorkinNorm (s + m - r) p p u)) := by
  let : Fact (1 ≤ q) := ⟨hq.le⟩
  exact ⟨fun s => triebelLizorkinNorm_paraproduct_lp_le s hp Fact.out hq,
    fun ht => triebelLizorkinNorm_paraproduct_neg_le ht hp Fact.out hq,
    fun hst => triebelLizorkinNorm_resonantRem_le hst hp Fact.out hq,
    fun hs => triebelLizorkinNorm_moser_tame_product hs hp Fact.out hq,
    fun hs => triebelLizorkinNorm_algebra_le hp Fact.out hq hs,
    fun hr s => triebelLizorkinNorm_paraOp_le hr s hp Fact.out hq,
    fun hr _ ha s _ hδ hδr => tl_elliptic_apriori_estimate hr ha s hδ hδr hp Fact.out hq,
    fun hr _ ha s => tl_elliptic_apriori_estimate_diag hr ha s hp.le Fact.out⟩

end BotgeAnalysis3Lean.Paradifferential
