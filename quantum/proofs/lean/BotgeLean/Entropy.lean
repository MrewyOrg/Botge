/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Compile
public import BotgeLean.Enclose
public import BotgeLean.Profile
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Entropy of a narrow kernel

`-x log₂ x` decreases above `1/e` and increases below it. The degree-40
logarithm series turns a rational mass into an entropy enclosure.
-/

namespace BotgeLean

@[expose] public section

/-- Derivative of `x log x` off zero. -/
theorem hasDerivAt_mul_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t * Real.log t) (Real.log x + 1) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hid : HasDerivAt id 1 x := hasDerivAt_id x
  convert hid.mul hlog using 1
  · ext t
    rfl
  · simp only [id, one_mul, mul_inv_cancel₀ hx.ne']

/-- `-x log₂ x` decreases on `(1/e, ∞)`. -/
theorem negMulLog_anti :
    StrictAntiOn (fun x : ℝ => -(x * Real.log x) / Real.log 2)
      (Set.Ioi (Real.exp (-1))) := by
  have hsub : Set.Ioi (Real.exp (-1)) ⊆ {0}ᶜ := by
    intro t ht
    exact (lt_trans (Real.exp_pos _) ht).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    (ContinuousOn.div
      (ContinuousOn.neg
        (ContinuousOn.mul continuousOn_id (Real.continuousOn_log.mono hsub)))
      continuousOn_const fun _ _ => (Real.log_pos (by norm_num)).ne') ?_
  intro x hx
  rw [interior_Ioi] at hx
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have hderiv := hasDerivAt_mul_log hx0
  have hpos : 0 < Real.log x + 1 := by
    have hlog := Real.log_lt_log (Real.exp_pos _) hx
    rw [Real.log_exp] at hlog
    linarith
  have hneg : HasDerivAt (fun t => -(t * Real.log t)) (-(Real.log x + 1)) x :=
    hderiv.neg
  have hdiv : HasDerivAt (fun t => -(t * Real.log t) / Real.log 2)
      ((-(Real.log x + 1)) / Real.log 2) x :=
    hneg.div_const _
  rw [hdiv.deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (Real.log_pos (by norm_num))

/-- `-x log₂ x` increases on `(0, 1/e)`. -/
theorem negMulLog_mono :
    StrictMonoOn (fun x : ℝ => -(x * Real.log x) / Real.log 2)
      (Set.Ioo 0 (Real.exp (-1))) := by
  have hsub : Set.Ioo 0 (Real.exp (-1)) ⊆ {0}ᶜ := by
    intro t ht
    exact ht.1.ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (ContinuousOn.div
      (ContinuousOn.neg
        (ContinuousOn.mul continuousOn_id (Real.continuousOn_log.mono hsub)))
      continuousOn_const fun _ _ => (Real.log_pos (by norm_num)).ne') ?_
  intro x hx
  rw [interior_Ioo] at hx
  have hderiv := hasDerivAt_mul_log hx.1
  have hneg : Real.log x + 1 < 0 := by
    have hlog := Real.log_lt_log hx.1 hx.2
    rw [Real.log_exp] at hlog
    linarith
  have hnegd : HasDerivAt (fun t => -(t * Real.log t)) (-(Real.log x + 1)) x :=
    hderiv.neg
  have hdiv : HasDerivAt (fun t => -(t * Real.log t) / Real.log 2)
      ((-(Real.log x + 1)) / Real.log 2) x :=
    hnegd.div_const _
  rw [hdiv.deriv]
  exact div_pos (neg_pos.mpr hneg) (Real.log_pos (by norm_num))

/-- The level-six central weight lies between two 12-decimal rationals. -/
theorem cos_sq_level_six_bounds :
    (2765366864729 / 4000000000000 : ℝ) <
        Real.cos (3 * Real.pi / 16) ^ 2 ∧
      Real.cos (3 * Real.pi / 16) ^ 2 <
        (2765366864732 / 4000000000000 : ℝ) := by
  have hform : Real.cos (3 * Real.pi / 16) ^ 2 =
      (2 + Real.sqrt (2 - Real.sqrt 2)) / 4 := by
    rw [cos_sq_three_pi_div_sixteen, cos_three_pi_div_eight]
    field_simp
    ring
  rw [hform]
  set slo : ℝ := 1414213562373 / 1000000000000
  set shi : ℝ := 1414213562374 / 1000000000000
  set alo : ℝ := 765366864729 / 1000000000000
  set ahi : ℝ := 765366864732 / 1000000000000
  have hslo : slo < Real.sqrt 2 := by
    have hsq : slo ^ 2 < 2 := by norm_num [slo]
    rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    exact (sq_lt_sq₀ (by norm_num [slo]) (Real.sqrt_nonneg _)).mp hsq
  have hshi : Real.sqrt 2 < shi := by
    have hsq : 2 < shi ^ 2 := by norm_num [shi]
    rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num [shi])).mp hsq
  have hsqrt_lo : alo < Real.sqrt (2 - Real.sqrt 2) := by
    have hshi2 : shi < 2 := by norm_num [shi]
    have hpos : 0 ≤ 2 - Real.sqrt 2 := by linarith [lt_trans hshi hshi2]
    have hsq : alo ^ 2 < 2 - shi := by norm_num [alo, shi]
    have hlt : alo ^ 2 < (Real.sqrt (2 - Real.sqrt 2)) ^ 2 := by
      rw [Real.sq_sqrt hpos]
      linarith
    exact (sq_lt_sq₀ (by norm_num [alo]) (Real.sqrt_nonneg _)).mp hlt
  have hsqrt_hi : Real.sqrt (2 - Real.sqrt 2) < ahi := by
    have hshi2 : shi < 2 := by norm_num [shi]
    have hpos : 0 ≤ 2 - Real.sqrt 2 := by linarith [lt_trans hshi hshi2]
    have hsq : 2 - slo < ahi ^ 2 := by norm_num [ahi, slo]
    have hlt : (Real.sqrt (2 - Real.sqrt 2)) ^ 2 < ahi ^ 2 := by
      rw [Real.sq_sqrt hpos]
      linarith
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num [ahi])).mp hlt
  have hleft : (2765366864729 / 4000000000000 : ℝ) = (2 + alo) / 4 := by
    norm_num [alo]
  have hright : (2765366864732 / 4000000000000 : ℝ) = (2 + ahi) / 4 := by
    norm_num [ahi]
  rw [hleft, hright]
  constructor
  · exact div_lt_div_of_pos_right (by linarith) (by norm_num)
  · exact div_lt_div_of_pos_right (by linarith) (by norm_num)

/-- Degree-40 series at the lower central mass. -/
theorem logSum_level_six_lo :
    (3691210533 / 10000000000 : ℚ) <
        logSum 40 (1234633135271 / 4000000000000) ∧
      logSum 40 (1234633135271 / 4000000000000) <
        (3691210534 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Degree-40 series at the upper central mass. -/
theorem logSum_level_six_hi :
    (3691210533 / 10000000000 : ℚ) <
        logSum 40 (1234633135268 / 4000000000000) ∧
      logSum 40 (1234633135268 / 4000000000000) <
        (3691210534 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Degree-40 series at the lower side mass, rescaled by two. -/
theorem logSum_level_six_side_lo :
    (4823733110 / 10000000000 : ℚ) <
        logSum 40 (1530733729464 / 4000000000000) ∧
      logSum 40 (1530733729464 / 4000000000000) <
        (4823733111 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Degree-40 series at the upper side mass, rescaled by two. -/
theorem logSum_level_six_side_hi :
    (4823733110 / 10000000000 : ℚ) <
        logSum 40 (1530733729458 / 4000000000000) ∧
      logSum 40 (1530733729458 / 4000000000000) <
        (4823733111 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- `-q log₂ q` written as a product. -/
theorem negMulLog_eq (q : ℝ) :
    -(q * Real.log q) / Real.log 2 = -q * (Real.log q / Real.log 2) := by
  rw [neg_div, mul_div_assoc, neg_mul]

/-- A degree-40 series window encloses `-q log₂ q`. -/
theorem negMulLog_of_series (q y sLo sHi : ℚ) (k : ℕ) (hq : (0 : ℝ) < q)
    (hy : (y : ℝ) = 1 - (q : ℝ) * (2 : ℝ) ^ k) (hyabs : |(y : ℝ)| ≤ 1 / 2)
    (hsLo : sLo < logSum 40 y) (hsHi : logSum 40 y < sHi) (hs0 : (0 : ℚ) < sLo) :
    -(q : ℝ) * (-(k : ℝ) - (sLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo) <
        -(q : ℝ) * (Real.log (q : ℝ) / Real.log 2) ∧
      -(q : ℝ) * (Real.log (q : ℝ) / Real.log 2) <
        -(q : ℝ) * (-(k : ℝ) - (sHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo) := by
  have hlog := log2_rescale q k y hq hy hyabs
  have htwo := log_two_bounds_rat
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < (logTwoLo : ℝ) := by norm_num [logTwoLo]
  have hH : 0 < (logTwoHi : ℝ) := by norm_num [logTwoHi]
  have hsLo' : (sLo : ℝ) < (logSum 40 y : ℝ) := Rat.cast_lt.mpr hsLo
  have hsHi' : (logSum 40 y : ℝ) < (sHi : ℝ) := Rat.cast_lt.mpr hsHi
  have hspos : (0 : ℝ) < (logSum 40 y : ℝ) := lt_trans (Rat.cast_pos.mpr hs0) hsLo'
  set eps : ℝ := (2 : ℝ)⁻¹ ^ 40
  have heps : 0 < eps := by positivity
  set center : ℝ :=
    ((-(logSum 40 y) : ℝ) - (k : ℝ) * Real.log 2) / Real.log 2
  have hcenter : |Real.log (q : ℝ) / Real.log 2 - center| ≤ eps / Real.log 2 := by
    simpa [center, eps] using hlog
  have hsplit : center = -(k : ℝ) - (logSum 40 y : ℝ) / Real.log 2 := by
    unfold center
    field_simp
    ring
  have habs : center - eps / Real.log 2 ≤ Real.log (q : ℝ) / Real.log 2 ∧
      Real.log (q : ℝ) / Real.log 2 ≤ center + eps / Real.log 2 := by
    rw [abs_le] at hcenter
    constructor <;> linarith
  have hseries_hi : (logSum 40 y : ℝ) / Real.log 2 < (sHi : ℝ) / (logTwoLo : ℝ) := by
    rw [div_lt_div_iff₀ hln hL]
    have hleft : (logSum 40 y : ℝ) * (logTwoLo : ℝ) < (logSum 40 y : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left htwo.1 hspos
    have hright : (logSum 40 y : ℝ) * Real.log 2 < (sHi : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_right hsHi' hln
    linarith
  have hseries_lo : (sLo : ℝ) / (logTwoHi : ℝ) < (logSum 40 y : ℝ) / Real.log 2 := by
    rw [div_lt_div_iff₀ hH hln]
    have hleft : (sLo : ℝ) * Real.log 2 < (logSum 40 y : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_right hsLo' hln
    have hright : (logSum 40 y : ℝ) * Real.log 2 < (logSum 40 y : ℝ) * (logTwoHi : ℝ) :=
      mul_lt_mul_of_pos_left htwo.2 hspos
    linarith
  have herr : eps / Real.log 2 < eps / (logTwoLo : ℝ) := by
    exact div_lt_div_of_pos_left heps hL htwo.1
  have hlo : -(k : ℝ) - (sHi : ℝ) / (logTwoLo : ℝ) - eps / (logTwoLo : ℝ) <
      Real.log (q : ℝ) / Real.log 2 := by
    have hcenter_lo : -(k : ℝ) - (sHi : ℝ) / (logTwoLo : ℝ) - eps / (logTwoLo : ℝ) <
        center - eps / Real.log 2 := by
      rw [hsplit]
      linarith [hseries_hi, herr]
    exact lt_of_lt_of_le hcenter_lo habs.1
  have hhi : Real.log (q : ℝ) / Real.log 2 <
      -(k : ℝ) - (sLo : ℝ) / (logTwoHi : ℝ) + eps / (logTwoLo : ℝ) := by
    have hcenter_hi : center + eps / Real.log 2 <
        -(k : ℝ) - (sLo : ℝ) / (logTwoHi : ℝ) + eps / (logTwoLo : ℝ) := by
      rw [hsplit]
      linarith [hseries_lo, herr]
    exact lt_of_le_of_lt habs.2 hcenter_hi
  have hnegq : -(q : ℝ) < 0 := neg_lt_zero.mpr hq
  exact ⟨mul_lt_mul_of_neg_left hhi hnegq, mul_lt_mul_of_neg_left hlo hnegq⟩

/-- Width one at level six has information in `(0.1083805, 0.1083815)`. -/
theorem information_one_six :
    (1083805 / 10000000 : ℝ) <
        1 - ((-(Real.cos (3 * Real.pi / 16) ^ 2 *
            Real.log (Real.cos (3 * Real.pi / 16) ^ 2)) / Real.log 2) +
          (-((1 - Real.cos (3 * Real.pi / 16) ^ 2) *
            Real.log (1 - Real.cos (3 * Real.pi / 16) ^ 2)) / Real.log 2)) ∧
      1 - ((-(Real.cos (3 * Real.pi / 16) ^ 2 *
            Real.log (Real.cos (3 * Real.pi / 16) ^ 2)) / Real.log 2) +
          (-((1 - Real.cos (3 * Real.pi / 16) ^ 2) *
            Real.log (1 - Real.cos (3 * Real.pi / 16) ^ 2)) / Real.log 2)) <
        (1083815 / 10000000 : ℝ) := by
  set q : ℝ := Real.cos (3 * Real.pi / 16) ^ 2
  set qlo : ℚ := 2765366864729 / 4000000000000
  set qhi : ℚ := 2765366864732 / 4000000000000
  set ylo : ℚ := 1234633135271 / 4000000000000
  set yhi : ℚ := 1234633135268 / 4000000000000
  set sLo : ℚ := 3691210533 / 10000000000
  set sHi : ℚ := 3691210534 / 10000000000
  set a : ℚ := 1234633135268 / 4000000000000
  set b : ℚ := 1234633135271 / 4000000000000
  set ya : ℚ := 1530733729464 / 4000000000000
  set yb : ℚ := 1530733729458 / 4000000000000
  set tLo : ℚ := 4823733110 / 10000000000
  set tHi : ℚ := 4823733111 / 10000000000
  have hq := cos_sq_level_six_bounds
  have hqlo : (qlo : ℝ) < q := by simpa [q, qlo] using hq.1
  have hqhi : q < (qhi : ℝ) := by simpa [q, qhi] using hq.2
  have hbelow : Real.exp (-1) < (qlo : ℝ) := by
    rw [Real.exp_neg]
    refine (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr ?_
    have hone : (1 : ℝ) < (qlo : ℝ) * 2 := by
      rw [← div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      norm_num [qlo]
    have hone' : (1 : ℝ) < 2 * (qlo : ℝ) := by rwa [mul_comm] at hone
    have hmul : 2 * (qlo : ℝ) < Real.exp 1 * (qlo : ℝ) :=
      mul_lt_mul_of_pos_right Real.exp_one_gt_two (by norm_num [qlo])
    have hprod : (1 : ℝ) < Real.exp 1 * (qlo : ℝ) := lt_trans hone' hmul
    rwa [mul_comm] at hprod
  have habove : (b : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg]
    have hmul : (b : ℝ) * Real.exp 1 < 1 := by
      have hb : (b : ℝ) < 31 / 100 := by norm_num [b]
      have h1 : (b : ℝ) * Real.exp 1 < (31 / 100) * Real.exp 1 :=
        mul_lt_mul_of_pos_right hb (Real.exp_pos _)
      have h2 : (31 / 100) * Real.exp 1 < (31 / 100) * 3 :=
        mul_lt_mul_of_pos_left Real.exp_one_lt_three (by norm_num)
      have h3 : (31 / 100 : ℝ) * 3 < 1 := by norm_num
      exact lt_trans (lt_trans h1 h2) h3
    have hinv : (b : ℝ) < 1 * (Real.exp 1)⁻¹ :=
      (lt_mul_inv_iff₀ (Real.exp_pos 1)).mpr hmul
    simpa using hinv
  have hpos_a : (0 : ℝ) < a := by norm_num [a]
  have hf_qlo := negMulLog_of_series qlo ylo sLo sHi 0 (by norm_num [qlo])
    (by norm_num [ylo, qlo]) (by norm_num [ylo]) logSum_level_six_lo.1
    logSum_level_six_lo.2 (by norm_num [sLo])
  have hf_qhi := negMulLog_of_series qhi yhi sLo sHi 0 (by norm_num [qhi])
    (by norm_num [yhi, qhi]) (by norm_num [yhi]) logSum_level_six_hi.1
    logSum_level_six_hi.2 (by norm_num [sLo])
  have hf_a := negMulLog_of_series a ya tLo tHi 1 hpos_a (by norm_num [ya, a])
    (by norm_num [ya]) logSum_level_six_side_lo.1 logSum_level_six_side_lo.2
    (by norm_num [tLo])
  have hf_b := negMulLog_of_series b yb tLo tHi 1 (by norm_num [b])
    (by norm_num [yb, b]) (by norm_num [yb]) logSum_level_six_side_hi.1
    logSum_level_six_side_hi.2 (by norm_num [tLo])
  rw [← negMulLog_eq] at hf_qlo hf_qhi hf_a hf_b
  have hmem_lo : (qlo : ℝ) ∈ Set.Ioi (Real.exp (-1)) := by
    simpa [Set.mem_Ioi] using hbelow
  have hmem_q : q ∈ Set.Ioi (Real.exp (-1)) := by
    rw [Set.mem_Ioi]
    exact lt_trans hbelow hqlo
  have hmem_hi : (qhi : ℝ) ∈ Set.Ioi (Real.exp (-1)) := by
    rw [Set.mem_Ioi]
    exact lt_trans hbelow (lt_trans hqlo hqhi)
  have hdown_hi := negMulLog_anti hmem_q hmem_hi hqhi
  have hdown_lo := negMulLog_anti hmem_lo hmem_q hqlo
  have hmem_a : (a : ℝ) ∈ Set.Ioo 0 (Real.exp (-1)) := by
    refine ⟨hpos_a, ?_⟩
    have ha : (a : ℝ) < b := by norm_num [a, b]
    exact lt_trans ha habove
  have hmem_side : 1 - q ∈ Set.Ioo 0 (Real.exp (-1)) := by
    refine ⟨by linarith [hqhi], ?_⟩
    have hside_hi : 1 - q < (b : ℝ) := by
      have hbq : (b : ℝ) = 1 - (qlo : ℝ) := by norm_num [b, qlo]
      rw [hbq]
      linarith
    exact lt_trans hside_hi habove
  have hmem_b : (b : ℝ) ∈ Set.Ioo 0 (Real.exp (-1)) := by
    refine ⟨by norm_num [b], habove⟩
  have hup_lo := negMulLog_mono hmem_a hmem_side (by
    have haq : (a : ℝ) = 1 - (qhi : ℝ) := by norm_num [a, qhi]
    rw [haq]
    linarith)
  have hup_hi := negMulLog_mono hmem_side hmem_b (by
    have hbq : (b : ℝ) = 1 - (qlo : ℝ) := by norm_num [b, qlo]
    rw [hbq]
    linarith)
  have Hlo : -(qhi : ℝ) *
        (-(0 : ℝ) - (sLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(a : ℝ) * (-(1 : ℝ) - (tLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo)) <
      -(q * Real.log q) / Real.log 2 +
        (-((1 - q) * Real.log (1 - q)) / Real.log 2) := by
    linarith
  have Hhi : -(q * Real.log q) / Real.log 2 +
        (-((1 - q) * Real.log (1 - q)) / Real.log 2) <
      -(qlo : ℝ) *
        (-(0 : ℝ) - (sHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(b : ℝ) * (-(1 : ℝ) - (tHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo)) := by
    linarith
  have hprinted_lo : (1083805 / 10000000 : ℝ) <
      1 - (-(qlo : ℝ) *
        (-(0 : ℝ) - (sHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(b : ℝ) * (-(1 : ℝ) - (tHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo))) := by
    norm_num [qlo, b, sHi, tHi, logTwoLo, logTwoHi]
  have hprinted_hi : 1 - (-(qhi : ℝ) *
        (-(0 : ℝ) - (sLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(a : ℝ) * (-(1 : ℝ) - (tLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo))) <
      (1083815 / 10000000 : ℝ) := by
    norm_num [qhi, a, sLo, tLo, logTwoLo, logTwoHi]
  constructor
  · simpa only [q] using lt_trans hprinted_lo (sub_lt_sub_left Hhi 1)
  · simpa only [q] using lt_trans (sub_lt_sub_left Hlo 1) hprinted_hi

/-- Shannon entropy of a two-point distribution. -/
noncomputable def binaryEntropy (q : ℝ) : ℝ :=
  -(q * Real.log q) / Real.log 2 +
    (-((1 - q) * Real.log (1 - q)) / Real.log 2)

/-- `(1, 7, 6)` adds six unentangled bits to the level-six kernel. -/
theorem conditional_one_seven_six :
    (68916185 / 10000000 : ℝ) <
        6 + binaryEntropy (Real.cos (3 * Real.pi / 16) ^ 2) ∧
      6 + binaryEntropy (Real.cos (3 * Real.pi / 16) ^ 2) <
        (68916195 / 10000000 : ℝ) := by
  have h := information_one_six
  unfold binaryEntropy at *
  have hlo : (7 : ℝ) - 1083815 / 10000000 = 68916185 / 10000000 := by norm_num
  have hhi : (7 : ℝ) - 1083805 / 10000000 = 68916195 / 10000000 := by norm_num
  have hid : (6 : ℝ) +
      (-(Real.cos (3 * Real.pi / 16) ^ 2 *
          Real.log (Real.cos (3 * Real.pi / 16) ^ 2)) / Real.log 2 +
        (-((1 - Real.cos (3 * Real.pi / 16) ^ 2) *
          Real.log (1 - Real.cos (3 * Real.pi / 16) ^ 2)) / Real.log 2)) =
      7 - (1 - (-(Real.cos (3 * Real.pi / 16) ^ 2 *
          Real.log (Real.cos (3 * Real.pi / 16) ^ 2)) / Real.log 2 +
        (-((1 - Real.cos (3 * Real.pi / 16) ^ 2) *
          Real.log (1 - Real.cos (3 * Real.pi / 16) ^ 2)) / Real.log 2))) := by
    ring
  constructor <;> linarith

/-- On masses above `1 - 1/e`, moving the weight toward one half raises the entropy. -/
theorem binaryEntropy_anti {p r : ℝ} (hp : 1 - Real.exp (-1) < p) (hpr : p < r)
    (hr : r < 1) : binaryEntropy r < binaryEntropy p := by
  have hhalf : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    have hmul : (Real.exp 1)⁻¹ * 2 < 1 := by
      rw [inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
      exact Real.exp_one_gt_two
    have hinv : (Real.exp 1)⁻¹ < 1 * (2 : ℝ)⁻¹ :=
      (lt_mul_inv_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
    simpa using hinv
  have hp_e : Real.exp (-1) < p := by
    have hgap : Real.exp (-1) < 1 - Real.exp (-1) := by linarith
    exact lt_trans hgap hp
  have hr_e : Real.exp (-1) < r := lt_trans hp_e hpr
  have hside_p : 1 - p < Real.exp (-1) := by linarith
  have hside_r : 1 - r < Real.exp (-1) := by linarith
  have hside_pos : 0 < 1 - r := by linarith
  have horder : 1 - r < 1 - p := by linarith
  have hf_r := negMulLog_anti (by simpa [Set.mem_Ioi] using hp_e)
    (by simpa [Set.mem_Ioi] using hr_e) hpr
  have hf_side := negMulLog_mono
    (by exact ⟨hside_pos, hside_r⟩)
    (by exact ⟨by linarith, hside_p⟩) horder
  unfold binaryEntropy
  linarith

/-- `cos²(π t / 2)` decreases on `[0, 1]`. -/
theorem cos_sq_shift_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    Real.cos (Real.pi * t / 2) ^ 2 < Real.cos (Real.pi * s / 2) ^ 2 := by
  have hsarg : 0 ≤ Real.pi * s / 2 := by nlinarith [Real.pi_pos, hs]
  have htarg : Real.pi * t / 2 ≤ Real.pi / 2 := by
    have hmul : Real.pi * t ≤ Real.pi := by
      simpa using mul_le_mul_of_nonneg_left ht Real.pi_pos.le
    exact div_le_div_of_nonneg_right hmul (by norm_num)
  have hlt : Real.pi * s / 2 < Real.pi * t / 2 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst Real.pi_pos) (by norm_num)
  have htop : Real.pi * t / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos
    ⟨hsarg, le_trans (le_of_lt hlt) htop⟩ ⟨by linarith, htop⟩ hlt
  have hnn_t : 0 ≤ Real.cos (Real.pi * t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, htarg⟩
  have hnn_s : 0 ≤ Real.cos (Real.pi * s / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  exact (sq_lt_sq₀ hnn_t hnn_s).mpr hcos

/-- Every shift in `[1/4, 3/8)` has more width-one information than level six. -/
theorem information_width_one_min {s : ℝ} (hs0 : (1 / 4 : ℝ) ≤ s) (hs1 : s < 3 / 8) :
    1 - binaryEntropy (fejer 2 ((0 : ℝ) - (3 / 8 : ℝ))) <
      1 - binaryEntropy (fejer 2 ((0 : ℝ) - s)) := by
  have htop := fejer_two_cos (s := (3 / 8 : ℝ)) (by norm_num) (by norm_num)
  have hlow := fejer_two_cos (s := s) (by linarith) (by linarith)
  have harg_top : Real.pi * ((3 : ℝ) / 8) / ((2 : ℕ) : ℝ) = 3 * Real.pi / 16 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_assoc, ← mul_inv]
    rw [← div_eq_mul_inv, show (8 : ℝ) * ((2 : ℕ) : ℝ) = 16 by norm_num]
    rw [mul_comm Real.pi, div_mul_eq_mul_div]
  have hnat : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hcos : Real.cos (Real.pi * ((3 : ℝ) / 8) / 2) ^ 2 <
      Real.cos (Real.pi * s / 2) ^ 2 :=
    cos_sq_shift_anti (by linarith) hs1 (by linarith)
  have hmass : fejer 2 ((0 : ℝ) - (3 / 8 : ℝ)) < fejer 2 ((0 : ℝ) - s) := by
    rw [htop, hlow, hnat]
    exact hcos
  have hfloor : 1 - Real.exp (-1) < fejer 2 ((0 : ℝ) - (3 / 8 : ℝ)) := by
    rw [htop, harg_top]
    have hq := cos_sq_level_six_bounds.1
    have hb : (1234633135271 / 4000000000000 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg]
      have hmul : (1234633135271 / 4000000000000 : ℝ) * Real.exp 1 < 1 := by
        have hb' : (1234633135271 / 4000000000000 : ℝ) < 31 / 100 := by norm_num
        have h1 : (1234633135271 / 4000000000000 : ℝ) * Real.exp 1 <
            (31 / 100) * Real.exp 1 :=
          mul_lt_mul_of_pos_right hb' (Real.exp_pos _)
        have h2 : (31 / 100) * Real.exp 1 < (31 / 100) * 3 :=
          mul_lt_mul_of_pos_left Real.exp_one_lt_three (by norm_num)
        have h3 : (31 / 100 : ℝ) * 3 < 1 := by norm_num
        exact lt_trans (lt_trans h1 h2) h3
      have hinv : (1234633135271 / 4000000000000 : ℝ) < 1 * (Real.exp 1)⁻¹ :=
        (lt_mul_inv_iff₀ (Real.exp_pos 1)).mpr hmul
      simpa using hinv
    linarith
  have hlt1 : fejer 2 ((0 : ℝ) - s) < 1 := by
    rw [hlow, hnat]
    have hpos : 0 < Real.pi * s / 2 := by positivity
    have hltpi : Real.pi * s / 2 < Real.pi := by
      have hs_lt : s < 1 := by linarith
      have hmul : Real.pi * s < Real.pi := by
        simpa using mul_lt_mul_of_pos_left hs_lt Real.pi_pos
      have hle : Real.pi * s / 2 ≤ Real.pi * s :=
        div_le_self (mul_nonneg Real.pi_pos.le (by linarith)) (by norm_num)
      exact lt_of_le_of_lt hle hmul
    have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * s / 2)
    linarith [sq_pos_of_pos hsin]
  have hent := binaryEntropy_anti hfloor hmass hlt1
  linarith

/-- Levels `1` through `5` sit strictly below the top shift. -/
theorem shift_below_top (level : ℕ) (h1 : 1 ≤ level) (h5 : level ≤ 5) :
    (1 / 4 : ℝ) ≤ (shiftNumerator level : ℝ) / 40 ∧
      (shiftNumerator level : ℝ) / 40 < 3 / 8 := by
  unfold shiftNumerator
  interval_cases level <;> norm_num

/-- The width-one information is smallest at level six. -/
theorem information_level_min (level : ℕ) (h1 : 1 ≤ level) (h5 : level ≤ 5) :
    1 - binaryEntropy (fejer 2 ((0 : ℝ) - (3 / 8 : ℝ))) <
      1 - binaryEntropy (fejer 2 ((0 : ℝ) -
        (shiftNumerator level : ℝ) / 40)) := by
  have h := shift_below_top level h1 h5
  exact information_width_one_min h.1 h.2

/-- `cos²(π/8) = (2 + √2) / 4`. -/
theorem cos_sq_pi_div_eight :
    Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have hdouble : Real.cos (Real.pi / 4) =
      Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 := by
    have harg : Real.pi / 4 = Real.pi / 8 + Real.pi / 8 := by
      have h8 : (8 : ℝ) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h8
      rw [mul_add]
      rw [show (8 : ℝ) * (Real.pi / 4) = 2 * Real.pi by
        rw [mul_div_assoc', mul_div_right_comm, show (8 : ℝ) / 4 = 2 by norm_num]]
      rw [show (8 : ℝ) * (Real.pi / 8) = Real.pi by rw [mul_div_cancel₀ _ h8]]
      rw [show (2 : ℝ) * Real.pi = Real.pi + Real.pi by
        rw [two_mul]]
    rw [harg, Real.cos_add, ← pow_two, ← pow_two]
  have hpyth : Real.sin (Real.pi / 8) ^ 2 = 1 - Real.cos (Real.pi / 8) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi / 8)
    rw [add_comm] at h
    linarith
  rw [hpyth] at hdouble
  have hhalf : Real.cos (Real.pi / 8) ^ 2 = (1 + Real.cos (Real.pi / 4)) / 2 := by
    linarith
  rw [hhalf, Real.cos_pi_div_four]
  field_simp
  ring

/-- Twelve-decimal window for `√2`. -/
theorem sqrt_two_d12 :
    (1414213562373 / 1000000000000 : ℝ) < Real.sqrt 2 ∧
      Real.sqrt 2 < (1414213562374 / 1000000000000 : ℝ) := by
  constructor
  · have hsq : (1414213562373 / 1000000000000 : ℝ) ^ 2 < 2 := by norm_num
    rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    exact (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp hsq
  · have hsq : (2 : ℝ) < (1414213562374 / 1000000000000) ^ 2 := by norm_num
    rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp hsq

/-- The level-one central weight lies between two 12-decimal rationals. -/
theorem cos_sq_level_one_bounds :
    (3414213562373 / 4000000000000 : ℝ) < Real.cos (Real.pi / 8) ^ 2 ∧
      Real.cos (Real.pi / 8) ^ 2 <
        (1707106781187 / 2000000000000 : ℝ) := by
  rw [cos_sq_pi_div_eight]
  have hsqrt := sqrt_two_d12
  have hlo : (3414213562373 / 4000000000000 : ℝ) =
      (2 + 1414213562373 / 1000000000000) / 4 := by norm_num
  have hhi : (1707106781187 / 2000000000000 : ℝ) =
      (2 + 1414213562374 / 1000000000000) / 4 := by norm_num
  rw [hlo, hhi]
  constructor
  · exact div_lt_div_of_pos_right (by linarith) (by norm_num)
  · exact div_lt_div_of_pos_right (by linarith) (by norm_num)

/-- Degree-40 series at the lower level-one central mass. -/
theorem logSum_level_one_lo :
    (1583471838 / 10000000000 : ℚ) <
        logSum 40 (585786437627 / 4000000000000) ∧
      logSum 40 (585786437627 / 4000000000000) <
        (1583471839 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Degree-40 series at the upper level-one central mass. -/
theorem logSum_level_one_hi :
    (1583471838 / 10000000000 : ℚ) <
        logSum 40 (292893218813 / 2000000000000) ∧
      logSum 40 (292893218813 / 2000000000000) <
        (1583471839 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Degree-40 series at the lower level-one side mass. -/
theorem logSum_level_one_side_lo :
    (5347999967 / 10000000000 : ℚ) <
        logSum 40 (207106781187 / 500000000000) ∧
      logSum 40 (207106781187 / 500000000000) <
        (5347999968 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Degree-40 series at the upper level-one side mass. -/
theorem logSum_level_one_side_hi :
    (5347999967 / 10000000000 : ℚ) <
        logSum 40 (414213562373 / 1000000000000) ∧
      logSum 40 (414213562373 / 1000000000000) <
        (5347999968 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Level one, width one, has entropy in `(0.6008755, 0.6008765)`. -/
theorem entropy_one_one :
    (6008755 / 10000000 : ℝ) <
        binaryEntropy (fejer 2 ((0 : ℝ) - (1 / 4 : ℝ))) ∧
      binaryEntropy (fejer 2 ((0 : ℝ) - (1 / 4 : ℝ))) <
        (6008765 / 10000000 : ℝ) := by
  have hfejer := fejer_two_cos (s := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have harg : Real.pi * ((1 : ℝ) / 4) / ((2 : ℕ) : ℝ) = Real.pi / 8 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_assoc, ← mul_inv]
    rw [← div_eq_mul_inv, show (4 : ℝ) * ((2 : ℕ) : ℝ) = 8 by norm_num]
    rw [mul_comm Real.pi, div_mul_eq_mul_div, one_mul]
  rw [hfejer, harg]
  set q : ℝ := Real.cos (Real.pi / 8) ^ 2
  set qlo : ℚ := 3414213562373 / 4000000000000
  set qhi : ℚ := 1707106781187 / 2000000000000
  set ylo : ℚ := 585786437627 / 4000000000000
  set yhi : ℚ := 292893218813 / 2000000000000
  set sLo : ℚ := 1583471838 / 10000000000
  set sHi : ℚ := 1583471839 / 10000000000
  set a : ℚ := 292893218813 / 2000000000000
  set b : ℚ := 585786437627 / 4000000000000
  set ya : ℚ := 207106781187 / 500000000000
  set yb : ℚ := 414213562373 / 1000000000000
  set tLo : ℚ := 5347999967 / 10000000000
  set tHi : ℚ := 5347999968 / 10000000000
  have hq := cos_sq_level_one_bounds
  have hqlo : (qlo : ℝ) < q := by simpa [q, qlo] using hq.1
  have hqhi : q < (qhi : ℝ) := by simpa [q, qhi] using hq.2
  have hbelow : Real.exp (-1) < (qlo : ℝ) := by
    rw [Real.exp_neg]
    refine (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr ?_
    have hone : (1 : ℝ) < (qlo : ℝ) * 2 := by
      rw [← div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      norm_num [qlo]
    have hone' : (1 : ℝ) < 2 * (qlo : ℝ) := by rwa [mul_comm] at hone
    have hmul : 2 * (qlo : ℝ) < Real.exp 1 * (qlo : ℝ) :=
      mul_lt_mul_of_pos_right Real.exp_one_gt_two (by norm_num [qlo])
    have hprod : (1 : ℝ) < Real.exp 1 * (qlo : ℝ) := lt_trans hone' hmul
    rwa [mul_comm] at hprod
  have habove : (b : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg]
    have hmul : (b : ℝ) * Real.exp 1 < 1 := by
      have hb : (b : ℝ) < 15 / 100 := by norm_num [b]
      have h1 : (b : ℝ) * Real.exp 1 < (15 / 100) * Real.exp 1 :=
        mul_lt_mul_of_pos_right hb (Real.exp_pos _)
      have h2 : (15 / 100) * Real.exp 1 < (15 / 100) * 3 :=
        mul_lt_mul_of_pos_left Real.exp_one_lt_three (by norm_num)
      have h3 : (15 / 100 : ℝ) * 3 < 1 := by norm_num
      exact lt_trans (lt_trans h1 h2) h3
    have hinv : (b : ℝ) < 1 * (Real.exp 1)⁻¹ :=
      (lt_mul_inv_iff₀ (Real.exp_pos 1)).mpr hmul
    simpa using hinv
  have hpos_a : (0 : ℝ) < a := by norm_num [a]
  have hf_qlo := negMulLog_of_series qlo ylo sLo sHi 0 (by norm_num [qlo])
    (by norm_num [ylo, qlo]) (by norm_num [ylo]) logSum_level_one_lo.1
    logSum_level_one_lo.2 (by norm_num [sLo])
  have hf_qhi := negMulLog_of_series qhi yhi sLo sHi 0 (by norm_num [qhi])
    (by norm_num [yhi, qhi]) (by norm_num [yhi]) logSum_level_one_hi.1
    logSum_level_one_hi.2 (by norm_num [sLo])
  have hf_a := negMulLog_of_series a ya tLo tHi 2 hpos_a (by norm_num [ya, a])
    (by norm_num [ya]) logSum_level_one_side_lo.1 logSum_level_one_side_lo.2
    (by norm_num [tLo])
  have hf_b := negMulLog_of_series b yb tLo tHi 2 (by norm_num [b])
    (by norm_num [yb, b]) (by norm_num [yb]) logSum_level_one_side_hi.1
    logSum_level_one_side_hi.2 (by norm_num [tLo])
  rw [← negMulLog_eq] at hf_qlo hf_qhi hf_a hf_b
  have hmem_lo : (qlo : ℝ) ∈ Set.Ioi (Real.exp (-1)) := by
    simpa [Set.mem_Ioi] using hbelow
  have hmem_q : q ∈ Set.Ioi (Real.exp (-1)) := by
    rw [Set.mem_Ioi]
    exact lt_trans hbelow hqlo
  have hmem_hi : (qhi : ℝ) ∈ Set.Ioi (Real.exp (-1)) := by
    rw [Set.mem_Ioi]
    exact lt_trans hbelow (lt_trans hqlo hqhi)
  have hdown_hi := negMulLog_anti hmem_q hmem_hi hqhi
  have hdown_lo := negMulLog_anti hmem_lo hmem_q hqlo
  have hmem_a : (a : ℝ) ∈ Set.Ioo 0 (Real.exp (-1)) := by
    refine ⟨hpos_a, ?_⟩
    have ha : (a : ℝ) < b := by norm_num [a, b]
    exact lt_trans ha habove
  have hmem_side : 1 - q ∈ Set.Ioo 0 (Real.exp (-1)) := by
    refine ⟨by linarith [hqhi], ?_⟩
    have hside_hi : 1 - q < (b : ℝ) := by
      have hbq : (b : ℝ) = 1 - (qlo : ℝ) := by norm_num [b, qlo]
      rw [hbq]
      linarith
    exact lt_trans hside_hi habove
  have hmem_b : (b : ℝ) ∈ Set.Ioo 0 (Real.exp (-1)) := by
    refine ⟨by norm_num [b], habove⟩
  have hup_lo := negMulLog_mono hmem_a hmem_side (by
    have haq : (a : ℝ) = 1 - (qhi : ℝ) := by norm_num [a, qhi]
    rw [haq]
    linarith)
  have hup_hi := negMulLog_mono hmem_side hmem_b (by
    have hbq : (b : ℝ) = 1 - (qlo : ℝ) := by norm_num [b, qlo]
    rw [hbq]
    linarith)
  have Hlo : -(qhi : ℝ) *
        (-(0 : ℝ) - (sLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(a : ℝ) * (-(2 : ℝ) - (tLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo)) <
      binaryEntropy q := by
    unfold binaryEntropy
    linarith
  have Hhi : binaryEntropy q <
      -(qlo : ℝ) *
        (-(0 : ℝ) - (sHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(b : ℝ) * (-(2 : ℝ) - (tHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo)) := by
    unfold binaryEntropy
    linarith
  have hprinted_lo : (6008755 / 10000000 : ℝ) <
      -(qhi : ℝ) *
        (-(0 : ℝ) - (sLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(a : ℝ) * (-(2 : ℝ) - (tLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo)) := by
    norm_num [qhi, a, sLo, tLo, logTwoLo, logTwoHi]
  have hprinted_hi :
      -(qlo : ℝ) *
        (-(0 : ℝ) - (sHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(b : ℝ) * (-(2 : ℝ) - (tHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo)) <
        (6008765 / 10000000 : ℝ) := by
    norm_num [qlo, b, sHi, tHi, logTwoLo, logTwoHi]
  constructor
  · simpa only [q] using lt_trans hprinted_lo Hlo
  · simpa only [q] using lt_trans Hhi hprinted_hi

/-- `-x log₂ x` is nonincreasing above `1/e`. -/
theorem negMulLog_anti_le {p r : ℝ} (hp : Real.exp (-1) < p) (hr : p ≤ r) :
    -(r * Real.log r) / Real.log 2 ≤ -(p * Real.log p) / Real.log 2 := by
  rcases hr.eq_or_lt with rfl | hlt
  · rfl
  · exact (negMulLog_anti (by simpa [Set.mem_Ioi] using hp)
      (by simpa [Set.mem_Ioi] using lt_trans hp hlt) hlt).le

/-- `-x log₂ x` is nondecreasing below `1/e`. -/
theorem negMulLog_mono_le {p r : ℝ} (hp : 0 < p) (hr : p ≤ r)
    (hu : r < Real.exp (-1)) :
    -(p * Real.log p) / Real.log 2 ≤ -(r * Real.log r) / Real.log 2 := by
  rcases hr.eq_or_lt with rfl | hlt
  · rfl
  · exact (negMulLog_mono ⟨hp, lt_trans hlt hu⟩ ⟨lt_trans hp hlt, hu⟩ hlt).le

/-- A mass above `1/e`, enclosed by rationals, has an entropy contribution. -/
theorem mass_above (q : ℝ) (qlo qhi ylo yhi sLo0 sHi0 sLo1 sHi1 : ℚ) (k : ℕ)
    (hqlo : (qlo : ℝ) ≤ q) (hqhi : q ≤ (qhi : ℝ))
    (he : Real.exp (-1) < (qlo : ℝ))
    (hylo : (ylo : ℝ) = 1 - (qlo : ℝ) * (2 : ℝ) ^ k)
    (hyhi : (yhi : ℝ) = 1 - (qhi : ℝ) * (2 : ℝ) ^ k)
    (hablo : |(ylo : ℝ)| ≤ 1 / 2) (habhi : |(yhi : ℝ)| ≤ 1 / 2)
    (hsLo0 : sLo0 < logSum 40 ylo) (hsHi0 : logSum 40 ylo < sHi0)
    (hsLo1 : sLo1 < logSum 40 yhi) (hsHi1 : logSum 40 yhi < sHi1)
    (hs0 : (0 : ℚ) < sLo0) (hs1 : (0 : ℚ) < sLo1) (hqpos : (0 : ℝ) < qlo) :
    -(qhi : ℝ) * (-(k : ℝ) - (sLo1 : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo) <
        -(q * Real.log q) / Real.log 2 ∧
      -(q * Real.log q) / Real.log 2 <
        -(qlo : ℝ) * (-(k : ℝ) - (sHi0 : ℝ) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) := by
  have hq_e : Real.exp (-1) < q := lt_of_lt_of_le he hqlo
  have hqhi_pos : (0 : ℝ) < qhi :=
    lt_of_lt_of_le hqpos (le_trans hqlo hqhi)
  have hflo := negMulLog_of_series qlo ylo sLo0 sHi0 k hqpos hylo hablo hsLo0
    hsHi0 hs0
  have hfhi := negMulLog_of_series qhi yhi sLo1 sHi1 k hqhi_pos hyhi habhi hsLo1
    hsHi1 hs1
  simp only [← negMulLog_eq] at hflo hfhi
  have hdown_lo := negMulLog_anti_le he hqlo
  have hdown_hi := negMulLog_anti_le hq_e hqhi
  exact ⟨lt_of_lt_of_le hfhi.1 hdown_hi, lt_of_le_of_lt hdown_lo hflo.2⟩

/-- A mass below `1/e`, enclosed by rationals, has an entropy contribution. -/
theorem mass_below (q : ℝ) (qlo qhi ylo yhi sLo0 sHi0 sLo1 sHi1 : ℚ) (k : ℕ)
    (hqlo : (qlo : ℝ) ≤ q) (hqhi : q ≤ (qhi : ℝ))
    (hu : (qhi : ℝ) < Real.exp (-1)) (hqpos : (0 : ℝ) < qlo)
    (hylo : (ylo : ℝ) = 1 - (qlo : ℝ) * (2 : ℝ) ^ k)
    (hyhi : (yhi : ℝ) = 1 - (qhi : ℝ) * (2 : ℝ) ^ k)
    (hablo : |(ylo : ℝ)| ≤ 1 / 2) (habhi : |(yhi : ℝ)| ≤ 1 / 2)
    (hsLo0 : sLo0 < logSum 40 ylo) (hsHi0 : logSum 40 ylo < sHi0)
    (hsLo1 : sLo1 < logSum 40 yhi) (hsHi1 : logSum 40 yhi < sHi1)
    (hs0 : (0 : ℚ) < sLo0) (hs1 : (0 : ℚ) < sLo1) :
    -(qlo : ℝ) * (-(k : ℝ) - (sLo0 : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo) <
        -(q * Real.log q) / Real.log 2 ∧
      -(q * Real.log q) / Real.log 2 <
        -(qhi : ℝ) * (-(k : ℝ) - (sHi1 : ℝ) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) := by
  have hqhi_pos : (0 : ℝ) < qhi :=
    lt_of_lt_of_le hqpos (le_trans hqlo hqhi)
  have hflo := negMulLog_of_series qlo ylo sLo0 sHi0 k hqpos hylo hablo hsLo0
    hsHi0 hs0
  have hfhi := negMulLog_of_series qhi yhi sLo1 sHi1 k hqhi_pos hyhi habhi hsLo1
    hsHi1 hs1
  simp only [← negMulLog_eq] at hflo hfhi
  have hup_lo := negMulLog_mono_le hqpos hqlo (lt_of_le_of_lt hqhi hu)
  have hup_hi := negMulLog_mono_le (lt_of_lt_of_le hqpos hqlo) hqhi hu
  exact ⟨lt_of_lt_of_le hflo.1 hup_lo, lt_of_le_of_lt hup_hi hfhi.2⟩

end

end BotgeLean
