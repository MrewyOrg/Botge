/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Acceptance

/-!
# Printed mean lifetime and geometric tail

The unique minimum window at `(10, 2, 6)` reciprocates to the printed
mean `2.132055`, and the same window puts `(1 - p_A) ^ 256` in the
printed bin `4.147 × 10⁻⁷¹`.
-/

namespace BotgeLean

@[expose] public section

/-- `tab:evaluated`: `1/p_A` at `(10, 2, 6)` rounds to `2.132055`. -/
theorem exp_tau_window :
    (4264109 / 2000000 : ℝ) <
        1 / (rectangleMass 10 2 (3 / 8) / 1024) ∧
      1 / (rectangleMass 10 2 (3 / 8) / 1024) <
        (4264111 / 2000000 : ℝ) := by
  have h := accept_10_2_6_rectangle
  have hpos : (0 : ℝ) < rectangleMass 10 2 (3 / 8) / 1024 := by
    exact lt_of_lt_of_le (by norm_num) h.1
  refine ⟨?_, ?_⟩
  · have hrec :
        1 / (4690309924 / 10000000000 : ℝ) ≤
          1 / (rectangleMass 10 2 (3 / 8) / 1024) :=
      one_div_le_one_div_of_le hpos h.2
    have hlo :
        (4264109 / 2000000 : ℝ) <
          1 / (4690309924 / 10000000000 : ℝ) := by
      norm_num
    exact lt_of_lt_of_le hlo hrec
  · have hrec :
        1 / (rectangleMass 10 2 (3 / 8) / 1024) ≤
          1 / (4690309921 / 10000000000 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) h.1
    have hhi :
        1 / (4690309921 / 10000000000 : ℝ) <
          (4264111 / 2000000 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hrec hhi

/-- Upper successive squares of `1 - 4690309921/10000000000`. -/
theorem tail_hi_pow :
    ((5309690079 : ℝ) / 10 ^ 10) ^ 256 ≤
      (414675295550504023 : ℝ) / 10 ^ 88 := by
  have s1 : ((5309690079 : ℝ) / 10 ^ 10) ^ 2 ≤
      (281928087350310263 : ℝ) / 10 ^ 18 := by
    norm_num
  have p1 : ((5309690079 : ℝ) / 10 ^ 10) ^ 2 ≤ (281928087350310263 : ℝ) / 10 ^ 18 := s1
  have s2 : ((281928087350310263 : ℝ) / 10 ^ 18) ^ 2 ≤
      (794834464370041738 : ℝ) / 10 ^ 19 := by
    norm_num
  have p2 : ((5309690079 : ℝ) / 10 ^ 10) ^ 4 ≤
      (794834464370041738 : ℝ) / 10 ^ 19 := by
    have hmono : (((5309690079 : ℝ) / 10 ^ 10) ^ 2) ^ 2 ≤
        ((281928087350310263 : ℝ) / 10 ^ 18) ^ 2 := by
      exact pow_le_pow_left₀ (pow_nonneg (by norm_num) _) p1 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 2 = 4 := by norm_num
    rw [hexp] at hmono
    exact le_trans hmono s2
  have s3 : ((794834464370041738 : ℝ) / 10 ^ 19) ^ 2 ≤
      (631761825750411150 : ℝ) / 10 ^ 20 := by
    norm_num
  have p3 : ((5309690079 : ℝ) / 10 ^ 10) ^ 8 ≤
      (631761825750411150 : ℝ) / 10 ^ 20 := by
    have hmono : (((5309690079 : ℝ) / 10 ^ 10) ^ 4) ^ 2 ≤
        ((794834464370041738 : ℝ) / 10 ^ 19) ^ 2 := by
      exact pow_le_pow_left₀ (pow_nonneg (by norm_num) _) p2 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 4 = 8 := by norm_num
    rw [hexp] at hmono
    exact le_trans hmono s3
  have s4 : ((631761825750411150 : ℝ) / 10 ^ 20) ^ 2 ≤
      (399123004475492861 : ℝ) / 10 ^ 22 := by
    norm_num
  have p4 : ((5309690079 : ℝ) / 10 ^ 10) ^ 16 ≤
      (399123004475492861 : ℝ) / 10 ^ 22 := by
    have hmono : (((5309690079 : ℝ) / 10 ^ 10) ^ 8) ^ 2 ≤
        ((631761825750411150 : ℝ) / 10 ^ 20) ^ 2 := by
      exact pow_le_pow_left₀ (pow_nonneg (by norm_num) _) p3 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 8 = 16 := by norm_num
    rw [hexp] at hmono
    exact le_trans hmono s4
  have s5 : ((399123004475492861 : ℝ) / 10 ^ 22) ^ 2 ≤
      (159299172701544295 : ℝ) / 10 ^ 26 := by
    norm_num
  have p5 : ((5309690079 : ℝ) / 10 ^ 10) ^ 32 ≤
      (159299172701544295 : ℝ) / 10 ^ 26 := by
    have hmono : (((5309690079 : ℝ) / 10 ^ 10) ^ 16) ^ 2 ≤
        ((399123004475492861 : ℝ) / 10 ^ 22) ^ 2 := by
      exact pow_le_pow_left₀ (pow_nonneg (by norm_num) _) p4 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 16 = 32 := by norm_num
    rw [hexp] at hmono
    exact le_trans hmono s5
  have s6 : ((159299172701544295 : ℝ) / 10 ^ 26) ^ 2 ≤
      (253762264233964352 : ℝ) / 10 ^ 35 := by
    norm_num
  have p6 : ((5309690079 : ℝ) / 10 ^ 10) ^ 64 ≤
      (253762264233964352 : ℝ) / 10 ^ 35 := by
    have hmono : (((5309690079 : ℝ) / 10 ^ 10) ^ 32) ^ 2 ≤
        ((159299172701544295 : ℝ) / 10 ^ 26) ^ 2 := by
      exact pow_le_pow_left₀ (pow_nonneg (by norm_num) _) p5 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 32 = 64 := by norm_num
    rw [hexp] at hmono
    exact le_trans hmono s6
  have s7 : ((253762264233964352 : ℝ) / 10 ^ 35) ^ 2 ≤
      (643952867491483434 : ℝ) / 10 ^ 53 := by
    norm_num
  have p7 : ((5309690079 : ℝ) / 10 ^ 10) ^ 128 ≤
      (643952867491483434 : ℝ) / 10 ^ 53 := by
    have hmono : (((5309690079 : ℝ) / 10 ^ 10) ^ 64) ^ 2 ≤
        ((253762264233964352 : ℝ) / 10 ^ 35) ^ 2 := by
      exact pow_le_pow_left₀ (pow_nonneg (by norm_num) _) p6 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 64 = 128 := by norm_num
    rw [hexp] at hmono
    exact le_trans hmono s7
  have s8 : ((643952867491483434 : ℝ) / 10 ^ 53) ^ 2 ≤
      (414675295550504023 : ℝ) / 10 ^ 88 := by
    norm_num
  have p8 : ((5309690079 : ℝ) / 10 ^ 10) ^ 256 ≤
      (414675295550504023 : ℝ) / 10 ^ 88 := by
    have hmono : (((5309690079 : ℝ) / 10 ^ 10) ^ 128) ^ 2 ≤
        ((643952867491483434 : ℝ) / 10 ^ 53) ^ 2 := by
      exact pow_le_pow_left₀ (pow_nonneg (by norm_num) _) p7 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 128 = 256 := by norm_num
    rw [hexp] at hmono
    exact le_trans hmono s8
  exact p8

/-- Lower successive squares of `1 - 4690309924/10000000000`. -/
theorem tail_lo_pow :
    ((5309690076 : ℝ) / 10 ^ 10) ^ 256 ≥
      (414675235571371310 : ℝ) / 10 ^ 88 := by
  have s1 : ((5309690076 : ℝ) / 10 ^ 10) ^ 2 ≥
      (281928087031728857 : ℝ) / 10 ^ 18 := by
    norm_num
  have p1 : ((5309690076 : ℝ) / 10 ^ 10) ^ 2 ≥ (281928087031728857 : ℝ) / 10 ^ 18 := s1
  have s2 : ((281928087031728857 : ℝ) / 10 ^ 18) ^ 2 ≥
      (794834462573700809 : ℝ) / 10 ^ 19 := by
    norm_num
  have p2 : ((5309690076 : ℝ) / 10 ^ 10) ^ 4 ≥
      (794834462573700809 : ℝ) / 10 ^ 19 := by
    have hmono : (((5309690076 : ℝ) / 10 ^ 10) ^ 2) ^ 2 ≥
        ((281928087031728857 : ℝ) / 10 ^ 18) ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) p1 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 2 = 4 := by norm_num
    rw [hexp] at hmono
    exact le_trans s2 hmono
  have s3 : ((794834462573700809 : ℝ) / 10 ^ 19) ^ 2 ≥
      (631761822894823792 : ℝ) / 10 ^ 20 := by
    norm_num
  have p3 : ((5309690076 : ℝ) / 10 ^ 10) ^ 8 ≥
      (631761822894823792 : ℝ) / 10 ^ 20 := by
    have hmono : (((5309690076 : ℝ) / 10 ^ 10) ^ 4) ^ 2 ≥
        ((794834462573700809 : ℝ) / 10 ^ 19) ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) p2 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 4 = 8 := by norm_num
    rw [hexp] at hmono
    exact le_trans s3 hmono
  have s4 : ((631761822894823792 : ℝ) / 10 ^ 20) ^ 2 ≥
      (399123000867390703 : ℝ) / 10 ^ 22 := by
    norm_num
  have p4 : ((5309690076 : ℝ) / 10 ^ 10) ^ 16 ≥
      (399123000867390703 : ℝ) / 10 ^ 22 := by
    have hmono : (((5309690076 : ℝ) / 10 ^ 10) ^ 8) ^ 2 ≥
        ((631761822894823792 : ℝ) / 10 ^ 20) ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) p3 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 8 = 16 := by norm_num
    rw [hexp] at hmono
    exact le_trans s4 hmono
  have s5 : ((399123000867390703 : ℝ) / 10 ^ 22) ^ 2 ≥
      (159299169821391159 : ℝ) / 10 ^ 26 := by
    norm_num
  have p5 : ((5309690076 : ℝ) / 10 ^ 10) ^ 32 ≥
      (159299169821391159 : ℝ) / 10 ^ 26 := by
    have hmono : (((5309690076 : ℝ) / 10 ^ 10) ^ 16) ^ 2 ≥
        ((399123000867390703 : ℝ) / 10 ^ 22) ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) p4 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 16 = 32 := by norm_num
    rw [hexp] at hmono
    exact le_trans s5 hmono
  have s6 : ((159299169821391159 : ℝ) / 10 ^ 26) ^ 2 ≥
      (253762255057844197 : ℝ) / 10 ^ 35 := by
    norm_num
  have p6 : ((5309690076 : ℝ) / 10 ^ 10) ^ 64 ≥
      (253762255057844197 : ℝ) / 10 ^ 35 := by
    have hmono : (((5309690076 : ℝ) / 10 ^ 10) ^ 32) ^ 2 ≥
        ((159299169821391159 : ℝ) / 10 ^ 26) ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) p5 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 32 = 64 := by norm_num
    rw [hexp] at hmono
    exact le_trans s6 hmono
  have s7 : ((253762255057844197 : ℝ) / 10 ^ 35) ^ 2 ≥
      (643952820920423727 : ℝ) / 10 ^ 53 := by
    norm_num
  have p7 : ((5309690076 : ℝ) / 10 ^ 10) ^ 128 ≥
      (643952820920423727 : ℝ) / 10 ^ 53 := by
    have hmono : (((5309690076 : ℝ) / 10 ^ 10) ^ 64) ^ 2 ≥
        ((253762255057844197 : ℝ) / 10 ^ 35) ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) p6 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 64 = 128 := by norm_num
    rw [hexp] at hmono
    exact le_trans s7 hmono
  have s8 : ((643952820920423727 : ℝ) / 10 ^ 53) ^ 2 ≥
      (414675235571371310 : ℝ) / 10 ^ 88 := by
    norm_num
  have p8 : ((5309690076 : ℝ) / 10 ^ 10) ^ 256 ≥
      (414675235571371310 : ℝ) / 10 ^ 88 := by
    have hmono : (((5309690076 : ℝ) / 10 ^ 10) ^ 128) ^ 2 ≥
        ((643952820920423727 : ℝ) / 10 ^ 53) ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) p7 2
    rw [← pow_mul] at hmono
    have hexp : 2 * 128 = 256 := by norm_num
    rw [hexp] at hmono
    exact le_trans s8 hmono
  exact p8

/-- `tab:evaluated`: `(1 - p_A) ^ 256` at `(10, 2, 6)` rounds to
`4.147 × 10⁻⁷¹`. -/
theorem tail_window :
    (41465 : ℝ) / 10 ^ 75 <
        (1 - rectangleMass 10 2 (3 / 8) / 1024) ^ 256 ∧
      (1 - rectangleMass 10 2 (3 / 8) / 1024) ^ 256 <
        (41475 : ℝ) / 10 ^ 75 := by
  have h := accept_10_2_6_rectangle
  have hbase_lo :
      (5309690076 : ℝ) / 10 ^ 10 ≤
        1 - rectangleMass 10 2 (3 / 8) / 1024 := by
    have hsub :
        (5309690076 : ℝ) / 10 ^ 10 =
          1 - (4690309924 / 10000000000 : ℝ) := by
      norm_num
    linarith [h.2, hsub]
  have hbase_hi :
      1 - rectangleMass 10 2 (3 / 8) / 1024 ≤
        (5309690079 : ℝ) / 10 ^ 10 := by
    have hsub :
        (5309690079 : ℝ) / 10 ^ 10 =
          1 - (4690309921 / 10000000000 : ℝ) := by
      norm_num
    linarith [h.1, hsub]
  have hpow_lo :
      ((5309690076 : ℝ) / 10 ^ 10) ^ 256 ≤
        (1 - rectangleMass 10 2 (3 / 8) / 1024) ^ 256 := by
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (5309690076 : ℝ) / 10 ^ 10)
      hbase_lo 256
  have hpow_hi :
      (1 - rectangleMass 10 2 (3 / 8) / 1024) ^ 256 ≤
        ((5309690079 : ℝ) / 10 ^ 10) ^ 256 := by
    have hnn : (0 : ℝ) ≤ 1 - rectangleMass 10 2 (3 / 8) / 1024 := by
      exact le_trans (by norm_num : (0 : ℝ) ≤ (5309690076 : ℝ) / 10 ^ 10) hbase_lo
    exact pow_le_pow_left₀ hnn hbase_hi 256
  have hlo_num :
      (41465 : ℝ) / 10 ^ 75 < (414675235571371310 : ℝ) / 10 ^ 88 := by
    norm_num
  have hhi_num :
      (414675295550504023 : ℝ) / 10 ^ 88 < (41475 : ℝ) / 10 ^ 75 := by
    norm_num
  refine ⟨?_, ?_⟩
  · exact lt_of_lt_of_le hlo_num (le_trans tail_lo_pow hpow_lo)
  · exact lt_of_le_of_lt (le_trans hpow_hi tail_hi_pow) hhi_num

end

end BotgeLean
