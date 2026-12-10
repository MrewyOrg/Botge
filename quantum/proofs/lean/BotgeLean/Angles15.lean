/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Enclose

/-!
# Sine enclosures for the evaluation table

Each folded argument `t ∈ (0, 1/2]` has `sin(π t)` inside a 12-decimal
window of the degree-16 double-angle polynomial, plus `angleErr`.
-/

namespace BotgeLean

@[expose] public section
theorem sinCenters_60 :
    (460757019671 / 500000000000 ≤
        2 * sinPoly (58598066097231 / 100000000000000) *
          cosPoly (58598066097231 / 100000000000000) ∧
      2 * sinPoly (58598066097231 / 100000000000000) *
          cosPoly (58598066097231 / 100000000000000) ≤
        921514039343 / 1000000000000) ∧
    (922108668743 / 1000000000000 ≤
        2 * sinPoly (29337382568313 / 50000000000000) *
          cosPoly (29337382568313 / 50000000000000) ∧
      2 * sinPoly (29337382568313 / 50000000000000) *
          cosPoly (29337382568313 / 50000000000000) ≤
        115263583593 / 125000000000) ∧
    (923879532511 / 1000000000000 ≤
        2 * sinPoly (58904862254809 / 100000000000000) *
          cosPoly (58904862254809 / 100000000000000) ∧
      2 * sinPoly (58904862254809 / 100000000000000) *
          cosPoly (58904862254809 / 100000000000000) ≤
        28871235391 / 31250000000) ∧
    (925630830509 / 1000000000000 ≤
        2 * sinPoly (59134959372991 / 100000000000000) *
          cosPoly (59134959372991 / 100000000000000) ∧
      2 * sinPoly (59134959372991 / 100000000000000) *
          cosPoly (59134959372991 / 100000000000000) ≤
        92563083051 / 100000000000) ∧
    (463105121069 / 500000000000 ≤
        2 * sinPoly (29605829206193 / 50000000000000) *
          cosPoly (29605829206193 / 50000000000000) ∧
      2 * sinPoly (29605829206193 / 50000000000000) *
          cosPoly (29605829206193 / 50000000000000) ≤
        926210242139 / 1000000000000) ∧
    (115805174577 / 125000000000 ≤
        2 * sinPoly (59242338028143 / 100000000000000) *
          cosPoly (59242338028143 / 100000000000000) ∧
      2 * sinPoly (59242338028143 / 100000000000000) *
          cosPoly (59242338028143 / 100000000000000) ≤
        926441396617 / 1000000000000) ∧
    (926672202293 / 1000000000000 ≤
        2 * sinPoly (59273017643901 / 100000000000000) *
          cosPoly (59273017643901 / 100000000000000) ∧
      2 * sinPoly (59273017643901 / 100000000000000) *
          cosPoly (59273017643901 / 100000000000000) ≤
        463336101147 / 500000000000) ∧
    (463451329541 / 500000000000 ≤
        2 * sinPoly (59303697259659 / 100000000000000) *
          cosPoly (59303697259659 / 100000000000000) ∧
      2 * sinPoly (59303697259659 / 100000000000000) *
          cosPoly (59303697259659 / 100000000000000) ≤
        926902659083 / 1000000000000) ∧
    (927132766897 / 1000000000000 ≤
        2 * sinPoly (59334376875417 / 100000000000000) *
          cosPoly (59334376875417 / 100000000000000) ∧
      2 * sinPoly (59334376875417 / 100000000000000) *
          cosPoly (59334376875417 / 100000000000000) ≤
        463566383449 / 500000000000) ∧
    (18547250513 / 20000000000 ≤
        2 * sinPoly (29682528245587 / 50000000000000) *
          cosPoly (29682528245587 / 50000000000000) ∧
      2 * sinPoly (29682528245587 / 50000000000000) *
          cosPoly (29682528245587 / 50000000000000) ≤
        927362525651 / 1000000000000) ∧
    (928506080473 / 1000000000000 ≤
        2 * sinPoly (59518454569963 / 100000000000000) *
          cosPoly (59518454569963 / 100000000000000) ∧
      2 * sinPoly (59518454569963 / 100000000000000) *
          cosPoly (59518454569963 / 100000000000000) ≤
        464253040237 / 500000000000) ∧
    (185792211191 / 200000000000 ≤
        2 * sinPoly (29789906900739 / 50000000000000) *
          cosPoly (29789906900739 / 50000000000000) ∧
      2 * sinPoly (29789906900739 / 50000000000000) *
          cosPoly (29789906900739 / 50000000000000) ≤
        232240263989 / 250000000000) ∧
    (929414632439 / 1000000000000 ≤
        2 * sinPoly (29820586516497 / 50000000000000) *
          cosPoly (29820586516497 / 50000000000000) ∧
      2 * sinPoly (29820586516497 / 50000000000000) *
          cosPoly (29820586516497 / 50000000000000) ≤
        23235365811 / 25000000000) ∧
    (929640895843 / 1000000000000 ≤
        2 * sinPoly (59671852648751 / 100000000000000) *
          cosPoly (59671852648751 / 100000000000000) ∧
      2 * sinPoly (59671852648751 / 100000000000000) *
          cosPoly (59671852648751 / 100000000000000) ≤
        232410223961 / 250000000000) ∧
    (1815969699 / 1953125000 ≤
        2 * sinPoly (29845130209103 / 50000000000000) *
          cosPoly (29845130209103 / 50000000000000) ∧
      2 * sinPoly (29845130209103 / 50000000000000) *
          cosPoly (29845130209103 / 50000000000000) ≤
        929776485889 / 1000000000000) ∧
    (929866809241 / 1000000000000 ≤
        2 * sinPoly (59702532264509 / 100000000000000) *
          cosPoly (59702532264509 / 100000000000000) ∧
      2 * sinPoly (59702532264509 / 100000000000000) *
          cosPoly (59702532264509 / 100000000000000) ≤
        464933404621 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_191_512 :
    (460757019671 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (191 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (191 / 512 : ℚ)) ≤ (921514039343 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 58598066097231 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 191 / 512) (mid := 58598066097231 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_765_2048 :
    (922108668743 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (765 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (765 / 2048 : ℚ)) ≤ (115263583593 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 29337382568313 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 765 / 2048) (mid := 29337382568313 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_3_8 :
    (923879532511 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 8 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 8 : ℚ)) ≤ (28871235391 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 58904862254809 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 8) (mid := 58904862254809 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_771_2048 :
    (925630830509 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (771 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (771 / 2048 : ℚ)) ≤ (92563083051 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 59134959372991 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 771 / 2048) (mid := 59134959372991 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_193_512 :
    (463105121069 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (193 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (193 / 512 : ℚ)) ≤ (926210242139 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 29605829206193 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 193 / 512) (mid := 29605829206193 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_1931_5120 :
    (115805174577 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1931 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1931 / 5120 : ℚ)) ≤ (926441396617 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 59242338028143 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1931 / 5120) (mid := 59242338028143 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_483_1280 :
    (926672202293 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (483 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (483 / 1280 : ℚ)) ≤ (463336101147 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 59273017643901 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 483 / 1280) (mid := 59273017643901 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_1933_5120 :
    (463451329541 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1933 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1933 / 5120 : ℚ)) ≤ (926902659083 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 59303697259659 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1933 / 5120) (mid := 59303697259659 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_967_2560 :
    (927132766897 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (967 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (967 / 2560 : ℚ)) ≤ (463566383449 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 59334376875417 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 967 / 2560) (mid := 59334376875417 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_387_1024 :
    (18547250513 / 20000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (387 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (387 / 1024 : ℚ)) ≤ (927362525651 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 29682528245587 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 387 / 1024) (mid := 29682528245587 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_97_256 :
    (928506080473 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (97 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (97 / 256 : ℚ)) ≤ (464253040237 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 59518454569963 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 97 / 256) (mid := 59518454569963 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_971_2560 :
    (185792211191 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (971 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (971 / 2560 : ℚ)) ≤ (232240263989 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 29789906900739 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 971 / 2560) (mid := 29789906900739 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_243_640 :
    (929414632439 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (243 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (243 / 640 : ℚ)) ≤ (23235365811 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 29820586516497 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 243 / 640) (mid := 29820586516497 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_389_1024 :
    (929640895843 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (389 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (389 / 1024 : ℚ)) ≤ (232410223961 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 59671852648751 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 389 / 1024) (mid := 59671852648751 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_19_50 :
    (1815969699 / 1953125000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 50 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 50 : ℚ)) ≤ (929776485889 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 29845130209103 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 50) (mid := 29845130209103 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_973_2560 :
    (929866809241 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (973 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (973 / 2560 : ℚ)) ≤ (464933404621 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_60
  refine sin_interval (mid := 59702532264509 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 973 / 2560) (mid := 59702532264509 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_61 :
    (232523093137 / 250000000000 ≤
        2 * sinPoly (59733211880267 / 100000000000000) *
          cosPoly (59733211880267 / 100000000000000) ∧
      2 * sinPoly (59733211880267 / 100000000000000) *
          cosPoly (59733211880267 / 100000000000000) ≤
        930092372549 / 1000000000000) ∧
    (11628969821 / 12500000000 ≤
        2 * sinPoly (2390555659841 / 4000000000000) *
          cosPoly (2390555659841 / 4000000000000) ∧
      2 * sinPoly (2390555659841 / 4000000000000) *
          cosPoly (2390555659841 / 4000000000000) ≤
        930317585681 / 1000000000000) ∧
    (116317806069 / 125000000000 ≤
        2 * sinPoly (29897285555891 / 50000000000000) *
          cosPoly (29897285555891 / 50000000000000) ∧
      2 * sinPoly (29897285555891 / 50000000000000) *
          cosPoly (29897285555891 / 50000000000000) ≤
        930542448553 / 1000000000000) ∧
    (465383480539 / 500000000000 ≤
        2 * sinPoly (2991262536377 / 5000000000000) *
          cosPoly (2991262536377 / 5000000000000) ∧
      2 * sinPoly (2991262536377 / 5000000000000) *
          cosPoly (2991262536377 / 5000000000000) ≤
        930766961079 / 1000000000000) ∧
    (931326709081 / 1000000000000 ≤
        2 * sinPoly (29950974883467 / 50000000000000) *
          cosPoly (29950974883467 / 50000000000000) ∧
      2 * sinPoly (29950974883467 / 50000000000000) *
          cosPoly (29950974883467 / 50000000000000) ≤
        465663354541 / 500000000000) ∧
    (466496399417 / 500000000000 ≤
        2 * sinPoly (60132046885117 / 100000000000000) *
          cosPoly (60132046885117 / 100000000000000) ∧
      2 * sinPoly (60132046885117 / 100000000000000) *
          cosPoly (60132046885117 / 100000000000000) ≤
        186598559767 / 200000000000) ∧
    (933873303123 / 1000000000000 ≤
        2 * sinPoly (15063691337037 / 25000000000000) *
          cosPoly (15063691337037 / 25000000000000) ∧
      2 * sinPoly (15063691337037 / 25000000000000) *
          cosPoly (15063691337037 / 25000000000000) ≤
        233468325781 / 250000000000) ∧
    (934639129819 / 1000000000000 ≤
        2 * sinPoly (603621440033 / 1000000000000) *
          cosPoly (603621440033 / 1000000000000) ∧
      2 * sinPoly (603621440033 / 1000000000000) *
          cosPoly (603621440033 / 1000000000000) ≤
        46731956491 / 50000000000) ∧
    (233687045457 / 250000000000 ≤
        2 * sinPoly (60377483811179 / 100000000000000) *
          cosPoly (60377483811179 / 100000000000000) ∧
      2 * sinPoly (60377483811179 / 100000000000000) *
          cosPoly (60377483811179 / 100000000000000) ≤
        934748181829 / 1000000000000) ∧
    (467591754969 / 500000000000 ≤
        2 * sinPoly (30219421521347 / 50000000000000) *
          cosPoly (30219421521347 / 50000000000000) ∧
      2 * sinPoly (30219421521347 / 50000000000000) *
          cosPoly (30219421521347 / 50000000000000) ≤
        935183509939 / 1000000000000) ∧
    (116925080737 / 125000000000 ≤
        2 * sinPoly (15117380664613 / 25000000000000) *
          cosPoly (15117380664613 / 25000000000000) ∧
      2 * sinPoly (15117380664613 / 25000000000000) *
          cosPoly (15117380664613 / 25000000000000) ≤
        935400645897 / 1000000000000) ∧
    (11695217871 / 12500000000 ≤
        2 * sinPoly (6050020227421 / 10000000000000) *
          cosPoly (6050020227421 / 10000000000000) ∧
      2 * sinPoly (6050020227421 / 10000000000000) *
          cosPoly (6050020227421 / 10000000000000) ≤
        935617429681 / 1000000000000) ∧
    (935833861207 / 1000000000000 ≤
        2 * sinPoly (60530881889967 / 100000000000000) *
          cosPoly (60530881889967 / 100000000000000) ∧
      2 * sinPoly (60530881889967 / 100000000000000) *
          cosPoly (60530881889967 / 100000000000000) ≤
        116979232651 / 125000000000) ∧
    (468024970199 / 500000000000 ≤
        2 * sinPoly (2422462460229 / 4000000000000) *
          cosPoly (2422462460229 / 4000000000000) ∧
      2 * sinPoly (2422462460229 / 4000000000000) *
          cosPoly (2422462460229 / 4000000000000) ≤
        936049940399 / 1000000000000) ∧
    (93626566717 / 100000000000 ≤
        2 * sinPoly (60592241121483 / 100000000000000) *
          cosPoly (60592241121483 / 100000000000000) ∧
      2 * sinPoly (60592241121483 / 100000000000000) *
          cosPoly (60592241121483 / 100000000000000) ≤
        936265667171 / 1000000000000) ∧
    (468240520721 / 500000000000 ≤
        2 * sinPoly (60622920737241 / 100000000000000) *
          cosPoly (60622920737241 / 100000000000000) ∧
      2 * sinPoly (60622920737241 / 100000000000000) *
          cosPoly (60622920737241 / 100000000000000) ≤
        936481041443 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_1947_5120 :
    (232523093137 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1947 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1947 / 5120 : ℚ)) ≤ (930092372549 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 59733211880267 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1947 / 5120) (mid := 59733211880267 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_487_1280 :
    (11628969821 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (487 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (487 / 1280 : ℚ)) ≤ (930317585681 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 2390555659841 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 487 / 1280) (mid := 2390555659841 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_1949_5120 :
    (116317806069 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1949 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1949 / 5120 : ℚ)) ≤ (930542448553 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 29897285555891 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1949 / 5120) (mid := 29897285555891 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_195_512 :
    (465383480539 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (195 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (195 / 512 : ℚ)) ≤ (930766961079 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 2991262536377 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 195 / 512) (mid := 2991262536377 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_781_2048 :
    (931326709081 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (781 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (781 / 2048 : ℚ)) ≤ (465663354541 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 29950974883467 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 781 / 2048) (mid := 29950974883467 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_49_128 :
    (466496399417 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (49 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (49 / 128 : ℚ)) ≤ (186598559767 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 60132046885117 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 49 / 128) (mid := 60132046885117 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_491_1280 :
    (933873303123 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (491 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (491 / 1280 : ℚ)) ≤ (233468325781 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 15063691337037 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 491 / 1280) (mid := 15063691337037 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_787_2048 :
    (934639129819 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (787 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (787 / 2048 : ℚ)) ≤ (46731956491 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 603621440033 / 1000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 787 / 2048) (mid := 603621440033 / 1000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_123_320 :
    (233687045457 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 320 : ℚ)) ≤ (934748181829 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 60377483811179 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 123 / 320) (mid := 60377483811179 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_197_512 :
    (467591754969 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (197 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (197 / 512 : ℚ)) ≤ (935183509939 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 30219421521347 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 197 / 512) (mid := 30219421521347 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1971_5120 :
    (116925080737 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1971 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1971 / 5120 : ℚ)) ≤ (935400645897 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 15117380664613 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1971 / 5120) (mid := 15117380664613 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_493_1280 :
    (11695217871 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (493 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (493 / 1280 : ℚ)) ≤ (935617429681 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 6050020227421 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 493 / 1280) (mid := 6050020227421 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1973_5120 :
    (935833861207 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1973 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1973 / 5120 : ℚ)) ≤ (116979232651 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 60530881889967 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1973 / 5120) (mid := 60530881889967 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_987_2560 :
    (468024970199 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (987 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (987 / 2560 : ℚ)) ≤ (936049940399 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 2422462460229 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 987 / 2560) (mid := 2422462460229 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_395_1024 :
    (93626566717 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (395 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (395 / 1024 : ℚ)) ≤ (936265667171 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 60592241121483 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 395 / 1024) (mid := 60592241121483 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_247_640 :
    (468240520721 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (247 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (247 / 640 : ℚ)) ≤ (936481041443 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_61
  refine sin_interval (mid := 60622920737241 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 247 / 640) (mid := 60622920737241 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_62 :
    (468455366081 / 500000000000 ≤
        2 * sinPoly (15171069992189 / 25000000000000) *
          cosPoly (15171069992189 / 25000000000000) ∧
      2 * sinPoly (15171069992189 / 25000000000000) *
          cosPoly (15171069992189 / 25000000000000) ≤
        936910732163 / 1000000000000) ∧
    (117167376489 / 125000000000 ≤
        2 * sinPoly (60745639200271 / 100000000000000) *
          cosPoly (60745639200271 / 100000000000000) ∧
      2 * sinPoly (60745639200271 / 100000000000000) *
          cosPoly (60745639200271 / 100000000000000) ≤
        937339011913 / 1000000000000) ∧
    (938403534063 / 1000000000000 ≤
        2 * sinPoly (3044951863953 / 5000000000000) *
          cosPoly (3044951863953 / 5000000000000) ∧
      2 * sinPoly (3044951863953 / 5000000000000) *
          cosPoly (3044951863953 / 5000000000000) ≤
        58650220879 / 62500000000) ∧
    (938615378899 / 1000000000000 ≤
        2 * sinPoly (30464858447409 / 50000000000000) *
          cosPoly (30464858447409 / 50000000000000) ∧
      2 * sinPoly (30464858447409 / 50000000000000) *
          cosPoly (30464858447409 / 50000000000000) ≤
        9386153789 / 10000000000) ∧
    (18776537407 / 20000000000 ≤
        2 * sinPoly (2438415860423 / 4000000000000) *
          cosPoly (2438415860423 / 4000000000000) ∧
      2 * sinPoly (2438415860423 / 4000000000000) *
          cosPoly (2438415860423 / 4000000000000) ≤
        938826870351 / 1000000000000) ∧
    (939038008337 / 1000000000000 ≤
        2 * sinPoly (60991076126333 / 100000000000000) *
          cosPoly (60991076126333 / 100000000000000) ∧
      2 * sinPoly (60991076126333 / 100000000000000) *
          cosPoly (60991076126333 / 100000000000000) ≤
        469519004169 / 500000000000) ∧
    (939248792781 / 1000000000000 ≤
        2 * sinPoly (61021755742091 / 100000000000000) *
          cosPoly (61021755742091 / 100000000000000) ∧
      2 * sinPoly (61021755742091 / 100000000000000) *
          cosPoly (61021755742091 / 100000000000000) ≤
        469624396391 / 500000000000) ∧
    (469729611801 / 500000000000 ≤
        2 * sinPoly (61052435357849 / 100000000000000) *
          cosPoly (61052435357849 / 100000000000000) ∧
      2 * sinPoly (61052435357849 / 100000000000000) *
          cosPoly (61052435357849 / 100000000000000) ≤
        939459223603 / 1000000000000) ∧
    (469991876517 / 500000000000 ≤
        2 * sinPoly (61129134397243 / 100000000000000) *
          cosPoly (61129134397243 / 100000000000000) ∧
      2 * sinPoly (61129134397243 / 100000000000000) *
          cosPoly (61129134397243 / 100000000000000) ≤
        187996750607 / 200000000000) ∧
    (941544065183 / 1000000000000 ≤
        2 * sinPoly (30679615757713 / 50000000000000) *
          cosPoly (30679615757713 / 50000000000000) ∧
      2 * sinPoly (30679615757713 / 50000000000000) *
          cosPoly (30679615757713 / 50000000000000) ≤
        29423252037 / 31250000000) ∧
    (471542218733 / 500000000000 ≤
        2 * sinPoly (7698666079201 / 12500000000000) *
          cosPoly (7698666079201 / 12500000000000) ∧
      2 * sinPoly (7698666079201 / 12500000000000) *
          cosPoly (7698666079201 / 12500000000000) ≤
        943084437467 / 1000000000000) ∧
    (943186419177 / 1000000000000 ≤
        2 * sinPoly (61604668441487 / 100000000000000) *
          cosPoly (61604668441487 / 100000000000000) ∧
      2 * sinPoly (61604668441487 / 100000000000000) *
          cosPoly (61604668441487 / 100000000000000) ≤
        471593209589 / 500000000000) ∧
    (943593458161 / 1000000000000 ≤
        2 * sinPoly (61666027673003 / 100000000000000) *
          cosPoly (61666027673003 / 100000000000000) ∧
      2 * sinPoly (61666027673003 / 100000000000000) *
          cosPoly (61666027673003 / 100000000000000) ≤
        471796729081 / 500000000000) ∧
    (235949111201 / 250000000000 ≤
        2 * sinPoly (1542417682219 / 2500000000000) *
          cosPoly (1542417682219 / 2500000000000) ∧
      2 * sinPoly (1542417682219 / 2500000000000) *
          cosPoly (1542417682219 / 2500000000000) ≤
        188759288961 / 200000000000) ∧
    (58999942257 / 62500000000 ≤
        2 * sinPoly (30863693452259 / 50000000000000) *
          cosPoly (30863693452259 / 50000000000000) ∧
      2 * sinPoly (30863693452259 / 50000000000000) *
          cosPoly (30863693452259 / 50000000000000) ≤
        943999076113 / 1000000000000) ∧
    (118025169001 / 125000000000 ≤
        2 * sinPoly (15439516630069 / 25000000000000) *
          cosPoly (15439516630069 / 25000000000000) ∧
      2 * sinPoly (15439516630069 / 25000000000000) *
          cosPoly (15439516630069 / 25000000000000) ≤
        944201352009 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_989_2560 :
    (468455366081 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (989 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (989 / 2560 : ℚ)) ≤ (936910732163 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 15171069992189 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 989 / 2560) (mid := 15171069992189 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_99_256 :
    (117167376489 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (99 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (99 / 256 : ℚ)) ≤ (937339011913 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 60745639200271 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 99 / 256) (mid := 60745639200271 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_397_1024 :
    (938403534063 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (397 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (397 / 1024 : ℚ)) ≤ (58650220879 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 3044951863953 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 397 / 1024) (mid := 3044951863953 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_993_2560 :
    (938615378899 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (993 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (993 / 2560 : ℚ)) ≤ (9386153789 / 10000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 30464858447409 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 993 / 2560) (mid := 30464858447409 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_1987_5120 :
    (18776537407 / 20000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1987 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1987 / 5120 : ℚ)) ≤ (938826870351 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 2438415860423 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1987 / 5120) (mid := 2438415860423 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_497_1280 :
    (939038008337 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (497 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (497 / 1280 : ℚ)) ≤ (469519004169 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 60991076126333 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 497 / 1280) (mid := 60991076126333 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_1989_5120 :
    (939248792781 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1989 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1989 / 5120 : ℚ)) ≤ (469624396391 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 61021755742091 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1989 / 5120) (mid := 61021755742091 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_199_512 :
    (469729611801 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (199 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (199 / 512 : ℚ)) ≤ (939459223603 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 61052435357849 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 199 / 512) (mid := 61052435357849 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_797_2048 :
    (469991876517 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (797 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (797 / 2048 : ℚ)) ≤ (187996750607 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 61129134397243 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 797 / 2048) (mid := 61129134397243 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_25_64 :
    (941544065183 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (25 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (25 / 64 : ℚ)) ≤ (29423252037 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 30679615757713 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 25 / 64) (mid := 30679615757713 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_803_2048 :
    (471542218733 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (803 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (803 / 2048 : ℚ)) ≤ (943084437467 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 7698666079201 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 803 / 2048) (mid := 7698666079201 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_251_640 :
    (943186419177 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (251 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (251 / 640 : ℚ)) ≤ (471593209589 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 61604668441487 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 251 / 640) (mid := 61604668441487 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_201_512 :
    (943593458161 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (201 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (201 / 512 : ℚ)) ≤ (471796729081 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 61666027673003 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 201 / 512) (mid := 61666027673003 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2011_5120 :
    (235949111201 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2011 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2011 / 5120 : ℚ)) ≤ (188759288961 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 1542417682219 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2011 / 5120) (mid := 1542417682219 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_503_1280 :
    (58999942257 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (503 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (503 / 1280 : ℚ)) ≤ (943999076113 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 30863693452259 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 503 / 1280) (mid := 30863693452259 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2013_5120 :
    (118025169001 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2013 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2013 / 5120 : ℚ)) ≤ (944201352009 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_62
  refine sin_interval (mid := 15439516630069 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2013 / 5120) (mid := 15439516630069 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_63 :
    (29512602263 / 31250000000 ≤
        2 * sinPoly (30894373068017 / 50000000000000) *
          cosPoly (30894373068017 / 50000000000000) ∧
      2 * sinPoly (30894373068017 / 50000000000000) *
          cosPoly (30894373068017 / 50000000000000) ≤
        944403272417 / 1000000000000) ∧
    (944604837261 / 1000000000000 ≤
        2 * sinPoly (61819425751791 / 100000000000000) *
          cosPoly (61819425751791 / 100000000000000) ∧
      2 * sinPoly (61819425751791 / 100000000000000) *
          cosPoly (61819425751791 / 100000000000000) ≤
        472302418631 / 500000000000) ∧
    (472403023233 / 500000000000 ≤
        2 * sinPoly (61850105367549 / 100000000000000) *
          cosPoly (61850105367549 / 100000000000000) ∧
      2 * sinPoly (61850105367549 / 100000000000000) *
          cosPoly (61850105367549 / 100000000000000) ≤
        944806046467 / 1000000000000) ∧
    (47280366269 / 50000000000 ≤
        2 * sinPoly (3098641191529 / 5000000000000) *
          cosPoly (3098641191529 / 5000000000000) ∧
      2 * sinPoly (3098641191529 / 5000000000000) *
          cosPoly (3098641191529 / 5000000000000) ≤
        945607325381 / 1000000000000) ∧
    (946005829037 / 1000000000000 ≤
        2 * sinPoly (12406836612419 / 20000000000000) *
          cosPoly (12406836612419 / 20000000000000) ∧
      2 * sinPoly (12406836612419 / 20000000000000) *
          cosPoly (12406836612419 / 20000000000000) ≤
        473002914519 / 500000000000) ∧
    (473201454013 / 500000000000 ≤
        2 * sinPoly (62095542293611 / 100000000000000) *
          cosPoly (62095542293611 / 100000000000000) ∧
      2 * sinPoly (62095542293611 / 100000000000000) *
          cosPoly (62095542293611 / 100000000000000) ≤
        946402908027 / 1000000000000) ∧
    (946600913083 / 1000000000000 ≤
        2 * sinPoly (7765777738671 / 12500000000000) *
          cosPoly (7765777738671 / 12500000000000) ∧
      2 * sinPoly (7765777738671 / 12500000000000) *
          cosPoly (7765777738671 / 12500000000000) ≤
        236650228271 / 250000000000) ∧
    (946798561749 / 1000000000000 ≤
        2 * sinPoly (31078450762563 / 50000000000000) *
          cosPoly (31078450762563 / 50000000000000) ∧
      2 * sinPoly (31078450762563 / 50000000000000) *
          cosPoly (31078450762563 / 50000000000000) ≤
        3787194247 / 4000000000) ∧
    (18939917079 / 20000000000 ≤
        2 * sinPoly (15546895285221 / 25000000000000) *
          cosPoly (15546895285221 / 25000000000000) ∧
      2 * sinPoly (15546895285221 / 25000000000000) *
          cosPoly (15546895285221 / 25000000000000) ≤
        946995853951 / 1000000000000) ∧
    (947192789611 / 1000000000000 ≤
        2 * sinPoly (31109130378321 / 50000000000000) *
          cosPoly (31109130378321 / 50000000000000) ∧
      2 * sinPoly (31109130378321 / 50000000000000) *
          cosPoly (31109130378321 / 50000000000000) ≤
        236798197403 / 250000000000) ∧
    (473694684329 / 500000000000 ≤
        2 * sinPoly (62248940372399 / 100000000000000) *
          cosPoly (62248940372399 / 100000000000000) ∧
      2 * sinPoly (62248940372399 / 100000000000000) *
          cosPoly (62248940372399 / 100000000000000) ≤
        947389368659 / 1000000000000) ∧
    (947585591017 / 1000000000000 ≤
        2 * sinPoly (62279619988157 / 100000000000000) *
          cosPoly (62279619988157 / 100000000000000) ∧
      2 * sinPoly (62279619988157 / 100000000000000) *
          cosPoly (62279619988157 / 100000000000000) ≤
        473792795509 / 500000000000) ∧
    (947976965377 / 1000000000000 ≤
        2 * sinPoly (7792622402459 / 12500000000000) *
          cosPoly (7792622402459 / 12500000000000) ∧
      2 * sinPoly (7792622402459 / 12500000000000) *
          cosPoly (7792622402459 / 12500000000000) ≤
        473988482689 / 500000000000) ∧
    (474037292961 / 500000000000 ≤
        2 * sinPoly (62356319027551 / 100000000000000) *
          cosPoly (62356319027551 / 100000000000000) ∧
      2 * sinPoly (62356319027551 / 100000000000000) *
          cosPoly (62356319027551 / 100000000000000) ≤
        948074585923 / 1000000000000) ∧
    (948755430601 / 1000000000000 ≤
        2 * sinPoly (62463697682703 / 100000000000000) *
          cosPoly (62463697682703 / 100000000000000) ∧
      2 * sinPoly (62463697682703 / 100000000000000) *
          cosPoly (62463697682703 / 100000000000000) ≤
        474377715301 / 500000000000) ∧
    (949528180593 / 1000000000000 ≤
        2 * sinPoly (31293208072867 / 50000000000000) *
          cosPoly (31293208072867 / 50000000000000) ∧
      2 * sinPoly (31293208072867 / 50000000000000) *
          cosPoly (31293208072867 / 50000000000000) ≤
        474764090297 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_1007_2560 :
    (29512602263 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1007 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1007 / 2560 : ℚ)) ≤ (944403272417 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 30894373068017 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1007 / 2560) (mid := 30894373068017 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_403_1024 :
    (944604837261 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (403 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (403 / 1024 : ℚ)) ≤ (472302418631 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 61819425751791 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 403 / 1024) (mid := 61819425751791 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_63_160 :
    (472403023233 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 160 : ℚ)) ≤ (944806046467 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 61850105367549 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 160) (mid := 61850105367549 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_101_256 :
    (47280366269 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (101 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (101 / 256 : ℚ)) ≤ (945607325381 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 3098641191529 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 101 / 256) (mid := 3098641191529 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_1011_2560 :
    (946005829037 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1011 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1011 / 2560 : ℚ)) ≤ (473002914519 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 12406836612419 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1011 / 2560) (mid := 12406836612419 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_253_640 :
    (473201454013 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 640 : ℚ)) ≤ (946402908027 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 62095542293611 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 640) (mid := 62095542293611 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_405_1024 :
    (946600913083 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (405 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (405 / 1024 : ℚ)) ≤ (236650228271 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 7765777738671 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 405 / 1024) (mid := 7765777738671 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_1013_2560 :
    (946798561749 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1013 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (1013 / 2560 : ℚ)) ≤ (3787194247 / 4000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 31078450762563 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1013 / 2560) (mid := 31078450762563 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_2027_5120 :
    (18939917079 / 20000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2027 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2027 / 5120 : ℚ)) ≤ (946995853951 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 15546895285221 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2027 / 5120) (mid := 15546895285221 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_507_1280 :
    (947192789611 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (507 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (507 / 1280 : ℚ)) ≤ (236798197403 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 31109130378321 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 507 / 1280) (mid := 31109130378321 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_2029_5120 :
    (473694684329 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (2029 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (2029 / 5120 : ℚ)) ≤ (947389368659 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 62248940372399 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 2029 / 5120) (mid := 62248940372399 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_203_512 :
    (947585591017 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (203 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (203 / 512 : ℚ)) ≤ (473792795509 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 62279619988157 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 203 / 512) (mid := 62279619988157 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_127_320 :
    (947976965377 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (127 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (127 / 320 : ℚ)) ≤ (473988482689 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 7792622402459 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 127 / 320) (mid := 7792622402459 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_813_2048 :
    (474037292961 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (813 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (813 / 2048 : ℚ)) ≤ (948074585923 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 62356319027551 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 813 / 2048) (mid := 62356319027551 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_509_1280 :
    (948755430601 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (509 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (509 / 1280 : ℚ)) ≤ (474377715301 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 62463697682703 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 509 / 1280) (mid := 62463697682703 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_51_128 :
    (949528180593 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 128 : ℚ)) ≤ (474764090297 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_63
  refine sin_interval (mid := 31293208072867 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 128) (mid := 31293208072867 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
