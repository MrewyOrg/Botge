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
theorem sinCenters_24 :
    (91235197833 / 200000000000 ≤
        2 * sinPoly (11842331682477 / 50000000000000) *
          cosPoly (11842331682477 / 50000000000000) ∧
      2 * sinPoly (11842331682477 / 50000000000000) *
          cosPoly (11842331682477 / 50000000000000) ≤
        228087994583 / 500000000000) ∧
    (91344386533 / 200000000000 ≤
        2 * sinPoly (2964417872589 / 12500000000000) *
          cosPoly (2964417872589 / 12500000000000) ∧
      2 * sinPoly (2964417872589 / 12500000000000) *
          cosPoly (2964417872589 / 12500000000000) ≤
        228360966333 / 500000000000) ∧
    (457267704211 / 1000000000000 ≤
        2 * sinPoly (2374602259647 / 10000000000000) *
          cosPoly (2374602259647 / 10000000000000) ∧
      2 * sinPoly (2374602259647 / 10000000000000) *
          cosPoly (2374602259647 / 10000000000000) ≤
        114316926053 / 250000000000) ∧
    (228906651799 / 500000000000 ≤
        2 * sinPoly (23776702212227 / 100000000000000) *
          cosPoly (23776702212227 / 100000000000000) ∧
      2 * sinPoly (23776702212227 / 100000000000000) *
          cosPoly (23776702212227 / 100000000000000) ≤
        457813303599 / 1000000000000) ∧
    (458358730621 / 1000000000000 ≤
        2 * sinPoly (4761476365597 / 20000000000000) *
          cosPoly (4761476365597 / 20000000000000) ∧
      2 * sinPoly (4761476365597 / 20000000000000) *
          cosPoly (4761476365597 / 20000000000000) ≤
        229179365311 / 500000000000) ∧
    (1837796267 / 4000000000 ≤
        2 * sinPoly (23868741059501 / 100000000000000) *
          cosPoly (23868741059501 / 100000000000000) ∧
      2 * sinPoly (23868741059501 / 100000000000000) *
          cosPoly (23868741059501 / 100000000000000) ≤
        459449066751 / 1000000000000) ∧
    (230269355479 / 500000000000 ≤
        2 * sinPoly (2991262536377 / 12500000000000) *
          cosPoly (2991262536377 / 12500000000000) ∧
      2 * sinPoly (2991262536377 / 12500000000000) *
          cosPoly (2991262536377 / 12500000000000) ≤
        460538710959 / 1000000000000) ∧
    (463259783551 / 1000000000000 ≤
        2 * sinPoly (4816699673961 / 20000000000000) *
          cosPoly (4816699673961 / 20000000000000) ∧
      2 * sinPoly (4816699673961 / 20000000000000) *
          cosPoly (4816699673961 / 20000000000000) ≤
        3619217059 / 7812500000) ∧
    (115950868911 / 250000000000 ≤
        2 * sinPoly (12057088992781 / 50000000000000) *
          cosPoly (12057088992781 / 50000000000000) ∧
      2 * sinPoly (12057088992781 / 50000000000000) *
          cosPoly (12057088992781 / 50000000000000) ≤
        92760695129 / 200000000000) ∧
    (116086748279 / 250000000000 ≤
        2 * sinPoly (603621440033 / 2500000000000) *
          cosPoly (603621440033 / 2500000000000) ∧
      2 * sinPoly (603621440033 / 2500000000000) *
          cosPoly (603621440033 / 2500000000000) ≤
        464346993117 / 1000000000000) ∧
    (116222583941 / 250000000000 ≤
        2 * sinPoly (12087768608539 / 50000000000000) *
          cosPoly (12087768608539 / 50000000000000) ∧
      2 * sinPoly (12087768608539 / 50000000000000) *
          cosPoly (12087768608539 / 50000000000000) ≤
        92978067153 / 200000000000) ∧
    (232716751691 / 500000000000 ≤
        2 * sinPoly (4841243366567 / 20000000000000) *
          cosPoly (4841243366567 / 20000000000000) ∧
      2 * sinPoly (4841243366567 / 20000000000000) *
          cosPoly (4841243366567 / 20000000000000) ≤
        465433503383 / 1000000000000) ∧
    (465976495767 / 1000000000000 ≤
        2 * sinPoly (24236896448593 / 100000000000000) *
          cosPoly (24236896448593 / 100000000000000) ∧
      2 * sinPoly (24236896448593 / 100000000000000) *
          cosPoly (24236896448593 / 100000000000000) ≤
        58247061971 / 125000000000) ∧
    (467333208741 / 1000000000000 ≤
        2 * sinPoly (24313595487987 / 100000000000000) *
          cosPoly (24313595487987 / 100000000000000) ∧
      2 * sinPoly (24313595487987 / 100000000000000) *
          cosPoly (24313595487987 / 100000000000000) ≤
        233666604371 / 500000000000) ∧
    (23396490713 / 50000000000 ≤
        2 * sinPoly (24347343065321 / 100000000000000) *
          cosPoly (24347343065321 / 100000000000000) ∧
      2 * sinPoly (24347343065321 / 100000000000000) *
          cosPoly (24347343065321 / 100000000000000) ≤
        467929814261 / 1000000000000) ∧
    (18855869473 / 40000000000 ≤
        2 * sinPoly (2454369260617 / 10000000000000) *
          cosPoly (2454369260617 / 10000000000000) ∧
      2 * sinPoly (2454369260617 / 10000000000000) *
          cosPoly (2454369260617 / 10000000000000) ≤
        235698368413 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_193_1280 :
    (91235197833 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (193 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (193 / 1280 : ℚ)) ≤ (228087994583 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 11842331682477 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 193 / 1280) (mid := 11842331682477 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_773_5120 :
    (91344386533 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (773 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (773 / 5120 : ℚ)) ≤ (228360966333 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 2964417872589 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 773 / 5120) (mid := 2964417872589 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_387_2560 :
    (457267704211 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (387 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (387 / 2560 : ℚ)) ≤ (114316926053 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 2374602259647 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 387 / 2560) (mid := 2374602259647 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_155_1024 :
    (228906651799 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (155 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (155 / 1024 : ℚ)) ≤ (457813303599 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 23776702212227 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 155 / 1024) (mid := 23776702212227 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_97_640 :
    (458358730621 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (97 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (97 / 640 : ℚ)) ≤ (229179365311 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 4761476365597 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 97 / 640) (mid := 4761476365597 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_389_2560 :
    (1837796267 / 4000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (389 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (389 / 2560 : ℚ)) ≤ (459449066751 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 23868741059501 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 389 / 2560) (mid := 23868741059501 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_39_256 :
    (230269355479 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (39 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (39 / 256 : ℚ)) ≤ (460538710959 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 2991262536377 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 39 / 256) (mid := 2991262536377 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_157_1024 :
    (463259783551 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 1024 : ℚ)) ≤ (3619217059 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 4816699673961 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 1024) (mid := 4816699673961 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_393_2560 :
    (115950868911 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (393 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (393 / 2560 : ℚ)) ≤ (92760695129 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 12057088992781 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 393 / 2560) (mid := 12057088992781 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_787_5120 :
    (116086748279 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (787 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (787 / 5120 : ℚ)) ≤ (464346993117 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 603621440033 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 787 / 5120) (mid := 603621440033 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_197_1280 :
    (116222583941 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (197 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (197 / 1280 : ℚ)) ≤ (92978067153 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 12087768608539 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 197 / 1280) (mid := 12087768608539 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_789_5120 :
    (232716751691 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (789 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (789 / 5120 : ℚ)) ≤ (465433503383 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 4841243366567 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 789 / 5120) (mid := 4841243366567 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_79_512 :
    (465976495767 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (79 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (79 / 512 : ℚ)) ≤ (58247061971 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 24236896448593 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 79 / 512) (mid := 24236896448593 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_317_2048 :
    (467333208741 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (317 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (317 / 2048 : ℚ)) ≤ (233666604371 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 24313595487987 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 317 / 2048) (mid := 24313595487987 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_31_200 :
    (23396490713 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (31 / 200 : ℚ)) ∧
      Real.sin (Real.pi * (31 / 200 : ℚ)) ≤ (467929814261 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 24347343065321 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 31 / 200) (mid := 24347343065321 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_5_32 :
    (18855869473 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 32 : ℚ)) ≤ (235698368413 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 2454369260617 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 32) (mid := 2454369260617 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_25 :
    (475450281747 / 1000000000000 ≤
        2 * sinPoly (24773789724353 / 100000000000000) *
          cosPoly (24773789724353 / 100000000000000) ∧
      2 * sinPoly (24773789724353 / 100000000000000) *
          cosPoly (24773789724353 / 100000000000000) ≤
        118862570437 / 250000000000) ∧
    (476799230063 / 1000000000000 ≤
        2 * sinPoly (24850488763747 / 100000000000000) *
          cosPoly (24850488763747 / 100000000000000) ∧
      2 * sinPoly (24850488763747 / 100000000000000) *
          cosPoly (24850488763747 / 100000000000000) ≤
        29799951879 / 62500000000) ∧
    (23866924771 / 50000000000 ≤
        2 * sinPoly (4976233675901 / 20000000000000) *
          cosPoly (4976233675901 / 20000000000000) ∧
      2 * sinPoly (4976233675901 / 20000000000000) *
          cosPoly (4976233675901 / 20000000000000) ≤
        477338495421 / 1000000000000) ∧
    (477877581061 / 1000000000000 ≤
        2 * sinPoly (24911847995263 / 100000000000000) *
          cosPoly (24911847995263 / 100000000000000) ∧
      2 * sinPoly (24911847995263 / 100000000000000) *
          cosPoly (24911847995263 / 100000000000000) ≤
        238938790531 / 500000000000) ∧
    (478416486783 / 1000000000000 ≤
        2 * sinPoly (24942527611021 / 100000000000000) *
          cosPoly (24942527611021 / 100000000000000) ∧
      2 * sinPoly (24942527611021 / 100000000000000) *
          cosPoly (24942527611021 / 100000000000000) ≤
        3737628803 / 7812500000) ∧
    (14967350387 / 31250000000 ≤
        2 * sinPoly (12486603613389 / 50000000000000) *
          cosPoly (12486603613389 / 50000000000000) ∧
      2 * sinPoly (12486603613389 / 50000000000000) *
          cosPoly (12486603613389 / 50000000000000) ≤
        95791042477 / 200000000000) ∧
    (23974687883 / 50000000000 ≤
        2 * sinPoly (3125485855317 / 12500000000000) *
          cosPoly (3125485855317 / 12500000000000) ∧
      2 * sinPoly (3125485855317 / 12500000000000) *
          cosPoly (3125485855317 / 12500000000000) ≤
        479493757661 / 1000000000000) ∧
    (480032122409 / 1000000000000 ≤
        2 * sinPoly (12517283229147 / 50000000000000) *
          cosPoly (12517283229147 / 50000000000000) ∧
      2 * sinPoly (12517283229147 / 50000000000000) *
          cosPoly (12517283229147 / 50000000000000) ≤
        48003212241 / 100000000000) ∧
    (482183772079 / 1000000000000 ≤
        2 * sinPoly (1006291396853 / 4000000000000) *
          cosPoly (1006291396853 / 4000000000000) ∧
      2 * sinPoly (1006291396853 / 4000000000000) *
          cosPoly (1006291396853 / 4000000000000) ≤
        6027297151 / 12500000000) ∧
    (483258508483 / 1000000000000 ≤
        2 * sinPoly (630466103821 / 2500000000000) *
          cosPoly (630466103821 / 2500000000000) ∧
      2 * sinPoly (630466103821 / 2500000000000) *
          cosPoly (630466103821 / 2500000000000) ≤
        120814627121 / 250000000000) ∧
    (48433251711 / 100000000000 ≤
        2 * sinPoly (5056000676871 / 20000000000000) *
          cosPoly (5056000676871 / 20000000000000) ∧
      2 * sinPoly (5056000676871 / 20000000000000) *
          cosPoly (5056000676871 / 20000000000000) ≤
        484332517111 / 1000000000000) ∧
    (3788041 / 7812500 ≤
        2 * sinPoly (25310683000113 / 100000000000000) *
          cosPoly (25310683000113 / 100000000000000) ∧
      2 * sinPoly (25310683000113 / 100000000000000) *
          cosPoly (25310683000113 / 100000000000000) ≤
        484869248001 / 1000000000000) ∧
    (24270289817 / 50000000000 ≤
        2 * sinPoly (25341362615871 / 100000000000000) *
          cosPoly (25341362615871 / 100000000000000) ∧
      2 * sinPoly (25341362615871 / 100000000000000) *
          cosPoly (25341362615871 / 100000000000000) ≤
        485405796341 / 1000000000000) ∧
    (242971080963 / 500000000000 ≤
        2 * sinPoly (25372042231629 / 100000000000000) *
          cosPoly (25372042231629 / 100000000000000) ∧
      2 * sinPoly (25372042231629 / 100000000000000) *
          cosPoly (25372042231629 / 100000000000000) ≤
        485942161927 / 1000000000000) ∧
    (243239172279 / 500000000000 ≤
        2 * sinPoly (12701360923693 / 50000000000000) *
          cosPoly (12701360923693 / 50000000000000) ∧
      2 * sinPoly (12701360923693 / 50000000000000) *
          cosPoly (12701360923693 / 50000000000000) ≤
        486478344559 / 1000000000000) ∧
    (15219198251 / 31250000000 ≤
        2 * sinPoly (3179175182893 / 12500000000000) *
          cosPoly (3179175182893 / 12500000000000) ∧
      2 * sinPoly (3179175182893 / 12500000000000) *
          cosPoly (3179175182893 / 12500000000000) ≤
        487014344033 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_323_2048 :
    (475450281747 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (323 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (323 / 2048 : ℚ)) ≤ (118862570437 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 24773789724353 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 323 / 2048) (mid := 24773789724353 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_81_512 :
    (476799230063 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (81 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (81 / 512 : ℚ)) ≤ (29799951879 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 24850488763747 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 81 / 512) (mid := 24850488763747 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_811_5120 :
    (23866924771 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (811 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (811 / 5120 : ℚ)) ≤ (477338495421 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 4976233675901 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 811 / 5120) (mid := 4976233675901 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_203_1280 :
    (477877581061 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (203 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (203 / 1280 : ℚ)) ≤ (238938790531 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 24911847995263 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 203 / 1280) (mid := 24911847995263 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_813_5120 :
    (478416486783 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (813 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (813 / 5120 : ℚ)) ≤ (3737628803 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 24942527611021 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 813 / 5120) (mid := 24942527611021 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_407_2560 :
    (14967350387 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (407 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (407 / 2560 : ℚ)) ≤ (95791042477 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 12486603613389 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 407 / 2560) (mid := 12486603613389 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_163_1024 :
    (23974687883 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (163 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (163 / 1024 : ℚ)) ≤ (479493757661 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 3125485855317 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 163 / 1024) (mid := 3125485855317 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_51_320 :
    (480032122409 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 320 : ℚ)) ≤ (48003212241 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 12517283229147 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 320) (mid := 12517283229147 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_41_256 :
    (482183772079 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (41 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (41 / 256 : ℚ)) ≤ (6027297151 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 1006291396853 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 41 / 256) (mid := 1006291396853 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_411_2560 :
    (483258508483 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (411 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (411 / 2560 : ℚ)) ≤ (120814627121 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 630466103821 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 411 / 2560) (mid := 630466103821 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_103_640 :
    (48433251711 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (103 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (103 / 640 : ℚ)) ≤ (484332517111 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 5056000676871 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 103 / 640) (mid := 5056000676871 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_165_1024 :
    (3788041 / 7812500 : ℚ) - angleErr ≤ Real.sin (Real.pi * (165 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (165 / 1024 : ℚ)) ≤ (484869248001 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 25310683000113 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 165 / 1024) (mid := 25310683000113 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_413_2560 :
    (24270289817 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (413 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (413 / 2560 : ℚ)) ≤ (485405796341 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 25341362615871 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 413 / 2560) (mid := 25341362615871 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_827_5120 :
    (242971080963 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (827 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (827 / 5120 : ℚ)) ≤ (485942161927 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 25372042231629 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 827 / 5120) (mid := 25372042231629 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_207_1280 :
    (243239172279 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (207 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (207 / 1280 : ℚ)) ≤ (486478344559 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 12701360923693 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 207 / 1280) (mid := 12701360923693 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_829_5120 :
    (15219198251 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (829 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (829 / 5120 : ℚ)) ≤ (487014344033 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 3179175182893 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 829 / 5120) (mid := 3179175182893 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_26 :
    (121887540037 / 250000000000 ≤
        2 * sinPoly (12732040539451 / 50000000000000) *
          cosPoly (12732040539451 / 50000000000000) ∧
      2 * sinPoly (12732040539451 / 50000000000000) *
          cosPoly (12732040539451 / 50000000000000) ≤
        487550160149 / 1000000000000) ∧
    (61077655187 / 125000000000 ≤
        2 * sinPoly (25525440310417 / 100000000000000) *
          cosPoly (25525440310417 / 100000000000000) ∧
      2 * sinPoly (25525440310417 / 100000000000000) *
          cosPoly (25525440310417 / 100000000000000) ≤
        488621241497 / 1000000000000) ∧
    (488888896919 / 1000000000000 ≤
        2 * sinPoly (3192597514787 / 12500000000000) *
          cosPoly (3192597514787 / 12500000000000) ∧
      2 * sinPoly (3192597514787 / 12500000000000) *
          cosPoly (3192597514787 / 12500000000000) ≤
        12222222423 / 25000000000) ∧
    (492898192229 / 1000000000000 ≤
        2 * sinPoly (25770877236479 / 100000000000000) *
          cosPoly (25770877236479 / 100000000000000) ∧
      2 * sinPoly (25770877236479 / 100000000000000) *
          cosPoly (25770877236479 / 100000000000000) ≤
        49289819223 / 100000000000) ∧
    (495032220259 / 1000000000000 ≤
        2 * sinPoly (2589359569951 / 10000000000000) *
          cosPoly (2589359569951 / 10000000000000) ∧
      2 * sinPoly (2589359569951 / 10000000000000) *
          cosPoly (2589359569951 / 10000000000000) ≤
        24751611013 / 50000000000) ∧
    (248448524511 / 500000000000 ≤
        2 * sinPoly (13000487177331 / 50000000000000) *
          cosPoly (13000487177331 / 50000000000000) ∧
      2 * sinPoly (13000487177331 / 50000000000000) *
          cosPoly (13000487177331 / 50000000000000) ≤
        496897049023 / 1000000000000) ∧
    (124290816563 / 250000000000 ≤
        2 * sinPoly (1300815708127 / 5000000000000) *
          cosPoly (1300815708127 / 5000000000000) ∧
      2 * sinPoly (1300815708127 / 5000000000000) *
          cosPoly (1300815708127 / 5000000000000) ≤
        497163266253 / 1000000000000) ∧
    (124556916743 / 250000000000 ≤
        2 * sinPoly (3259709174257 / 12500000000000) *
          cosPoly (3259709174257 / 12500000000000) ∧
      2 * sinPoly (3259709174257 / 12500000000000) *
          cosPoly (3259709174257 / 12500000000000) ≤
        498227666973 / 1000000000000) ∧
    (249379793031 / 500000000000 ≤
        2 * sinPoly (13054176504907 / 50000000000000) *
          cosPoly (13054176504907 / 50000000000000) ∧
      2 * sinPoly (13054176504907 / 50000000000000) *
          cosPoly (13054176504907 / 50000000000000) ≤
        498759586063 / 1000000000000) ∧
    (499291317371 / 1000000000000 ≤
        2 * sinPoly (26139032625571 / 100000000000000) *
          cosPoly (26139032625571 / 100000000000000) ∧
      2 * sinPoly (26139032625571 / 100000000000000) *
          cosPoly (26139032625571 / 100000000000000) ≤
        124822829343 / 250000000000) ∧
    (249911430349 / 500000000000 ≤
        2 * sinPoly (26169712241329 / 100000000000000) *
          cosPoly (26169712241329 / 100000000000000) ∧
      2 * sinPoly (26169712241329 / 100000000000000) *
          cosPoly (26169712241329 / 100000000000000) ≤
        499822860699 / 1000000000000) ∧
    (100070843169 / 200000000000 ≤
        2 * sinPoly (26200391857087 / 100000000000000) *
          cosPoly (26200391857087 / 100000000000000) ∧
      2 * sinPoly (26200391857087 / 100000000000000) *
          cosPoly (26200391857087 / 100000000000000) ≤
        250177107923 / 500000000000) ∧
    (500885382611 / 1000000000000 ≤
        2 * sinPoly (6557767868211 / 25000000000000) *
          cosPoly (6557767868211 / 25000000000000) ∧
      2 * sinPoly (6557767868211 / 25000000000000) *
          cosPoly (6557767868211 / 25000000000000) ≤
        125221345653 / 250000000000) ∧
    (100283272159 / 200000000000 ≤
        2 * sinPoly (13130875544301 / 50000000000000) *
          cosPoly (13130875544301 / 50000000000000) ∧
      2 * sinPoly (13130875544301 / 50000000000000) *
          cosPoly (13130875544301 / 50000000000000) ≤
        125354090199 / 250000000000) ∧
    (502477750621 / 1000000000000 ≤
        2 * sinPoly (13161555160059 / 50000000000000) *
          cosPoly (13161555160059 / 50000000000000) ∧
      2 * sinPoly (13161555160059 / 50000000000000) *
          cosPoly (13161555160059 / 50000000000000) ≤
        251238875311 / 500000000000) ∧
    (20141535349 / 40000000000 ≤
        2 * sinPoly (26384469551633 / 100000000000000) *
          cosPoly (26384469551633 / 100000000000000) ∧
      2 * sinPoly (26384469551633 / 100000000000000) *
          cosPoly (26384469551633 / 100000000000000) ≤
        251769191863 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_83_512 :
    (121887540037 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 512 : ℚ)) ≤ (487550160149 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 12732040539451 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 512) (mid := 12732040539451 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_13_80 :
    (61077655187 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 80 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 80 : ℚ)) ≤ (488621241497 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 25525440310417 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 80) (mid := 25525440310417 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_333_2048 :
    (488888896919 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (333 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (333 / 2048 : ℚ)) ≤ (12222222423 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 3192597514787 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 333 / 2048) (mid := 3192597514787 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_21_128 :
    (492898192229 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (21 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (21 / 128 : ℚ)) ≤ (49289819223 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 25770877236479 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 21 / 128) (mid := 25770877236479 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_211_1280 :
    (495032220259 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 1280 : ℚ)) ≤ (24751611013 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 2589359569951 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 1280) (mid := 2589359569951 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_339_2048 :
    (248448524511 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (339 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (339 / 2048 : ℚ)) ≤ (496897049023 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 13000487177331 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 339 / 2048) (mid := 13000487177331 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_53_320 :
    (124290816563 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 320 : ℚ)) ≤ (497163266253 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 1300815708127 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 320) (mid := 1300815708127 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_85_512 :
    (124556916743 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (85 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (85 / 512 : ℚ)) ≤ (498227666973 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 3259709174257 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 85 / 512) (mid := 3259709174257 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_851_5120 :
    (249379793031 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (851 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (851 / 5120 : ℚ)) ≤ (498759586063 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 13054176504907 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 851 / 5120) (mid := 13054176504907 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_213_1280 :
    (499291317371 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (213 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (213 / 1280 : ℚ)) ≤ (124822829343 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 26139032625571 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 213 / 1280) (mid := 26139032625571 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_853_5120 :
    (249911430349 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (853 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (853 / 5120 : ℚ)) ≤ (499822860699 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 26169712241329 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 853 / 5120) (mid := 26169712241329 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_427_2560 :
    (100070843169 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (427 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (427 / 2560 : ℚ)) ≤ (250177107923 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 26200391857087 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 427 / 2560) (mid := 26200391857087 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_171_1024 :
    (500885382611 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (171 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (171 / 1024 : ℚ)) ≤ (125221345653 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 6557767868211 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 171 / 1024) (mid := 6557767868211 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_107_640 :
    (100283272159 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 640 : ℚ)) ≤ (125354090199 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 13130875544301 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 640) (mid := 13130875544301 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_429_2560 :
    (502477750621 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (429 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (429 / 2560 : ℚ)) ≤ (251238875311 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 13161555160059 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 429 / 2560) (mid := 13161555160059 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_43_256 :
    (20141535349 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 256 : ℚ)) ≤ (251769191863 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 26384469551633 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 256) (mid := 26384469551633 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_27 :
    (505657373377 / 1000000000000 ≤
        2 * sinPoly (3313398501833 / 12500000000000) *
          cosPoly (3313398501833 / 12500000000000) ∧
      2 * sinPoly (3313398501833 / 12500000000000) *
          cosPoly (3313398501833 / 12500000000000) ≤
        252828686689 / 500000000000) ∧
    (101237329069 / 200000000000 ≤
        2 * sinPoly (13268933815211 / 50000000000000) *
          cosPoly (13268933815211 / 50000000000000) ∧
      2 * sinPoly (13268933815211 / 50000000000000) *
          cosPoly (13268933815211 / 50000000000000) ≤
        253093322673 / 500000000000) ∧
    (101343145347 / 200000000000 ≤
        2 * sinPoly (26568547246179 / 100000000000000) *
          cosPoly (26568547246179 / 100000000000000) ∧
      2 * sinPoly (26568547246179 / 100000000000000) *
          cosPoly (26568547246179 / 100000000000000) ≤
        31669732921 / 62500000000) ∧
    (507244617349 / 1000000000000 ≤
        2 * sinPoly (26599226861937 / 100000000000000) *
          cosPoly (26599226861937 / 100000000000000) ∧
      2 * sinPoly (26599226861937 / 100000000000000) *
          cosPoly (26599226861937 / 100000000000000) ≤
        10144892347 / 20000000000) ∧
    (507773316987 / 1000000000000 ≤
        2 * sinPoly (5325981295539 / 20000000000000) *
          cosPoly (5325981295539 / 20000000000000) ∧
      2 * sinPoly (5325981295539 / 20000000000000) *
          cosPoly (5325981295539 / 20000000000000) ≤
        126943329247 / 250000000000) ∧
    (127075456363 / 250000000000 ≤
        2 * sinPoly (6665146523363 / 25000000000000) *
          cosPoly (6665146523363 / 25000000000000) ∧
      2 * sinPoly (6665146523363 / 25000000000000) *
          cosPoly (6665146523363 / 25000000000000) ≤
        508301825453 / 1000000000000) ∧
    (508830142543 / 1000000000000 ≤
        2 * sinPoly (2669126570921 / 10000000000000) *
          cosPoly (2669126570921 / 10000000000000) ∧
      2 * sinPoly (2669126570921 / 10000000000000) *
          cosPoly (2669126570921 / 10000000000000) ≤
        31801883909 / 62500000000) ∧
    (509886201809 / 1000000000000 ≤
        2 * sinPoly (13376312470363 / 50000000000000) *
          cosPoly (13376312470363 / 50000000000000) ∧
      2 * sinPoly (13376312470363 / 50000000000000) *
          cosPoly (13376312470363 / 50000000000000) ≤
        50988620181 / 100000000000) ∧
    (255075048353 / 500000000000 ≤
        2 * sinPoly (6691991187151 / 25000000000000) *
          cosPoly (6691991187151 / 25000000000000) ∧
      2 * sinPoly (6691991187151 / 25000000000000) *
          cosPoly (6691991187151 / 25000000000000) ≤
        510150096707 / 1000000000000) ∧
    (514102744193 / 1000000000000 ≤
        2 * sinPoly (26998061866787 / 100000000000000) *
          cosPoly (26998061866787 / 100000000000000) ∧
      2 * sinPoly (26998061866787 / 100000000000000) *
          cosPoly (26998061866787 / 100000000000000) ≤
        257051372097 / 500000000000) ∧
    (103608900819 / 200000000000 ≤
        2 * sinPoly (2722815898497 / 10000000000000) *
          cosPoly (2722815898497 / 10000000000000) ∧
      2 * sinPoly (2722815898497 / 10000000000000) *
          cosPoly (2722815898497 / 10000000000000) ≤
        16188890753 / 31250000000) ∧
    (103871198033 / 200000000000 ≤
        2 * sinPoly (6826214506091 / 25000000000000) *
          cosPoly (6826214506091 / 25000000000000) ∧
      2 * sinPoly (6826214506091 / 25000000000000) *
          cosPoly (6826214506091 / 25000000000000) ≤
        259677995083 / 500000000000) ∧
    (519880242579 / 1000000000000 ≤
        2 * sinPoly (13667768820061 / 50000000000000) *
          cosPoly (13667768820061 / 50000000000000) ∧
      2 * sinPoly (13667768820061 / 50000000000000) *
          cosPoly (13667768820061 / 50000000000000) ≤
        25994012129 / 50000000000) ∧
    (520404299261 / 1000000000000 ≤
        2 * sinPoly (684155431397 / 2500000000000) *
          cosPoly (684155431397 / 2500000000000) ∧
      2 * sinPoly (684155431397 / 2500000000000) *
          cosPoly (684155431397 / 2500000000000) ≤
        260202149631 / 500000000000) ∧
    (130232040003 / 250000000000 ≤
        2 * sinPoly (13698448435819 / 50000000000000) *
          cosPoly (13698448435819 / 50000000000000) ∧
      2 * sinPoly (13698448435819 / 50000000000000) *
          cosPoly (13698448435819 / 50000000000000) ≤
        520928160013 / 1000000000000) ∧
    (130362956159 / 250000000000 ≤
        2 * sinPoly (5485515297479 / 20000000000000) *
          cosPoly (5485515297479 / 20000000000000) ∧
      2 * sinPoly (5485515297479 / 20000000000000) *
          cosPoly (5485515297479 / 20000000000000) ≤
        521451824637 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_27_160 :
    (505657373377 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 160 : ℚ)) ≤ (252828686689 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 3313398501833 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 160) (mid := 3313398501833 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_173_1024 :
    (101237329069 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 1024 : ℚ)) ≤ (253093322673 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 13268933815211 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 1024) (mid := 13268933815211 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_433_2560 :
    (101343145347 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (433 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (433 / 2560 : ℚ)) ≤ (31669732921 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 26568547246179 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 433 / 2560) (mid := 26568547246179 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_867_5120 :
    (507244617349 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (867 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (867 / 5120 : ℚ)) ≤ (10144892347 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 26599226861937 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 867 / 5120) (mid := 26599226861937 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_217_1280 :
    (507773316987 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (217 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (217 / 1280 : ℚ)) ≤ (126943329247 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 5325981295539 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 217 / 1280) (mid := 5325981295539 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_869_5120 :
    (127075456363 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (869 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (869 / 5120 : ℚ)) ≤ (508301825453 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 6665146523363 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 869 / 5120) (mid := 6665146523363 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_87_512 :
    (508830142543 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (87 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (87 / 512 : ℚ)) ≤ (31801883909 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 2669126570921 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 87 / 512) (mid := 2669126570921 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_109_640 :
    (509886201809 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 640 : ℚ)) ≤ (50988620181 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 13376312470363 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 640) (mid := 13376312470363 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_349_2048 :
    (255075048353 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (349 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (349 / 2048 : ℚ)) ≤ (510150096707 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 6691991187151 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 349 / 2048) (mid := 6691991187151 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_64 :
    (514102744193 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 64 : ℚ)) ≤ (257051372097 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 26998061866787 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 64) (mid := 26998061866787 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_355_2048 :
    (103608900819 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (355 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (355 / 2048 : ℚ)) ≤ (16188890753 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 2722815898497 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 355 / 2048) (mid := 2722815898497 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_89_512 :
    (103871198033 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (89 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (89 / 512 : ℚ)) ≤ (259677995083 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 6826214506091 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 89 / 512) (mid := 6826214506091 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_891_5120 :
    (519880242579 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (891 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (891 / 5120 : ℚ)) ≤ (25994012129 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 13667768820061 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 891 / 5120) (mid := 13667768820061 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_223_1280 :
    (520404299261 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (223 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (223 / 1280 : ℚ)) ≤ (260202149631 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 684155431397 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 223 / 1280) (mid := 684155431397 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_893_5120 :
    (130232040003 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (893 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (893 / 5120 : ℚ)) ≤ (520928160013 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 13698448435819 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 893 / 5120) (mid := 13698448435819 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_447_2560 :
    (130362956159 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (447 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (447 / 2560 : ℚ)) ≤ (521451824637 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 5485515297479 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 447 / 2560) (mid := 5485515297479 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
