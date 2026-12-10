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
theorem sinCenters_44 :
    (761997659011 / 1000000000000 ≤
        2 * sinPoly (43319617449891 / 100000000000000) *
          cosPoly (43319617449891 / 100000000000000) ∧
      2 * sinPoly (43319617449891 / 100000000000000) *
          cosPoly (43319617449891 / 100000000000000) ≤
        190499414753 / 250000000000) ∧
    (190598716379 / 250000000000 ≤
        2 * sinPoly (2709393566603 / 6250000000000) *
          cosPoly (2709393566603 / 6250000000000) ∧
      2 * sinPoly (2709393566603 / 6250000000000) *
          cosPoly (2709393566603 / 6250000000000) ≤
        762394865517 / 1000000000000) ∧
    (762791784983 / 1000000000000 ≤
        2 * sinPoly (21690488340703 / 50000000000000) *
          cosPoly (21690488340703 / 50000000000000) ∧
      2 * sinPoly (21690488340703 / 50000000000000) *
          cosPoly (21690488340703 / 50000000000000) ≤
        95348973123 / 125000000000) ∧
    (763188417263 / 1000000000000 ≤
        2 * sinPoly (10852914074291 / 25000000000000) *
          cosPoly (10852914074291 / 25000000000000) ∧
      2 * sinPoly (10852914074291 / 25000000000000) *
          cosPoly (10852914074291 / 25000000000000) ≤
        47699276079 / 62500000000) ∧
    (152716952441 / 200000000000 ≤
        2 * sinPoly (43442335912921 / 100000000000000) *
          cosPoly (43442335912921 / 100000000000000) ∧
      2 * sinPoly (43442335912921 / 100000000000000) *
          cosPoly (43442335912921 / 100000000000000) ≤
        381792381103 / 500000000000) ∧
    (382188294741 / 500000000000 ≤
        2 * sinPoly (43503695144437 / 100000000000000) *
          cosPoly (43503695144437 / 100000000000000) ∧
      2 * sinPoly (43503695144437 / 100000000000000) *
          cosPoly (43503695144437 / 100000000000000) ≤
        764376589483 / 1000000000000) ∧
    (382583632811 / 500000000000 ≤
        2 * sinPoly (2722815898497 / 6250000000000) *
          cosPoly (2722815898497 / 6250000000000) ∧
      2 * sinPoly (2722815898497 / 6250000000000) *
          cosPoly (2722815898497 / 6250000000000) ≤
        765167265623 / 1000000000000) ∧
    (153427782387 / 200000000000 ≤
        2 * sinPoly (43718452454741 / 100000000000000) *
          cosPoly (43718452454741 / 100000000000000) ∧
      2 * sinPoly (43718452454741 / 100000000000000) *
          cosPoly (43718452454741 / 100000000000000) ≤
        11986545499 / 15625000000) ∧
    (383766187659 / 500000000000 ≤
        2 * sinPoly (21874566035249 / 50000000000000) *
          cosPoly (21874566035249 / 50000000000000) ∧
      2 * sinPoly (21874566035249 / 50000000000000) *
          cosPoly (21874566035249 / 50000000000000) ≤
        767532375319 / 1000000000000) ∧
    (767925549729 / 1000000000000 ≤
        2 * sinPoly (2736238230391 / 6250000000000) *
          cosPoly (2736238230391 / 6250000000000) ∧
      2 * sinPoly (2736238230391 / 6250000000000) *
          cosPoly (2736238230391 / 6250000000000) ≤
        76792554973 / 100000000000) ∧
    (384159217509 / 500000000000 ≤
        2 * sinPoly (21905245651007 / 50000000000000) *
          cosPoly (21905245651007 / 50000000000000) ∧
      2 * sinPoly (21905245651007 / 50000000000000) *
          cosPoly (21905245651007 / 50000000000000) ≤
        768318435019 / 1000000000000) ∧
    (600555493 / 781250000 ≤
        2 * sinPoly (10960292729443 / 25000000000000) *
          cosPoly (10960292729443 / 25000000000000) ∧
      2 * sinPoly (10960292729443 / 25000000000000) *
          cosPoly (10960292729443 / 25000000000000) ≤
        768711031041 / 1000000000000) ∧
    (153820667529 / 200000000000 ≤
        2 * sinPoly (43871850533529 / 100000000000000) *
          cosPoly (43871850533529 / 100000000000000) ∧
      2 * sinPoly (43871850533529 / 100000000000000) *
          cosPoly (43871850533529 / 100000000000000) ≤
        384551668823 / 500000000000) ∧
    (770082836993 / 1000000000000 ≤
        2 * sinPoly (10987137393231 / 25000000000000) *
          cosPoly (10987137393231 / 25000000000000) ∧
      2 * sinPoly (10987137393231 / 25000000000000) *
          cosPoly (10987137393231 / 25000000000000) ≤
        385041418497 / 500000000000) ∧
    (386505226681 / 500000000000 ≤
        2 * sinPoly (22089323345553 / 50000000000000) *
          cosPoly (22089323345553 / 50000000000000) ∧
      2 * sinPoly (22089323345553 / 50000000000000) *
          cosPoly (22089323345553 / 50000000000000) ≤
        773010453363 / 1000000000000) ∧
    (775921699043 / 1000000000000 ≤
        2 * sinPoly (44408743809289 / 100000000000000) *
          cosPoly (44408743809289 / 100000000000000) ∧
      2 * sinPoly (44408743809289 / 100000000000000) *
          cosPoly (44408743809289 / 100000000000000) ≤
        193980424761 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_353_1280 :
    (761997659011 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (353 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (353 / 1280 : ℚ)) ≤ (190499414753 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 43319617449891 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 353 / 1280) (mid := 43319617449891 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1413_5120 :
    (190598716379 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1413 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1413 / 5120 : ℚ)) ≤ (762394865517 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 2709393566603 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1413 / 5120) (mid := 2709393566603 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_707_2560 :
    (762791784983 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (707 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (707 / 2560 : ℚ)) ≤ (95348973123 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 21690488340703 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 707 / 2560) (mid := 21690488340703 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_283_1024 :
    (763188417263 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (283 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (283 / 1024 : ℚ)) ≤ (47699276079 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 10852914074291 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 283 / 1024) (mid := 10852914074291 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_177_640 :
    (152716952441 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (177 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (177 / 640 : ℚ)) ≤ (381792381103 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 43442335912921 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 177 / 640) (mid := 43442335912921 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_709_2560 :
    (382188294741 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (709 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (709 / 2560 : ℚ)) ≤ (764376589483 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 43503695144437 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 709 / 2560) (mid := 43503695144437 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_71_256 :
    (382583632811 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (71 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (71 / 256 : ℚ)) ≤ (765167265623 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 2722815898497 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 71 / 256) (mid := 2722815898497 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_285_1024 :
    (153427782387 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (285 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (285 / 1024 : ℚ)) ≤ (11986545499 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 43718452454741 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 285 / 1024) (mid := 43718452454741 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_713_2560 :
    (383766187659 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (713 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (713 / 2560 : ℚ)) ≤ (767532375319 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 21874566035249 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 713 / 2560) (mid := 21874566035249 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1427_5120 :
    (767925549729 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1427 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1427 / 5120 : ℚ)) ≤ (76792554973 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 2736238230391 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1427 / 5120) (mid := 2736238230391 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_357_1280 :
    (384159217509 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (357 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (357 / 1280 : ℚ)) ≤ (768318435019 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 21905245651007 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 357 / 1280) (mid := 21905245651007 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1429_5120 :
    (600555493 / 781250000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1429 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1429 / 5120 : ℚ)) ≤ (768711031041 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 10960292729443 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1429 / 5120) (mid := 10960292729443 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_143_512 :
    (153820667529 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (143 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (143 / 512 : ℚ)) ≤ (384551668823 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 43871850533529 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 143 / 512) (mid := 43871850533529 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_573_2048 :
    (770082836993 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (573 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (573 / 2048 : ℚ)) ≤ (385041418497 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 10987137393231 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 573 / 2048) (mid := 10987137393231 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_9_32 :
    (386505226681 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (9 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (9 / 32 : ℚ)) ≤ (773010453363 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 22089323345553 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 9 / 32) (mid := 22089323345553 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_579_2048 :
    (775921699043 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (579 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (579 / 2048 : ℚ)) ≤ (193980424761 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 44408743809289 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 579 / 2048) (mid := 44408743809289 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_45 :
    (776888465673 / 1000000000000 ≤
        2 * sinPoly (11121360712171 / 25000000000000) *
          cosPoly (11121360712171 / 25000000000000) ∧
      2 * sinPoly (11121360712171 / 25000000000000) *
          cosPoly (11121360712171 / 25000000000000) ≤
        388444232837 / 500000000000) ∧
    (388637330293 / 500000000000 ≤
        2 * sinPoly (44516122464441 / 100000000000000) *
          cosPoly (44516122464441 / 100000000000000) ∧
      2 * sinPoly (44516122464441 / 100000000000000) *
          cosPoly (44516122464441 / 100000000000000) ≤
        777274660587 / 1000000000000) ∧
    (388830281429 / 500000000000 ≤
        2 * sinPoly (44546802080199 / 100000000000000) *
          cosPoly (44546802080199 / 100000000000000) ∧
      2 * sinPoly (44546802080199 / 100000000000000) *
          cosPoly (44546802080199 / 100000000000000) ≤
        777660562859 / 1000000000000) ∧
    (155609234469 / 200000000000 ≤
        2 * sinPoly (44577481695957 / 100000000000000) *
          cosPoly (44577481695957 / 100000000000000) ∧
      2 * sinPoly (44577481695957 / 100000000000000) *
          cosPoly (44577481695957 / 100000000000000) ≤
        389023086173 / 500000000000) ∧
    (778431488901 / 1000000000000 ≤
        2 * sinPoly (22304080655857 / 50000000000000) *
          cosPoly (22304080655857 / 50000000000000) ∧
      2 * sinPoly (22304080655857 / 50000000000000) *
          cosPoly (22304080655857 / 50000000000000) ≤
        389215744451 / 500000000000) ∧
    (778816512381 / 1000000000000 ≤
        2 * sinPoly (2789927557967 / 6250000000000) *
          cosPoly (2789927557967 / 6250000000000) ∧
      2 * sinPoly (2789927557967 / 6250000000000) *
          cosPoly (2789927557967 / 6250000000000) ≤
        389408256191 / 500000000000) ∧
    (9740015533 / 12500000000 ≤
        2 * sinPoly (4466952054323 / 10000000000000) *
          cosPoly (4466952054323 / 10000000000000) ∧
      2 * sinPoly (4466952054323 / 10000000000000) *
          cosPoly (4466952054323 / 10000000000000) ≤
        779201242641 / 1000000000000) ∧
    (195184307143 / 250000000000 ≤
        2 * sinPoly (44792239006261 / 100000000000000) *
          cosPoly (44792239006261 / 100000000000000) ∧
      2 * sinPoly (44792239006261 / 100000000000000) *
          cosPoly (44792239006261 / 100000000000000) ≤
        780737228573 / 1000000000000) ∧
    (781503458451 / 1000000000000 ≤
        2 * sinPoly (2803349889861 / 6250000000000) *
          cosPoly (2803349889861 / 6250000000000) ∧
      2 * sinPoly (2803349889861 / 6250000000000) *
          cosPoly (2803349889861 / 6250000000000) ≤
        195375864613 / 250000000000) ∧
    (3911342557 / 5000000000 ≤
        2 * sinPoly (11228739367323 / 25000000000000) *
          cosPoly (11228739367323 / 25000000000000) ∧
      2 * sinPoly (11228739367323 / 25000000000000) *
          cosPoly (11228739367323 / 25000000000000) ≤
        782268511401 / 1000000000000) ∧
    (391325298083 / 500000000000 ≤
        2 * sinPoly (44945637085049 / 100000000000000) *
          cosPoly (44945637085049 / 100000000000000) ∧
      2 * sinPoly (44945637085049 / 100000000000000) *
          cosPoly (44945637085049 / 100000000000000) ≤
        782650596167 / 1000000000000) ∧
    (783032386267 / 1000000000000 ≤
        2 * sinPoly (44976316700807 / 100000000000000) *
          cosPoly (44976316700807 / 100000000000000) ∧
      2 * sinPoly (44976316700807 / 100000000000000) *
          cosPoly (44976316700807 / 100000000000000) ≤
        195758096567 / 250000000000) ∧
    (783413881561 / 1000000000000 ≤
        2 * sinPoly (9001399263313 / 20000000000000) *
          cosPoly (9001399263313 / 20000000000000) ∧
      2 * sinPoly (9001399263313 / 20000000000000) *
          cosPoly (9001399263313 / 20000000000000) ≤
        391706940781 / 500000000000) ∧
    (391897540951 / 500000000000 ≤
        2 * sinPoly (22518837966161 / 50000000000000) *
          cosPoly (22518837966161 / 50000000000000) ∧
      2 * sinPoly (22518837966161 / 50000000000000) *
          cosPoly (22518837966161 / 50000000000000) ≤
        783795081903 / 1000000000000) ∧
    (196043996787 / 250000000000 ≤
        2 * sinPoly (563354444351 / 1250000000000) *
          cosPoly (563354444351 / 1250000000000) ∧
      2 * sinPoly (563354444351 / 1250000000000) *
          cosPoly (563354444351 / 1250000000000) ≤
        784175987149 / 1000000000000) ∧
    (156911319431 / 200000000000 ≤
        2 * sinPoly (22549517581919 / 50000000000000) *
          cosPoly (22549517581919 / 50000000000000) ∧
      2 * sinPoly (22549517581919 / 50000000000000) *
          cosPoly (22549517581919 / 50000000000000) ≤
        196139149289 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_145_512 :
    (776888465673 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (145 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (145 / 512 : ℚ)) ≤ (388444232837 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 11121360712171 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 145 / 512) (mid := 11121360712171 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1451_5120 :
    (388637330293 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1451 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1451 / 5120 : ℚ)) ≤ (777274660587 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 44516122464441 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1451 / 5120) (mid := 44516122464441 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_363_1280 :
    (388830281429 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (363 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (363 / 1280 : ℚ)) ≤ (777660562859 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 44546802080199 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 363 / 1280) (mid := 44546802080199 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_1453_5120 :
    (155609234469 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1453 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1453 / 5120 : ℚ)) ≤ (389023086173 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 44577481695957 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1453 / 5120) (mid := 44577481695957 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_727_2560 :
    (778431488901 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (727 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (727 / 2560 : ℚ)) ≤ (389215744451 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 22304080655857 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 727 / 2560) (mid := 22304080655857 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_291_1024 :
    (778816512381 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (291 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (291 / 1024 : ℚ)) ≤ (389408256191 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 2789927557967 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 291 / 1024) (mid := 2789927557967 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_91_320 :
    (9740015533 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 320 : ℚ)) ≤ (779201242641 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 4466952054323 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 320) (mid := 4466952054323 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_73_256 :
    (195184307143 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 256 : ℚ)) ≤ (780737228573 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 44792239006261 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 256) (mid := 44792239006261 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_731_2560 :
    (781503458451 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (731 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (731 / 2560 : ℚ)) ≤ (195375864613 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 2803349889861 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 731 / 2560) (mid := 2803349889861 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_183_640 :
    (3911342557 / 5000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (183 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (183 / 640 : ℚ)) ≤ (782268511401 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 11228739367323 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 183 / 640) (mid := 11228739367323 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_293_1024 :
    (391325298083 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (293 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (293 / 1024 : ℚ)) ≤ (782650596167 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 44945637085049 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 293 / 1024) (mid := 44945637085049 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_733_2560 :
    (783032386267 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (733 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (733 / 2560 : ℚ)) ≤ (195758096567 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 44976316700807 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 733 / 2560) (mid := 44976316700807 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1467_5120 :
    (783413881561 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1467 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1467 / 5120 : ℚ)) ≤ (391706940781 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 9001399263313 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1467 / 5120) (mid := 9001399263313 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_367_1280 :
    (391897540951 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (367 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (367 / 1280 : ℚ)) ≤ (783795081903 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 22518837966161 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 367 / 1280) (mid := 22518837966161 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1469_5120 :
    (196043996787 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1469 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1469 / 5120 : ℚ)) ≤ (784175987149 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 563354444351 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1469 / 5120) (mid := 563354444351 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_147_512 :
    (156911319431 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 512 : ℚ)) ≤ (196139149289 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 22549517581919 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 512) (mid := 22549517581919 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_46 :
    (2454115409 / 3125000000 ≤
        2 * sinPoly (45160394395353 / 100000000000000) *
          cosPoly (45160394395353 / 100000000000000) ∧
      2 * sinPoly (45160394395353 / 100000000000000) *
          cosPoly (45160394395353 / 100000000000000) ≤
        785316930881 / 1000000000000) ∧
    (196376707391 / 250000000000 ≤
        2 * sinPoly (1411741693851 / 3125000000000) *
          cosPoly (1411741693851 / 3125000000000) ∧
      2 * sinPoly (1411741693851 / 3125000000000) *
          cosPoly (1411741693851 / 3125000000000) ≤
        157101365913 / 200000000000) ∧
    (394173213813 / 500000000000 ≤
        2 * sinPoly (9081166264283 / 20000000000000) *
          cosPoly (9081166264283 / 20000000000000) ∧
      2 * sinPoly (9081166264283 / 20000000000000) *
          cosPoly (9081166264283 / 20000000000000) ≤
        788346427627 / 1000000000000) ∧
    (98731757143 / 125000000000 ≤
        2 * sinPoly (22764274892223 / 50000000000000) *
          cosPoly (22764274892223 / 50000000000000) ∧
      2 * sinPoly (22764274892223 / 50000000000000) *
          cosPoly (22764274892223 / 50000000000000) ≤
        157970811429 / 200000000000) ∧
    (791169330217 / 1000000000000 ≤
        2 * sinPoly (22817964219799 / 50000000000000) *
          cosPoly (22817964219799 / 50000000000000) ∧
      2 * sinPoly (22817964219799 / 50000000000000) *
          cosPoly (22817964219799 / 50000000000000) ≤
        395584665109 / 500000000000) ∧
    (1236495201 / 1562500000 ≤
        2 * sinPoly (45651268247477 / 100000000000000) *
          cosPoly (45651268247477 / 100000000000000) ∧
      2 * sinPoly (45651268247477 / 100000000000000) *
          cosPoly (45651268247477 / 100000000000000) ≤
        791356928641 / 1000000000000) ∧
    (7921065773 / 10000000000 ≤
        2 * sinPoly (2857039217437 / 6250000000000) *
          cosPoly (2857039217437 / 6250000000000) ∧
      2 * sinPoly (2857039217437 / 6250000000000) *
          cosPoly (2857039217437 / 6250000000000) ≤
        792106577301 / 1000000000000) ∧
    (792480954363 / 1000000000000 ≤
        2 * sinPoly (182973228379 / 400000000000) *
          cosPoly (182973228379 / 400000000000) ∧
      2 * sinPoly (182973228379 / 400000000000) *
          cosPoly (182973228379 / 400000000000) ≤
        198120238591 / 250000000000) ∧
    (792855033061 / 1000000000000 ≤
        2 * sinPoly (11443496677627 / 25000000000000) *
          cosPoly (11443496677627 / 25000000000000) ∧
      2 * sinPoly (11443496677627 / 25000000000000) *
          cosPoly (11443496677627 / 25000000000000) ≤
        396427516531 / 500000000000) ∧
    (793228813253 / 1000000000000 ≤
        2 * sinPoly (9160933265253 / 20000000000000) *
          cosPoly (9160933265253 / 20000000000000) ∧
      2 * sinPoly (9160933265253 / 20000000000000) *
          cosPoly (9160933265253 / 20000000000000) ≤
        396614406627 / 500000000000) ∧
    (793602294797 / 1000000000000 ≤
        2 * sinPoly (45835345942023 / 100000000000000) *
          cosPoly (45835345942023 / 100000000000000) ∧
      2 * sinPoly (45835345942023 / 100000000000000) *
          cosPoly (45835345942023 / 100000000000000) ≤
        396801147399 / 500000000000) ∧
    (396987738777 / 500000000000 ≤
        2 * sinPoly (45866025557781 / 100000000000000) *
          cosPoly (45866025557781 / 100000000000000) ∧
      2 * sinPoly (45866025557781 / 100000000000000) *
          cosPoly (45866025557781 / 100000000000000) ≤
        158795095511 / 200000000000) ∧
    (397174180691 / 500000000000 ≤
        2 * sinPoly (22948352586769 / 50000000000000) *
          cosPoly (22948352586769 / 50000000000000) ∧
      2 * sinPoly (22948352586769 / 50000000000000) *
          cosPoly (22948352586769 / 50000000000000) ≤
        794348361383 / 1000000000000) ∧
    (795093231693 / 1000000000000 ≤
        2 * sinPoly (22979032202527 / 50000000000000) *
          cosPoly (22979032202527 / 50000000000000) ∧
      2 * sinPoly (22979032202527 / 50000000000000) *
          cosPoly (22979032202527 / 50000000000000) ≤
        397546615847 / 500000000000) ∧
    (24869903269 / 31250000000 ≤
        2 * sinPoly (46019423636569 / 100000000000000) *
          cosPoly (46019423636569 / 100000000000000) ∧
      2 * sinPoly (46019423636569 / 100000000000000) *
          cosPoly (46019423636569 / 100000000000000) ≤
        795836904609 / 1000000000000) ∧
    (199330163443 / 250000000000 ≤
        2 * sinPoly (115355355249 / 250000000000) *
          cosPoly (115355355249 / 250000000000) ∧
      2 * sinPoly (115355355249 / 250000000000) *
          cosPoly (115355355249 / 250000000000) ≤
        797320653773 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_23_80 :
    (2454115409 / 3125000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 80 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 80 : ℚ)) ≤ (785316930881 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 45160394395353 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 80) (mid := 45160394395353 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_589_2048 :
    (196376707391 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (589 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (589 / 2048 : ℚ)) ≤ (157101365913 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 1411741693851 / 3125000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 589 / 2048) (mid := 1411741693851 / 3125000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_37_128 :
    (394173213813 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 128 : ℚ)) ≤ (788346427627 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 9081166264283 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 128) (mid := 9081166264283 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_371_1280 :
    (98731757143 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (371 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (371 / 1280 : ℚ)) ≤ (157970811429 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 22764274892223 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 371 / 1280) (mid := 22764274892223 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_595_2048 :
    (791169330217 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (595 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (595 / 2048 : ℚ)) ≤ (395584665109 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 22817964219799 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 595 / 2048) (mid := 22817964219799 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_93_320 :
    (1236495201 / 1562500000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 320 : ℚ)) ≤ (791356928641 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 45651268247477 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 320) (mid := 45651268247477 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_149_512 :
    (7921065773 / 10000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (149 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (149 / 512 : ℚ)) ≤ (792106577301 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 2857039217437 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 149 / 512) (mid := 2857039217437 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_1491_5120 :
    (792480954363 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1491 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1491 / 5120 : ℚ)) ≤ (198120238591 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 182973228379 / 400000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1491 / 5120) (mid := 182973228379 / 400000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_373_1280 :
    (792855033061 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (373 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (373 / 1280 : ℚ)) ≤ (396427516531 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 11443496677627 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 373 / 1280) (mid := 11443496677627 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1493_5120 :
    (793228813253 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1493 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1493 / 5120 : ℚ)) ≤ (396614406627 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 9160933265253 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1493 / 5120) (mid := 9160933265253 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_747_2560 :
    (793602294797 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (747 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (747 / 2560 : ℚ)) ≤ (396801147399 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 45835345942023 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 747 / 2560) (mid := 45835345942023 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_299_1024 :
    (396987738777 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (299 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (299 / 1024 : ℚ)) ≤ (158795095511 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 45866025557781 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 299 / 1024) (mid := 45866025557781 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_187_640 :
    (397174180691 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (187 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (187 / 640 : ℚ)) ≤ (794348361383 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 22948352586769 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 187 / 640) (mid := 22948352586769 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_749_2560 :
    (795093231693 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (749 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (749 / 2560 : ℚ)) ≤ (397546615847 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 22979032202527 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 749 / 2560) (mid := 22979032202527 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_75_256 :
    (24869903269 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (75 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (75 / 256 : ℚ)) ≤ (795836904609 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 46019423636569 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 75 / 256) (mid := 46019423636569 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_47_160 :
    (199330163443 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 160 : ℚ)) ≤ (797320653773 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 115355355249 / 250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 160) (mid := 115355355249 / 250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_47 :
    (797690840943 / 1000000000000 ≤
        2 * sinPoly (23086410857679 / 50000000000000) *
          cosPoly (23086410857679 / 50000000000000) ∧
      2 * sinPoly (23086410857679 / 50000000000000) *
          cosPoly (23086410857679 / 50000000000000) ≤
        49855677559 / 62500000000) ∧
    (798060727787 / 1000000000000 ≤
        2 * sinPoly (11550875332779 / 25000000000000) *
          cosPoly (11550875332779 / 25000000000000) ∧
      2 * sinPoly (11550875332779 / 25000000000000) *
          cosPoly (11550875332779 / 25000000000000) ≤
        199515181947 / 250000000000) ∧
    (199607578541 / 250000000000 ≤
        2 * sinPoly (46234180946873 / 100000000000000) *
          cosPoly (46234180946873 / 100000000000000) ∧
      2 * sinPoly (46234180946873 / 100000000000000) *
          cosPoly (46234180946873 / 100000000000000) ≤
        159686062833 / 200000000000) ∧
    (12481243749 / 15625000000 ≤
        2 * sinPoly (46264860562631 / 100000000000000) *
          cosPoly (46264860562631 / 100000000000000) ∧
      2 * sinPoly (46264860562631 / 100000000000000) *
          cosPoly (46264860562631 / 100000000000000) ≤
        798799599937 / 1000000000000) ∧
    (799168584963 / 1000000000000 ≤
        2 * sinPoly (46295540178389 / 100000000000000) *
          cosPoly (46295540178389 / 100000000000000) ∧
      2 * sinPoly (46295540178389 / 100000000000000) *
          cosPoly (46295540178389 / 100000000000000) ≤
        199792146241 / 250000000000) ∧
    (799537269107 / 1000000000000 ≤
        2 * sinPoly (23163109897073 / 50000000000000) *
          cosPoly (23163109897073 / 50000000000000) ∧
      2 * sinPoly (23163109897073 / 50000000000000) *
          cosPoly (23163109897073 / 50000000000000) ≤
        199884317277 / 250000000000) ∧
    (80027373419 / 100000000000 ≤
        2 * sinPoly (23193789512831 / 50000000000000) *
          cosPoly (23193789512831 / 50000000000000) ∧
      2 * sinPoly (23193789512831 / 50000000000000) *
          cosPoly (23193789512831 / 50000000000000) ≤
        800273734191 / 1000000000000) ∧
    (50028603887 / 62500000000 ≤
        2 * sinPoly (46402918833541 / 100000000000000) *
          cosPoly (46402918833541 / 100000000000000) ∧
      2 * sinPoly (46402918833541 / 100000000000000) *
          cosPoly (46402918833541 / 100000000000000) ≤
        800457662193 / 1000000000000) ∧
    (20080188287 / 25000000000 ≤
        2 * sinPoly (46633015951723 / 100000000000000) *
          cosPoly (46633015951723 / 100000000000000) ∧
      2 * sinPoly (46633015951723 / 100000000000000) *
          cosPoly (46633015951723 / 100000000000000) ≤
        803207531481 / 1000000000000) ∧
    (805940390571 / 1000000000000 ≤
        2 * sinPoly (23431556534953 / 50000000000000) *
          cosPoly (23431556534953 / 50000000000000) ∧
      2 * sinPoly (23431556534953 / 50000000000000) *
          cosPoly (23431556534953 / 50000000000000) ≤
        201485097643 / 250000000000) ∧
    (806847553543 / 1000000000000 ≤
        2 * sinPoly (46939812109301 / 100000000000000) *
          cosPoly (46939812109301 / 100000000000000) ∧
      2 * sinPoly (46939812109301 / 100000000000000) *
          cosPoly (46939812109301 / 100000000000000) ≤
        100855944193 / 125000000000) ∧
    (403604943623 / 500000000000 ≤
        2 * sinPoly (23485245862529 / 50000000000000) *
          cosPoly (23485245862529 / 50000000000000) ∧
      2 * sinPoly (23485245862529 / 50000000000000) *
          cosPoly (23485245862529 / 50000000000000) ≤
        807209887247 / 1000000000000) ∧
    (807571917039 / 1000000000000 ≤
        2 * sinPoly (2937573208801 / 6250000000000) *
          cosPoly (2937573208801 / 6250000000000) ∧
      2 * sinPoly (2937573208801 / 6250000000000) *
          cosPoly (2937573208801 / 6250000000000) ≤
        10094648963 / 12500000000) ∧
    (25247926337 / 31250000000 ≤
        2 * sinPoly (23515925478287 / 50000000000000) *
          cosPoly (23515925478287 / 50000000000000) ∧
      2 * sinPoly (23515925478287 / 50000000000000) *
          cosPoly (23515925478287 / 50000000000000) ≤
        161586728557 / 200000000000) ∧
    (161659012869 / 200000000000 ≤
        2 * sinPoly (47062530572331 / 100000000000000) *
          cosPoly (47062530572331 / 100000000000000) ∧
      2 * sinPoly (47062530572331 / 100000000000000) *
          cosPoly (47062530572331 / 100000000000000) ≤
        404147532173 / 500000000000) ∧
    (202164045397 / 250000000000 ≤
        2 * sinPoly (47093210188089 / 100000000000000) *
          cosPoly (47093210188089 / 100000000000000) ∧
      2 * sinPoly (47093210188089 / 100000000000000) *
          cosPoly (47093210188089 / 100000000000000) ≤
        808656181589 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_301_1024 :
    (797690840943 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (301 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (301 / 1024 : ℚ)) ≤ (49855677559 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 23086410857679 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 301 / 1024) (mid := 23086410857679 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_753_2560 :
    (798060727787 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (753 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (753 / 2560 : ℚ)) ≤ (199515181947 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 11550875332779 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 753 / 2560) (mid := 11550875332779 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_1507_5120 :
    (199607578541 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1507 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1507 / 5120 : ℚ)) ≤ (159686062833 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 46234180946873 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1507 / 5120) (mid := 46234180946873 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_377_1280 :
    (12481243749 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (377 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (377 / 1280 : ℚ)) ≤ (798799599937 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 46264860562631 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 377 / 1280) (mid := 46264860562631 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_1509_5120 :
    (799168584963 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1509 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1509 / 5120 : ℚ)) ≤ (199792146241 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 46295540178389 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1509 / 5120) (mid := 46295540178389 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_151_512 :
    (799537269107 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (151 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (151 / 512 : ℚ)) ≤ (199884317277 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 23163109897073 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 151 / 512) (mid := 23163109897073 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_189_640 :
    (80027373419 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (189 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (189 / 640 : ℚ)) ≤ (800273734191 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 23193789512831 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 189 / 640) (mid := 23193789512831 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_605_2048 :
    (50028603887 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (605 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (605 / 2048 : ℚ)) ≤ (800457662193 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 46402918833541 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 605 / 2048) (mid := 46402918833541 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_19_64 :
    (20080188287 / 25000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 64 : ℚ)) ≤ (803207531481 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 46633015951723 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 64) (mid := 46633015951723 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_611_2048 :
    (805940390571 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (611 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (611 / 2048 : ℚ)) ≤ (201485097643 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 23431556534953 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 611 / 2048) (mid := 23431556534953 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_153_512 :
    (806847553543 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (153 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (153 / 512 : ℚ)) ≤ (100855944193 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 46939812109301 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 153 / 512) (mid := 46939812109301 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1531_5120 :
    (403604943623 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1531 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1531 / 5120 : ℚ)) ≤ (807209887247 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 23485245862529 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1531 / 5120) (mid := 23485245862529 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_383_1280 :
    (807571917039 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (383 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (383 / 1280 : ℚ)) ≤ (10094648963 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 2937573208801 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 383 / 1280) (mid := 2937573208801 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1533_5120 :
    (25247926337 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1533 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1533 / 5120 : ℚ)) ≤ (161586728557 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 23515925478287 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1533 / 5120) (mid := 23515925478287 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_767_2560 :
    (161659012869 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (767 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (767 / 2560 : ℚ)) ≤ (404147532173 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 47062530572331 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 767 / 2560) (mid := 47062530572331 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_307_1024 :
    (202164045397 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (307 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (307 / 1024 : ℚ)) ≤ (808656181589 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_47
  refine sin_interval (mid := 47093210188089 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 307 / 1024) (mid := 47093210188089 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
