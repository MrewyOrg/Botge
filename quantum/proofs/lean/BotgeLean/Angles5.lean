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
theorem sinCenters_20 :
    (125450363099 / 200000000000 ≤
        2 * sinPoly (33900975412273 / 100000000000000) *
          cosPoly (33900975412273 / 100000000000000) ∧
      2 * sinPoly (33900975412273 / 100000000000000) *
          cosPoly (33900975412273 / 100000000000000) ≤
        78406476937 / 125000000000) ∧
    (628684379457 / 1000000000000 ≤
        2 * sinPoly (16996507129773 / 50000000000000) *
          cosPoly (16996507129773 / 50000000000000) ∧
      2 * sinPoly (16996507129773 / 50000000000000) *
          cosPoly (16996507129773 / 50000000000000) ≤
        314342189729 / 500000000000) ∧
    (314819119457 / 500000000000 ≤
        2 * sinPoly (34054373491061 / 100000000000000) *
          cosPoly (34054373491061 / 100000000000000) ∧
      2 * sinPoly (34054373491061 / 100000000000000) *
          cosPoly (34054373491061 / 100000000000000) ≤
        125927647783 / 200000000000) ∧
    (157707307407 / 250000000000 ≤
        2 * sinPoly (4266384066307 / 12500000000000) *
          cosPoly (4266384066307 / 12500000000000) ∧
      2 * sinPoly (4266384066307 / 12500000000000) *
          cosPoly (4266384066307 / 12500000000000) ≤
        630829229629 / 1000000000000) ∧
    (637943903621 / 1000000000000 ≤
        2 * sinPoly (34591266766821 / 100000000000000) *
          cosPoly (34591266766821 / 100000000000000) ∧
      2 * sinPoly (34591266766821 / 100000000000000) *
          cosPoly (34591266766821 / 100000000000000) ≤
        318971951811 / 500000000000) ∧
    (639124444863 / 1000000000000 ≤
        2 * sinPoly (6933593161243 / 20000000000000) *
          cosPoly (6933593161243 / 20000000000000) ∧
      2 * sinPoly (6933593161243 / 20000000000000) *
          cosPoly (6933593161243 / 20000000000000) ≤
        9986319451 / 15625000000) ∧
    (640067795167 / 1000000000000 ≤
        2 * sinPoly (34729325037731 / 100000000000000) *
          cosPoly (34729325037731 / 100000000000000) ∧
      2 * sinPoly (34729325037731 / 100000000000000) *
          cosPoly (34729325037731 / 100000000000000) ≤
        20002118599 / 31250000000) ∧
    (80185126601 / 125000000000 ≤
        2 * sinPoly (8705340971251 / 25000000000000) *
          cosPoly (8705340971251 / 25000000000000) ∧
      2 * sinPoly (8705340971251 / 25000000000000) *
          cosPoly (8705340971251 / 25000000000000) ≤
        641481012809 / 1000000000000) ∧
    (645707604823 / 1000000000000 ≤
        2 * sinPoly (35097480426823 / 100000000000000) *
          cosPoly (35097480426823 / 100000000000000) ∧
      2 * sinPoly (35097480426823 / 100000000000000) *
          cosPoly (35097480426823 / 100000000000000) ≤
        80713450603 / 125000000000) ∧
    (646176012983 / 1000000000000 ≤
        2 * sinPoly (35128160042581 / 100000000000000) *
          cosPoly (35128160042581 / 100000000000000) ∧
      2 * sinPoly (35128160042581 / 100000000000000) *
          cosPoly (35128160042581 / 100000000000000) ≤
        80772001623 / 125000000000) ∧
    (647579777063 / 1000000000000 ≤
        2 * sinPoly (17610099444927 / 50000000000000) *
          cosPoly (17610099444927 / 50000000000000) ∧
      2 * sinPoly (17610099444927 / 50000000000000) *
          cosPoly (17610099444927 / 50000000000000) ≤
        80947472133 / 125000000000) ∧
    (324257200511 / 500000000000 ≤
        2 * sinPoly (3528155812137 / 10000000000000) *
          cosPoly (3528155812137 / 10000000000000) ∧
      2 * sinPoly (3528155812137 / 10000000000000) *
          cosPoly (3528155812137 / 10000000000000) ≤
        648514401023 / 1000000000000) ∧
    (64968130739 / 100000000000 ≤
        2 * sinPoly (8839564290191 / 25000000000000) *
          cosPoly (8839564290191 / 25000000000000) ∧
      2 * sinPoly (8839564290191 / 25000000000000) *
          cosPoly (8839564290191 / 25000000000000) ≤
        649681307391 / 1000000000000) ∧
    (653172842953 / 1000000000000 ≤
        2 * sinPoly (35588354278947 / 100000000000000) *
          cosPoly (35588354278947 / 100000000000000) ∧
      2 * sinPoly (35588354278947 / 100000000000000) *
          cosPoly (35588354278947 / 100000000000000) ≤
        326586421477 / 500000000000) ∧
    (5117416749 / 7812500000 ≤
        2 * sinPoly (17855536370989 / 50000000000000) *
          cosPoly (17855536370989 / 50000000000000) ∧
      2 * sinPoly (17855536370989 / 50000000000000) *
          cosPoly (17855536370989 / 50000000000000) ≤
        655029343873 / 1000000000000) ∧
    (656650545729 / 1000000000000 ≤
        2 * sinPoly (3581845139713 / 10000000000000) *
          cosPoly (3581845139713 / 10000000000000) ∧
      2 * sinPoly (3581845139713 / 10000000000000) *
          cosPoly (3581845139713 / 10000000000000) ≤
        65665054573 / 100000000000) :=
  by
  decide +kernel

theorem sinIv_221_1024 :
    (125450363099 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (221 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (221 / 1024 : ℚ)) ≤ (78406476937 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 33900975412273 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 221 / 1024) (mid := 33900975412273 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_277_1280 :
    (628684379457 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (277 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (277 / 1280 : ℚ)) ≤ (314342189729 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 16996507129773 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 277 / 1280) (mid := 16996507129773 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_111_512 :
    (314819119457 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (111 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (111 / 512 : ℚ)) ≤ (125927647783 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 34054373491061 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 111 / 512) (mid := 34054373491061 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_445_2048 :
    (157707307407 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (445 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (445 / 2048 : ℚ)) ≤ (630829229629 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 4266384066307 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 445 / 2048) (mid := 4266384066307 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_451_2048 :
    (637943903621 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (451 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (451 / 2048 : ℚ)) ≤ (318971951811 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 34591266766821 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 451 / 2048) (mid := 34591266766821 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_113_512 :
    (639124444863 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (113 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (113 / 512 : ℚ)) ≤ (9986319451 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 6933593161243 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 113 / 512) (mid := 6933593161243 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_283_1280 :
    (640067795167 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (283 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (283 / 1280 : ℚ)) ≤ (20002118599 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 34729325037731 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 283 / 1280) (mid := 34729325037731 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_227_1024 :
    (80185126601 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 1024 : ℚ)) ≤ (641481012809 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 8705340971251 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 1024) (mid := 8705340971251 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_143_640 :
    (645707604823 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (143 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (143 / 640 : ℚ)) ≤ (80713450603 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 35097480426823 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 143 / 640) (mid := 35097480426823 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_229_1024 :
    (646176012983 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (229 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (229 / 1024 : ℚ)) ≤ (80772001623 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 35128160042581 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 229 / 1024) (mid := 35128160042581 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_287_1280 :
    (647579777063 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (287 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (287 / 1280 : ℚ)) ≤ (80947472133 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 17610099444927 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 287 / 1280) (mid := 17610099444927 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_115_512 :
    (324257200511 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (115 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (115 / 512 : ℚ)) ≤ (648514401023 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 3528155812137 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 115 / 512) (mid := 3528155812137 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_461_2048 :
    (64968130739 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (461 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (461 / 2048 : ℚ)) ≤ (649681307391 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 8839564290191 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 461 / 2048) (mid := 8839564290191 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_29_128 :
    (653172842953 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 128 : ℚ)) ≤ (326586421477 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 35588354278947 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 128) (mid := 35588354278947 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_291_1280 :
    (5117416749 / 7812500000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (291 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (291 / 1280 : ℚ)) ≤ (655029343873 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 17855536370989 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 291 / 1280) (mid := 17855536370989 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_467_2048 :
    (656650545729 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (467 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (467 / 2048 : ℚ)) ≤ (65665054573 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_20
  refine sin_interval (mid := 3581845139713 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 467 / 2048) (mid := 3581845139713 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_21 :
    (656881898943 / 1000000000000 ≤
        2 * sinPoly (35833791205009 / 100000000000000) *
          cosPoly (35833791205009 / 100000000000000) ∧
      2 * sinPoly (35833791205009 / 100000000000000) *
          cosPoly (35833791205009 / 100000000000000) ≤
        10263779671 / 15625000000) ∧
    (657806693297 / 1000000000000 ≤
        2 * sinPoly (8973787609131 / 25000000000000) *
          cosPoly (8973787609131 / 25000000000000) ∧
      2 * sinPoly (8973787609131 / 25000000000000) *
          cosPoly (8973787609131 / 25000000000000) ≤
        328903346649 / 500000000000) ∧
    (329365248503 / 500000000000 ≤
        2 * sinPoly (35956509668039 / 100000000000000) *
          cosPoly (35956509668039 / 100000000000000) ∧
      2 * sinPoly (35956509668039 / 100000000000000) *
          cosPoly (35956509668039 / 100000000000000) ≤
        658730497007 / 1000000000000) ∧
    (660114342067 / 1000000000000 ≤
        2 * sinPoly (36048548515313 / 100000000000000) *
          cosPoly (36048548515313 / 100000000000000) ∧
      2 * sinPoly (36048548515313 / 100000000000000) *
          cosPoly (36048548515313 / 100000000000000) ≤
        165028585517 / 250000000000) ∧
    (26423005077 / 40000000000 ≤
        2 * sinPoly (3607922813107 / 10000000000000) *
          cosPoly (3607922813107 / 10000000000000) ∧
      2 * sinPoly (3607922813107 / 10000000000000) *
          cosPoly (3607922813107 / 10000000000000) ≤
        330287563463 / 500000000000) ∧
    (66241577759 / 100000000000 ≤
        2 * sinPoly (36201946594101 / 100000000000000) *
          cosPoly (36201946594101 / 100000000000000) ∧
      2 * sinPoly (36201946594101 / 100000000000000) *
          cosPoly (36201946594101 / 100000000000000) ≤
        662415777591 / 1000000000000) ∧
    (664252437911 / 1000000000000 ≤
        2 * sinPoly (9081166264283 / 25000000000000) *
          cosPoly (9081166264283 / 25000000000000) ∧
      2 * sinPoly (9081166264283 / 25000000000000) *
          cosPoly (9081166264283 / 25000000000000) ≤
        83031554739 / 125000000000) ∧
    (664710978203 / 1000000000000 ≤
        2 * sinPoly (3635534467289 / 10000000000000) *
          cosPoly (3635534467289 / 10000000000000) ∧
      2 * sinPoly (3635534467289 / 10000000000000) *
          cosPoly (3635534467289 / 10000000000000) ≤
        166177744551 / 250000000000) ∧
    (26643403873 / 40000000000 ≤
        2 * sinPoly (36447383520163 / 100000000000000) *
          cosPoly (36447383520163 / 100000000000000) ∧
      2 * sinPoly (36447383520163 / 100000000000000) *
          cosPoly (36447383520163 / 100000000000000) ≤
        333042548413 / 500000000000) ∧
    (666999922303 / 1000000000000 ≤
        2 * sinPoly (18254371375839 / 50000000000000) *
          cosPoly (18254371375839 / 50000000000000) ∧
      2 * sinPoly (18254371375839 / 50000000000000) *
          cosPoly (18254371375839 / 50000000000000) ≤
        5210936893 / 7812500000) ∧
    (334071020713 / 500000000000 ≤
        2 * sinPoly (36585441791073 / 100000000000000) *
          cosPoly (36585441791073 / 100000000000000) ∧
      2 * sinPoly (36585441791073 / 100000000000000) *
          cosPoly (36585441791073 / 100000000000000) ≤
        668142041427 / 1000000000000) ∧
    (337480823051 / 500000000000 ≤
        2 * sinPoly (18522818013719 / 50000000000000) *
          cosPoly (18522818013719 / 50000000000000) ∧
      2 * sinPoly (18522818013719 / 50000000000000) *
          cosPoly (18522818013719 / 50000000000000) ≤
        674961646103 / 1000000000000) ∧
    (27043708143 / 40000000000 ≤
        2 * sinPoly (37122335066833 / 100000000000000) *
          cosPoly (37122335066833 / 100000000000000) ∧
      2 * sinPoly (37122335066833 / 100000000000000) *
          cosPoly (37122335066833 / 100000000000000) ≤
        84511587947 / 125000000000) ∧
    (27079856169 / 40000000000 ≤
        2 * sinPoly (9295923574587 / 25000000000000) *
          cosPoly (9295923574587 / 25000000000000) ∧
      2 * sinPoly (9295923574587 / 25000000000000) *
          cosPoly (9295923574587 / 25000000000000) ≤
        338498202113 / 500000000000) ∧
    (678350043129 / 1000000000000 ≤
        2 * sinPoly (37275733145621 / 100000000000000) *
          cosPoly (37275733145621 / 100000000000000) ∧
      2 * sinPoly (37275733145621 / 100000000000000) *
          cosPoly (37275733145621 / 100000000000000) ≤
        67835004313 / 100000000000) ∧
    (136120199559 / 200000000000 ≤
        2 * sinPoly (3742913122441 / 10000000000000) *
          cosPoly (3742913122441 / 10000000000000) ∧
      2 * sinPoly (3742913122441 / 10000000000000) *
          cosPoly (3742913122441 / 10000000000000) ≤
        170150249449 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_73_320 :
    (656881898943 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 320 : ℚ)) ≤ (10263779671 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 35833791205009 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 320) (mid := 35833791205009 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_117_512 :
    (657806693297 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 512 : ℚ)) ≤ (328903346649 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 8973787609131 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 512) (mid := 8973787609131 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_293_1280 :
    (329365248503 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (293 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (293 / 1280 : ℚ)) ≤ (658730497007 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 35956509668039 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 293 / 1280) (mid := 35956509668039 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_235_1024 :
    (660114342067 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (235 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (235 / 1024 : ℚ)) ≤ (165028585517 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 36048548515313 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 235 / 1024) (mid := 36048548515313 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_147_640 :
    (26423005077 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 640 : ℚ)) ≤ (330287563463 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 3607922813107 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 640) (mid := 3607922813107 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_59_256 :
    (66241577759 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (59 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (59 / 256 : ℚ)) ≤ (662415777591 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 36201946594101 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 59 / 256) (mid := 36201946594101 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_37_160 :
    (664252437911 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 160 : ℚ)) ≤ (83031554739 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 9081166264283 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 160) (mid := 9081166264283 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_237_1024 :
    (664710978203 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (237 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (237 / 1024 : ℚ)) ≤ (166177744551 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 3635534467289 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 237 / 1024) (mid := 3635534467289 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_297_1280 :
    (26643403873 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (297 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (297 / 1280 : ℚ)) ≤ (333042548413 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 36447383520163 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 297 / 1280) (mid := 36447383520163 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_119_512 :
    (666999922303 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (119 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (119 / 512 : ℚ)) ≤ (5210936893 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 18254371375839 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 119 / 512) (mid := 18254371375839 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_477_2048 :
    (334071020713 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (477 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (477 / 2048 : ℚ)) ≤ (668142041427 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 36585441791073 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 477 / 2048) (mid := 36585441791073 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_483_2048 :
    (337480823051 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (483 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (483 / 2048 : ℚ)) ≤ (674961646103 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 18522818013719 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 483 / 2048) (mid := 18522818013719 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_121_512 :
    (27043708143 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (121 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (121 / 512 : ℚ)) ≤ (84511587947 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 37122335066833 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 121 / 512) (mid := 37122335066833 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_303_1280 :
    (27079856169 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (303 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (303 / 1280 : ℚ)) ≤ (338498202113 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 9295923574587 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 303 / 1280) (mid := 9295923574587 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_243_1024 :
    (678350043129 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (243 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (243 / 1024 : ℚ)) ≤ (67835004313 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 37275733145621 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 243 / 1024) (mid := 37275733145621 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_61_256 :
    (136120199559 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (61 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (61 / 256 : ℚ)) ≤ (170150249449 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_21
  refine sin_interval (mid := 3742913122441 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 61 / 256) (mid := 3742913122441 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_22 :
    (85299643771 / 125000000000 ≤
        2 * sinPoly (469398121093 / 1250000000000) *
          cosPoly (469398121093 / 1250000000000) ∧
      2 * sinPoly (469398121093 / 1250000000000) *
          cosPoly (469398121093 / 1250000000000) ≤
        682397150169 / 1000000000000) ∧
    (136569109277 / 200000000000 ≤
        2 * sinPoly (18791264651599 / 50000000000000) *
          cosPoly (18791264651599 / 50000000000000) ∧
      2 * sinPoly (18791264651599 / 50000000000000) *
          cosPoly (18791264651599 / 50000000000000) ≤
        341422773193 / 500000000000) ∧
    (684189191831 / 1000000000000 ≤
        2 * sinPoly (37674568150471 / 100000000000000) *
          cosPoly (37674568150471 / 100000000000000) ∧
      2 * sinPoly (37674568150471 / 100000000000000) *
          cosPoly (37674568150471 / 100000000000000) ≤
        85523648979 / 125000000000) ∧
    (171270916943 / 250000000000 ≤
        2 * sinPoly (37735927381987 / 100000000000000) *
          cosPoly (37735927381987 / 100000000000000) ∧
      2 * sinPoly (37735927381987 / 100000000000000) *
          cosPoly (37735927381987 / 100000000000000) ≤
        685083667773 / 1000000000000) ∧
    (68597711199 / 100000000000 ≤
        2 * sinPoly (18898643306751 / 50000000000000) *
          cosPoly (18898643306751 / 50000000000000) ∧
      2 * sinPoly (18898643306751 / 50000000000000) *
          cosPoly (18898643306751 / 50000000000000) ≤
        685977111991 / 1000000000000) ∧
    (1072187987 / 1562500000 ≤
        2 * sinPoly (37812626421381 / 100000000000000) *
          cosPoly (37812626421381 / 100000000000000) ∧
      2 * sinPoly (37812626421381 / 100000000000000) *
          cosPoly (37812626421381 / 100000000000000) ≤
        686200311681 / 1000000000000) ∧
    (687760899873 / 1000000000000 ≤
        2 * sinPoly (37920005076533 / 100000000000000) *
          cosPoly (37920005076533 / 100000000000000) ∧
      2 * sinPoly (37920005076533 / 100000000000000) *
          cosPoly (37920005076533 / 100000000000000) ≤
        343880449937 / 500000000000) ∧
    (689540544737 / 1000000000000 ≤
        2 * sinPoly (9510680884891 / 25000000000000) *
          cosPoly (9510680884891 / 25000000000000) ∧
      2 * sinPoly (9510680884891 / 25000000000000) *
          cosPoly (9510680884891 / 25000000000000) ≤
        344770272369 / 500000000000) ∧
    (692866174817 / 1000000000000 ≤
        2 * sinPoly (38272820657747 / 100000000000000) *
          cosPoly (38272820657747 / 100000000000000) ∧
      2 * sinPoly (38272820657747 / 100000000000000) *
          cosPoly (38272820657747 / 100000000000000) ≤
        346433087409 / 500000000000) ∧
    (693971460889 / 1000000000000 ≤
        2 * sinPoly (38349519697141 / 100000000000000) *
          cosPoly (38349519697141 / 100000000000000) ∧
      2 * sinPoly (38349519697141 / 100000000000000) *
          cosPoly (38349519697141 / 100000000000000) ≤
        69397146089 / 100000000000) ∧
    (5558836113 / 8000000000 ≤
        2 * sinPoly (2400679933041 / 6250000000000) *
          cosPoly (2400679933041 / 6250000000000) ∧
      2 * sinPoly (2400679933041 / 6250000000000) *
          cosPoly (2400679933041 / 6250000000000) ≤
        347427257063 / 500000000000) ∧
    (696177131491 / 1000000000000 ≤
        2 * sinPoly (3850291777593 / 10000000000000) *
          cosPoly (3850291777593 / 10000000000000) ∧
      2 * sinPoly (3850291777593 / 10000000000000) *
          cosPoly (3850291777593 / 10000000000000) ≤
        174044282873 / 250000000000) ∧
    (43538592497 / 62500000000 ≤
        2 * sinPoly (38533597391687 / 100000000000000) *
          cosPoly (38533597391687 / 100000000000000) ∧
      2 * sinPoly (38533597391687 / 100000000000000) *
          cosPoly (38533597391687 / 100000000000000) ≤
        696617479953 / 1000000000000) ∧
    (700568793943 / 1000000000000 ≤
        2 * sinPoly (38809713933507 / 100000000000000) *
          cosPoly (38809713933507 / 100000000000000) ∧
      2 * sinPoly (38809713933507 / 100000000000000) *
          cosPoly (38809713933507 / 100000000000000) ≤
        87571099243 / 125000000000) ∧
    (175470289213 / 250000000000 ≤
        2 * sinPoly (1945087639039 / 5000000000000) *
          cosPoly (1945087639039 / 5000000000000) ∧
      2 * sinPoly (1945087639039 / 5000000000000) *
          cosPoly (1945087639039 / 5000000000000) ≤
        701881156853 / 1000000000000) ∧
    (702754744457 / 1000000000000 ≤
        2 * sinPoly (7792622402459 / 20000000000000) *
          cosPoly (7792622402459 / 20000000000000) ∧
      2 * sinPoly (7792622402459 / 20000000000000) *
          cosPoly (7792622402459 / 20000000000000) ≤
        351377372229 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_153_640 :
    (85299643771 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (153 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (153 / 640 : ℚ)) ≤ (682397150169 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 469398121093 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 153 / 640) (mid := 469398121093 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_245_1024 :
    (136569109277 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (245 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (245 / 1024 : ℚ)) ≤ (341422773193 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 18791264651599 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 245 / 1024) (mid := 18791264651599 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_307_1280 :
    (684189191831 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (307 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (307 / 1280 : ℚ)) ≤ (85523648979 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 37674568150471 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 307 / 1280) (mid := 37674568150471 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_123_512 :
    (171270916943 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 512 : ℚ)) ≤ (685083667773 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 37735927381987 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 123 / 512) (mid := 37735927381987 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_77_320 :
    (68597711199 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 320 : ℚ)) ≤ (685977111991 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 18898643306751 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 320) (mid := 18898643306751 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_493_2048 :
    (1072187987 / 1562500000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (493 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (493 / 2048 : ℚ)) ≤ (686200311681 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 37812626421381 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 493 / 2048) (mid := 37812626421381 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_309_1280 :
    (687760899873 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (309 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (309 / 1280 : ℚ)) ≤ (343880449937 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 37920005076533 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 309 / 1280) (mid := 37920005076533 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_31_128 :
    (689540544737 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (31 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (31 / 128 : ℚ)) ≤ (344770272369 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 9510680884891 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 31 / 128) (mid := 9510680884891 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_499_2048 :
    (692866174817 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (499 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (499 / 2048 : ℚ)) ≤ (346433087409 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 38272820657747 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 499 / 2048) (mid := 38272820657747 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_125_512 :
    (693971460889 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (125 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (125 / 512 : ℚ)) ≤ (69397146089 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 38349519697141 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 125 / 512) (mid := 38349519697141 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_313_1280 :
    (5558836113 / 8000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (313 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (313 / 1280 : ℚ)) ≤ (347427257063 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 2400679933041 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 313 / 1280) (mid := 2400679933041 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_251_1024 :
    (696177131491 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (251 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (251 / 1024 : ℚ)) ≤ (174044282873 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 3850291777593 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 251 / 1024) (mid := 3850291777593 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_157_640 :
    (43538592497 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 640 : ℚ)) ≤ (696617479953 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 38533597391687 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 640) (mid := 38533597391687 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_253_1024 :
    (700568793943 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 1024 : ℚ)) ≤ (87571099243 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 38809713933507 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 1024) (mid := 38809713933507 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_317_1280 :
    (175470289213 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (317 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (317 / 1280 : ℚ)) ≤ (701881156853 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 1945087639039 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 317 / 1280) (mid := 1945087639039 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_127_512 :
    (702754744457 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (127 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (127 / 512 : ℚ)) ≤ (351377372229 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_22
  refine sin_interval (mid := 7792622402459 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 127 / 512) (mid := 7792622402459 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_23 :
    (175961310131 / 250000000000 ≤
        2 * sinPoly (3903981105169 / 10000000000000) *
          cosPoly (3903981105169 / 10000000000000) ∧
      2 * sinPoly (3903981105169 / 10000000000000) *
          cosPoly (3903981105169 / 10000000000000) ≤
        28153809621 / 40000000000) ∧
    (353553390593 / 500000000000 ≤
        2 * sinPoly (2454369260617 / 6250000000000) *
          cosPoly (2454369260617 / 6250000000000) ∧
      2 * sinPoly (2454369260617 / 6250000000000) *
          cosPoly (2454369260617 / 6250000000000) ≤
        707106781187 / 1000000000000) ∧
    (710353346857 / 1000000000000 ≤
        2 * sinPoly (7900001057611 / 20000000000000) *
          cosPoly (7900001057611 / 20000000000000) ∧
      2 * sinPoly (7900001057611 / 20000000000000) *
          cosPoly (7900001057611 / 20000000000000) ≤
        355176673429 / 500000000000) ∧
    (142286439149 / 200000000000 ≤
        2 * sinPoly (791534086549 / 2000000000000) *
          cosPoly (791534086549 / 2000000000000) ∧
      2 * sinPoly (791534086549 / 2000000000000) *
          cosPoly (791534086549 / 2000000000000) ≤
        355716097873 / 500000000000) ∧
    (44518379353 / 62500000000 ≤
        2 * sinPoly (7927612711793 / 20000000000000) *
          cosPoly (7927612711793 / 20000000000000) ∧
      2 * sinPoly (7927612711793 / 20000000000000) *
          cosPoly (7927612711793 / 20000000000000) ≤
        712294069649 / 1000000000000) ∧
    (35679243439 / 50000000000 ≤
        2 * sinPoly (19865051203119 / 50000000000000) *
          cosPoly (19865051203119 / 50000000000000) ∧
      2 * sinPoly (19865051203119 / 50000000000000) *
          cosPoly (19865051203119 / 50000000000000) ≤
        713584868781 / 1000000000000) ∧
    (717442741007 / 1000000000000 ≤
        2 * sinPoly (20003109474029 / 50000000000000) *
          cosPoly (20003109474029 / 50000000000000) ∧
      2 * sinPoly (20003109474029 / 50000000000000) *
          cosPoly (20003109474029 / 50000000000000) ≤
        44840171313 / 62500000000) ∧
    (143574009011 / 200000000000 ≤
        2 * sinPoly (8007379712763 / 20000000000000) *
          cosPoly (8007379712763 / 20000000000000) ∧
      2 * sinPoly (8007379712763 / 20000000000000) *
          cosPoly (8007379712763 / 20000000000000) ≤
        5608359727 / 7812500000) ∧
    (719150334909 / 1000000000000 ≤
        2 * sinPoly (2508058588193 / 6250000000000) *
          cosPoly (2508058588193 / 6250000000000) ∧
      2 * sinPoly (2508058588193 / 6250000000000) *
          cosPoly (2508058588193 / 6250000000000) ≤
        71915033491 / 100000000000) ∧
    (720002507961 / 1000000000000 ≤
        2 * sinPoly (10047574160651 / 25000000000000) *
          cosPoly (10047574160651 / 25000000000000) ∧
      2 * sinPoly (10047574160651 / 25000000000000) *
          cosPoly (10047574160651 / 25000000000000) ≤
        360001253981 / 500000000000) ∧
    (360533099657 / 500000000000 ≤
        2 * sinPoly (20133497840999 / 50000000000000) *
          cosPoly (20133497840999 / 50000000000000) ∧
      2 * sinPoly (20133497840999 / 50000000000000) *
          cosPoly (20133497840999 / 50000000000000) ≤
        144213239863 / 200000000000) ∧
    (724247082951 / 1000000000000 ≤
        2 * sinPoly (40497092800181 / 100000000000000) *
          cosPoly (40497092800181 / 100000000000000) ∧
      2 * sinPoly (40497092800181 / 100000000000000) *
          cosPoly (40497092800181 / 100000000000000) ≤
        90530885369 / 125000000000) ∧
    (181484321741 / 250000000000 ≤
        2 * sinPoly (10154952815803 / 25000000000000) *
          cosPoly (10154952815803 / 25000000000000) ∧
      2 * sinPoly (10154952815803 / 25000000000000) *
          cosPoly (10154952815803 / 25000000000000) ≤
        145187457393 / 200000000000) ∧
    (363706314301 / 500000000000 ≤
        2 * sinPoly (10181797479591 / 25000000000000) *
          cosPoly (10181797479591 / 25000000000000) ∧
      2 * sinPoly (10181797479591 / 25000000000000) *
          cosPoly (10181797479591 / 25000000000000) ≤
        727412628603 / 1000000000000) ∧
    (22738222437 / 31250000000 ≤
        2 * sinPoly (40742529726243 / 100000000000000) *
          cosPoly (40742529726243 / 100000000000000) ∧
      2 * sinPoly (40742529726243 / 100000000000000) *
          cosPoly (40742529726243 / 100000000000000) ≤
        145524623597 / 200000000000) ∧
    (45529024403 / 62500000000 ≤
        2 * sinPoly (20401944478879 / 50000000000000) *
          cosPoly (20401944478879 / 50000000000000) ∧
      2 * sinPoly (20401944478879 / 50000000000000) *
          cosPoly (20401944478879 / 50000000000000) ≤
        728464390449 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_509_2048 :
    (175961310131 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (509 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (509 / 2048 : ℚ)) ≤ (28153809621 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 3903981105169 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 509 / 2048) (mid := 3903981105169 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_1_4 :
    (353553390593 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 4 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 4 : ℚ)) ≤ (707106781187 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 2454369260617 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 4) (mid := 2454369260617 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_515_2048 :
    (710353346857 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (515 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (515 / 2048 : ℚ)) ≤ (355176673429 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 7900001057611 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 515 / 2048) (mid := 7900001057611 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_129_512 :
    (142286439149 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (129 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (129 / 512 : ℚ)) ≤ (355716097873 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 791534086549 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 129 / 512) (mid := 791534086549 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_323_1280 :
    (44518379353 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (323 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (323 / 1280 : ℚ)) ≤ (712294069649 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 7927612711793 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 323 / 1280) (mid := 7927612711793 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_259_1024 :
    (35679243439 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (259 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (259 / 1024 : ℚ)) ≤ (713584868781 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 19865051203119 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 259 / 1024) (mid := 19865051203119 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_163_640 :
    (717442741007 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (163 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (163 / 640 : ℚ)) ≤ (44840171313 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 20003109474029 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 163 / 640) (mid := 20003109474029 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_261_1024 :
    (143574009011 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (261 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (261 / 1024 : ℚ)) ≤ (5608359727 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 8007379712763 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 261 / 1024) (mid := 8007379712763 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_327_1280 :
    (719150334909 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (327 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (327 / 1280 : ℚ)) ≤ (71915033491 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 2508058588193 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 327 / 1280) (mid := 2508058588193 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_131_512 :
    (720002507961 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (131 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (131 / 512 : ℚ)) ≤ (360001253981 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 10047574160651 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 131 / 512) (mid := 10047574160651 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_525_2048 :
    (360533099657 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (525 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (525 / 2048 : ℚ)) ≤ (144213239863 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 20133497840999 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 525 / 2048) (mid := 20133497840999 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_33_128 :
    (724247082951 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (33 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (33 / 128 : ℚ)) ≤ (90530885369 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 40497092800181 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 33 / 128) (mid := 40497092800181 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_331_1280 :
    (181484321741 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (331 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (331 / 1280 : ℚ)) ≤ (145187457393 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 10154952815803 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 331 / 1280) (mid := 10154952815803 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_531_2048 :
    (363706314301 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (531 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (531 / 2048 : ℚ)) ≤ (727412628603 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 10181797479591 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 531 / 2048) (mid := 10181797479591 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_83_320 :
    (22738222437 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 320 : ℚ)) ≤ (145524623597 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 40742529726243 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 320) (mid := 40742529726243 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_133_512 :
    (45529024403 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (133 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (133 / 512 : ℚ)) ≤ (728464390449 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_23
  refine sin_interval (mid := 20401944478879 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 133 / 512) (mid := 20401944478879 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
