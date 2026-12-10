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
theorem sinCenters_36 :
    (162011802759 / 250000000000 ≤
        2 * sinPoly (8812719626403 / 25000000000000) *
          cosPoly (8812719626403 / 25000000000000) ∧
      2 * sinPoly (8812719626403 / 25000000000000) *
          cosPoly (8812719626403 / 25000000000000) ≤
        648047211037 / 1000000000000) ∧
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
        65665054573 / 100000000000) ∧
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
    (658268719069 / 1000000000000 ≤
        2 * sinPoly (17962915026141 / 50000000000000) *
          cosPoly (17962915026141 / 50000000000000) ∧
      2 * sinPoly (17962915026141 / 50000000000000) *
          cosPoly (17962915026141 / 50000000000000) ≤
        65826871907 / 100000000000) ∧
    (329365248503 / 500000000000 ≤
        2 * sinPoly (35956509668039 / 100000000000000) *
          cosPoly (35956509668039 / 100000000000000) ∧
      2 * sinPoly (35956509668039 / 100000000000000) *
          cosPoly (35956509668039 / 100000000000000) ≤
        658730497007 / 1000000000000) ∧
    (659192026933 / 1000000000000 ≤
        2 * sinPoly (35987189283797 / 100000000000000) *
          cosPoly (35987189283797 / 100000000000000) ∧
      2 * sinPoly (35987189283797 / 100000000000000) *
          cosPoly (35987189283797 / 100000000000000) ≤
        329596013467 / 500000000000) ∧
    (329826654339 / 500000000000 ≤
        2 * sinPoly (7203573779911 / 20000000000000) *
          cosPoly (7203573779911 / 20000000000000) ∧
      2 * sinPoly (7203573779911 / 20000000000000) *
          cosPoly (7203573779911 / 20000000000000) ≤
        659653308679 / 1000000000000) ∧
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
    (330747975179 / 500000000000 ≤
        2 * sinPoly (18070293681293 / 50000000000000) *
          cosPoly (18070293681293 / 50000000000000) ∧
      2 * sinPoly (18070293681293 / 50000000000000) *
          cosPoly (18070293681293 / 50000000000000) ≤
        661495950359 / 1000000000000) ∧
    (66241577759 / 100000000000 ≤
        2 * sinPoly (36201946594101 / 100000000000000) *
          cosPoly (36201946594101 / 100000000000000) ∧
      2 * sinPoly (36201946594101 / 100000000000000) *
          cosPoly (36201946594101 / 100000000000000) ≤
        662415777591 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_1149_5120 :
    (162011802759 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1149 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1149 / 5120 : ℚ)) ≤ (648047211037 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 8812719626403 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1149 / 5120) (mid := 8812719626403 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_115_512 :
    (324257200511 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (115 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (115 / 512 : ℚ)) ≤ (648514401023 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 3528155812137 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 115 / 512) (mid := 3528155812137 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_461_2048 :
    (64968130739 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (461 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (461 / 2048 : ℚ)) ≤ (649681307391 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 8839564290191 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 461 / 2048) (mid := 8839564290191 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_29_128 :
    (653172842953 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 128 : ℚ)) ≤ (326586421477 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 35588354278947 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 128) (mid := 35588354278947 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_291_1280 :
    (5117416749 / 7812500000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (291 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (291 / 1280 : ℚ)) ≤ (655029343873 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 17855536370989 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 291 / 1280) (mid := 17855536370989 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_467_2048 :
    (656650545729 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (467 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (467 / 2048 : ℚ)) ≤ (65665054573 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 3581845139713 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 467 / 2048) (mid := 3581845139713 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_73_320 :
    (656881898943 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (73 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (73 / 320 : ℚ)) ≤ (10263779671 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 35833791205009 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 73 / 320) (mid := 35833791205009 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_117_512 :
    (657806693297 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 512 : ℚ)) ≤ (328903346649 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 8973787609131 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 512) (mid := 8973787609131 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1171_5120 :
    (658268719069 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1171 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1171 / 5120 : ℚ)) ≤ (65826871907 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 17962915026141 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1171 / 5120) (mid := 17962915026141 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_293_1280 :
    (329365248503 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (293 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (293 / 1280 : ℚ)) ≤ (658730497007 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 35956509668039 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 293 / 1280) (mid := 35956509668039 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1173_5120 :
    (659192026933 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1173 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1173 / 5120 : ℚ)) ≤ (329596013467 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 35987189283797 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1173 / 5120) (mid := 35987189283797 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_587_2560 :
    (329826654339 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (587 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (587 / 2560 : ℚ)) ≤ (659653308679 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 7203573779911 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 587 / 2560) (mid := 7203573779911 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_235_1024 :
    (660114342067 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (235 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (235 / 1024 : ℚ)) ≤ (165028585517 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 36048548515313 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 235 / 1024) (mid := 36048548515313 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_147_640 :
    (26423005077 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 640 : ℚ)) ≤ (330287563463 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 3607922813107 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 640) (mid := 3607922813107 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_589_2560 :
    (330747975179 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (589 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (589 / 2560 : ℚ)) ≤ (661495950359 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 18070293681293 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 589 / 2560) (mid := 18070293681293 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_59_256 :
    (66241577759 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (59 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (59 / 256 : ℚ)) ≤ (662415777591 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_36
  refine sin_interval (mid := 36201946594101 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 59 / 256) (mid := 36201946594101 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_37 :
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
    (332584634117 / 500000000000 ≤
        2 * sinPoly (36386024288647 / 100000000000000) *
          cosPoly (36386024288647 / 100000000000000) ∧
      2 * sinPoly (36386024288647 / 100000000000000) *
          cosPoly (36386024288647 / 100000000000000) ≤
        133033853647 / 200000000000) ∧
    (83203413479 / 125000000000 ≤
        2 * sinPoly (7283340780881 / 20000000000000) *
          cosPoly (7283340780881 / 20000000000000) ∧
      2 * sinPoly (7283340780881 / 20000000000000) *
          cosPoly (7283340780881 / 20000000000000) ≤
        665627307833 / 1000000000000) ∧
    (26643403873 / 40000000000 ≤
        2 * sinPoly (36447383520163 / 100000000000000) *
          cosPoly (36447383520163 / 100000000000000) ∧
      2 * sinPoly (36447383520163 / 100000000000000) *
          cosPoly (36447383520163 / 100000000000000) ≤
        333042548413 / 500000000000) ∧
    (666542635039 / 1000000000000 ≤
        2 * sinPoly (36478063135921 / 100000000000000) *
          cosPoly (36478063135921 / 100000000000000) ∧
      2 * sinPoly (36478063135921 / 100000000000000) *
          cosPoly (36478063135921 / 100000000000000) ≤
        4165891469 / 6250000000) ∧
    (666999922303 / 1000000000000 ≤
        2 * sinPoly (18254371375839 / 50000000000000) *
          cosPoly (18254371375839 / 50000000000000) ∧
      2 * sinPoly (18254371375839 / 50000000000000) *
          cosPoly (18254371375839 / 50000000000000) ≤
        5210936893 / 7812500000) ∧
    (166978435823 / 250000000000 ≤
        2 * sinPoly (18285050991597 / 50000000000000) *
          cosPoly (18285050991597 / 50000000000000) ∧
      2 * sinPoly (18285050991597 / 50000000000000) *
          cosPoly (18285050991597 / 50000000000000) ≤
        667913743293 / 1000000000000) ∧
    (334071020713 / 500000000000 ≤
        2 * sinPoly (36585441791073 / 100000000000000) *
          cosPoly (36585441791073 / 100000000000000) ∧
      2 * sinPoly (36585441791073 / 100000000000000) *
          cosPoly (36585441791073 / 100000000000000) ≤
        668142041427 / 1000000000000) ∧
    (671558954847 / 1000000000000 ≤
        2 * sinPoly (7363107781851 / 20000000000000) *
          cosPoly (7363107781851 / 20000000000000) ∧
      2 * sinPoly (7363107781851 / 20000000000000) *
          cosPoly (7363107781851 / 20000000000000) ≤
        20986217339 / 31250000000) ∧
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
    (338272340629 / 500000000000 ≤
        2 * sinPoly (3715301468259 / 10000000000000) *
          cosPoly (3715301468259 / 10000000000000) ∧
      2 * sinPoly (3715301468259 / 10000000000000) *
          cosPoly (3715301468259 / 10000000000000) ≤
        676544681259 / 1000000000000) ∧
    (27079856169 / 40000000000 ≤
        2 * sinPoly (9295923574587 / 25000000000000) *
          cosPoly (9295923574587 / 25000000000000) ∧
      2 * sinPoly (9295923574587 / 25000000000000) *
          cosPoly (9295923574587 / 25000000000000) ≤
        338498202113 / 500000000000) ∧
    (338723936153 / 500000000000 ≤
        2 * sinPoly (18607186957053 / 50000000000000) *
          cosPoly (18607186957053 / 50000000000000) ∧
      2 * sinPoly (18607186957053 / 50000000000000) *
          cosPoly (18607186957053 / 50000000000000) ≤
        677447872307 / 1000000000000) ∧
    (677899085331 / 1000000000000 ≤
        2 * sinPoly (37245053529863 / 100000000000000) *
          cosPoly (37245053529863 / 100000000000000) ∧
      2 * sinPoly (37245053529863 / 100000000000000) *
          cosPoly (37245053529863 / 100000000000000) ≤
        169474771333 / 250000000000) :=
  by
  decide +kernel

theorem sinIv_37_160 :
    (664252437911 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 160 : ℚ)) ≤ (83031554739 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 9081166264283 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 160) (mid := 9081166264283 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_237_1024 :
    (664710978203 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (237 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (237 / 1024 : ℚ)) ≤ (166177744551 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 3635534467289 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 237 / 1024) (mid := 3635534467289 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_593_2560 :
    (332584634117 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (593 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (593 / 2560 : ℚ)) ≤ (133033853647 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 36386024288647 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 593 / 2560) (mid := 36386024288647 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_1187_5120 :
    (83203413479 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1187 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1187 / 5120 : ℚ)) ≤ (665627307833 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 7283340780881 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1187 / 5120) (mid := 7283340780881 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_297_1280 :
    (26643403873 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (297 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (297 / 1280 : ℚ)) ≤ (333042548413 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 36447383520163 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 297 / 1280) (mid := 36447383520163 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_1189_5120 :
    (666542635039 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1189 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1189 / 5120 : ℚ)) ≤ (4165891469 / 6250000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 36478063135921 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1189 / 5120) (mid := 36478063135921 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_119_512 :
    (666999922303 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (119 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (119 / 512 : ℚ)) ≤ (5210936893 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 18254371375839 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 119 / 512) (mid := 18254371375839 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_149_640 :
    (166978435823 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (149 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (149 / 640 : ℚ)) ≤ (667913743293 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 18285050991597 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 149 / 640) (mid := 18285050991597 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_477_2048 :
    (334071020713 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (477 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (477 / 2048 : ℚ)) ≤ (668142041427 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 36585441791073 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 477 / 2048) (mid := 36585441791073 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_15_64 :
    (671558954847 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (15 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (15 / 64 : ℚ)) ≤ (20986217339 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 7363107781851 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 15 / 64) (mid := 7363107781851 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_483_2048 :
    (337480823051 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (483 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (483 / 2048 : ℚ)) ≤ (674961646103 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 18522818013719 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 483 / 2048) (mid := 18522818013719 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_121_512 :
    (27043708143 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (121 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (121 / 512 : ℚ)) ≤ (84511587947 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 37122335066833 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 121 / 512) (mid := 37122335066833 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1211_5120 :
    (338272340629 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1211 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1211 / 5120 : ℚ)) ≤ (676544681259 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 3715301468259 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1211 / 5120) (mid := 3715301468259 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_303_1280 :
    (27079856169 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (303 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (303 / 1280 : ℚ)) ≤ (338498202113 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 9295923574587 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 303 / 1280) (mid := 9295923574587 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1213_5120 :
    (338723936153 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1213 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1213 / 5120 : ℚ)) ≤ (677447872307 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 18607186957053 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1213 / 5120) (mid := 18607186957053 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_607_2560 :
    (677899085331 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (607 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (607 / 2560 : ℚ)) ≤ (169474771333 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_37
  refine sin_interval (mid := 37245053529863 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 607 / 2560) (mid := 37245053529863 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_38 :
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
        170150249449 / 250000000000) ∧
    (85187448393 / 125000000000 ≤
        2 * sinPoly (1499619618237 / 4000000000000) *
          cosPoly (1499619618237 / 4000000000000) ∧
      2 * sinPoly (1499619618237 / 4000000000000) *
          cosPoly (1499619618237 / 4000000000000) ≤
        136299917429 / 200000000000) ∧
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
    (683293685513 / 1000000000000 ≤
        2 * sinPoly (9403302229739 / 25000000000000) *
          cosPoly (9403302229739 / 25000000000000) ∧
      2 * sinPoly (9403302229739 / 25000000000000) *
          cosPoly (9403302229739 / 25000000000000) ≤
        341646842757 / 500000000000) ∧
    (136748313477 / 200000000000 ≤
        2 * sinPoly (18821944267357 / 50000000000000) *
          cosPoly (18821944267357 / 50000000000000) ∧
      2 * sinPoly (18821944267357 / 50000000000000) *
          cosPoly (18821944267357 / 50000000000000) ≤
        341870783693 / 500000000000) ∧
    (684189191831 / 1000000000000 ≤
        2 * sinPoly (37674568150471 / 100000000000000) *
          cosPoly (37674568150471 / 100000000000000) ∧
      2 * sinPoly (37674568150471 / 100000000000000) *
          cosPoly (37674568150471 / 100000000000000) ≤
        85523648979 / 125000000000) ∧
    (684636558683 / 1000000000000 ≤
        2 * sinPoly (37705247766229 / 100000000000000) *
          cosPoly (37705247766229 / 100000000000000) ∧
      2 * sinPoly (37705247766229 / 100000000000000) *
          cosPoly (37705247766229 / 100000000000000) ≤
        171159139671 / 250000000000) ∧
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
        69397146089 / 100000000000) :=
  by
  decide +kernel

theorem sinIv_243_1024 :
    (678350043129 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (243 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (243 / 1024 : ℚ)) ≤ (67835004313 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 37275733145621 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 243 / 1024) (mid := 37275733145621 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_61_256 :
    (136120199559 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (61 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (61 / 256 : ℚ)) ≤ (170150249449 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 3742913122441 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 61 / 256) (mid := 3742913122441 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_611_2560 :
    (85187448393 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (611 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (611 / 2560 : ℚ)) ≤ (136299917429 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 1499619618237 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 611 / 2560) (mid := 1499619618237 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_153_640 :
    (85299643771 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (153 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (153 / 640 : ℚ)) ≤ (682397150169 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 469398121093 / 1250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 153 / 640) (mid := 469398121093 / 1250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_245_1024 :
    (136569109277 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (245 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (245 / 1024 : ℚ)) ≤ (341422773193 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 18791264651599 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 245 / 1024) (mid := 18791264651599 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_613_2560 :
    (683293685513 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (613 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (613 / 2560 : ℚ)) ≤ (341646842757 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 9403302229739 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 613 / 2560) (mid := 9403302229739 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_1227_5120 :
    (136748313477 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1227 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1227 / 5120 : ℚ)) ≤ (341870783693 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 18821944267357 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1227 / 5120) (mid := 18821944267357 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_307_1280 :
    (684189191831 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (307 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (307 / 1280 : ℚ)) ≤ (85523648979 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 37674568150471 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 307 / 1280) (mid := 37674568150471 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_1229_5120 :
    (684636558683 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1229 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1229 / 5120 : ℚ)) ≤ (171159139671 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 37705247766229 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1229 / 5120) (mid := 37705247766229 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_123_512 :
    (171270916943 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 512 : ℚ)) ≤ (685083667773 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 37735927381987 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 123 / 512) (mid := 37735927381987 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_77_320 :
    (68597711199 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 320 : ℚ)) ≤ (685977111991 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 18898643306751 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 320) (mid := 18898643306751 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_493_2048 :
    (1072187987 / 1562500000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (493 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (493 / 2048 : ℚ)) ≤ (686200311681 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 37812626421381 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 493 / 2048) (mid := 37812626421381 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_309_1280 :
    (687760899873 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (309 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (309 / 1280 : ℚ)) ≤ (343880449937 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 37920005076533 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 309 / 1280) (mid := 37920005076533 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_31_128 :
    (689540544737 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (31 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (31 / 128 : ℚ)) ≤ (344770272369 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 9510680884891 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 31 / 128) (mid := 9510680884891 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_499_2048 :
    (692866174817 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (499 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (499 / 2048 : ℚ)) ≤ (346433087409 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 38272820657747 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 499 / 2048) (mid := 38272820657747 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_125_512 :
    (693971460889 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (125 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (125 / 512 : ℚ)) ≤ (69397146089 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_38
  refine sin_interval (mid := 38349519697141 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 125 / 512) (mid := 38349519697141 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_39 :
    (694413118229 / 1000000000000 ≤
        2 * sinPoly (38380199312899 / 100000000000000) *
          cosPoly (38380199312899 / 100000000000000) ∧
      2 * sinPoly (38380199312899 / 100000000000000) *
          cosPoly (38380199312899 / 100000000000000) ≤
        69441311823 / 100000000000) ∧
    (5558836113 / 8000000000 ≤
        2 * sinPoly (2400679933041 / 6250000000000) *
          cosPoly (2400679933041 / 6250000000000) ∧
      2 * sinPoly (2400679933041 / 6250000000000) *
          cosPoly (2400679933041 / 6250000000000) ≤
        347427257063 / 500000000000) ∧
    (695295648411 / 1000000000000 ≤
        2 * sinPoly (19220779272207 / 50000000000000) *
          cosPoly (19220779272207 / 50000000000000) ∧
      2 * sinPoly (19220779272207 / 50000000000000) *
          cosPoly (19220779272207 / 50000000000000) ≤
        173823912103 / 250000000000) ∧
    (347868260461 / 500000000000 ≤
        2 * sinPoly (9618059540043 / 25000000000000) *
          cosPoly (9618059540043 / 25000000000000) ∧
      2 * sinPoly (9618059540043 / 25000000000000) *
          cosPoly (9618059540043 / 25000000000000) ≤
        695736520923 / 1000000000000) ∧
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
    (69749738989 / 100000000000 ≤
        2 * sinPoly (38594956623203 / 100000000000000) *
          cosPoly (38594956623203 / 100000000000000) ∧
      2 * sinPoly (38594956623203 / 100000000000000) *
          cosPoly (38594956623203 / 100000000000000) ≤
        697497389891 / 1000000000000) ∧
    (10912128897 / 15625000000 ≤
        2 * sinPoly (19328157927359 / 50000000000000) *
          cosPoly (19328157927359 / 50000000000000) ∧
      2 * sinPoly (19328157927359 / 50000000000000) *
          cosPoly (19328157927359 / 50000000000000) ≤
        698376249409 / 1000000000000) ∧
    (700568793943 / 1000000000000 ≤
        2 * sinPoly (38809713933507 / 100000000000000) *
          cosPoly (38809713933507 / 100000000000000) ∧
      2 * sinPoly (38809713933507 / 100000000000000) *
          cosPoly (38809713933507 / 100000000000000) ≤
        87571099243 / 125000000000) ∧
    (350503256113 / 500000000000 ≤
        2 * sinPoly (2427524596829 / 6250000000000) *
          cosPoly (2427524596829 / 6250000000000) ∧
      2 * sinPoly (2427524596829 / 6250000000000) *
          cosPoly (2427524596829 / 6250000000000) ≤
        701006512227 / 1000000000000) ∧
    (87680495823 / 125000000000 ≤
        2 * sinPoly (19435536582511 / 50000000000000) *
          cosPoly (19435536582511 / 50000000000000) ∧
      2 * sinPoly (19435536582511 / 50000000000000) *
          cosPoly (19435536582511 / 50000000000000) ≤
        140288793317 / 200000000000) ∧
    (175470289213 / 250000000000 ≤
        2 * sinPoly (1945087639039 / 5000000000000) *
          cosPoly (1945087639039 / 5000000000000) ∧
      2 * sinPoly (1945087639039 / 5000000000000) *
          cosPoly (1945087639039 / 5000000000000) ≤
        701881156853 / 1000000000000) ∧
    (43894880179 / 62500000000 ≤
        2 * sinPoly (19466216198269 / 50000000000000) *
          cosPoly (19466216198269 / 50000000000000) ∧
      2 * sinPoly (19466216198269 / 50000000000000) *
          cosPoly (19466216198269 / 50000000000000) ≤
        140463616573 / 200000000000) ∧
    (702754744457 / 1000000000000 ≤
        2 * sinPoly (7792622402459 / 20000000000000) *
          cosPoly (7792622402459 / 20000000000000) ∧
      2 * sinPoly (7792622402459 / 20000000000000) *
          cosPoly (7792622402459 / 20000000000000) ≤
        351377372229 / 500000000000) ∧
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
        707106781187 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_1251_5120 :
    (694413118229 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1251 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1251 / 5120 : ℚ)) ≤ (69441311823 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 38380199312899 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1251 / 5120) (mid := 38380199312899 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_313_1280 :
    (5558836113 / 8000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (313 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (313 / 1280 : ℚ)) ≤ (347427257063 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 2400679933041 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 313 / 1280) (mid := 2400679933041 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_1253_5120 :
    (695295648411 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1253 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1253 / 5120 : ℚ)) ≤ (173823912103 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 19220779272207 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1253 / 5120) (mid := 19220779272207 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_627_2560 :
    (347868260461 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (627 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (627 / 2560 : ℚ)) ≤ (695736520923 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 9618059540043 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 627 / 2560) (mid := 9618059540043 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_251_1024 :
    (696177131491 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (251 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (251 / 1024 : ℚ)) ≤ (174044282873 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 3850291777593 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 251 / 1024) (mid := 3850291777593 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_157_640 :
    (43538592497 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 640 : ℚ)) ≤ (696617479953 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 38533597391687 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 640) (mid := 38533597391687 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_629_2560 :
    (69749738989 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (629 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (629 / 2560 : ℚ)) ≤ (697497389891 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 38594956623203 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 629 / 2560) (mid := 38594956623203 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_63_256 :
    (10912128897 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 256 : ℚ)) ≤ (698376249409 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 19328157927359 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 256) (mid := 19328157927359 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_253_1024 :
    (700568793943 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 1024 : ℚ)) ≤ (87571099243 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 38809713933507 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 1024) (mid := 38809713933507 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_633_2560 :
    (350503256113 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (633 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (633 / 2560 : ℚ)) ≤ (701006512227 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 2427524596829 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 633 / 2560) (mid := 2427524596829 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1267_5120 :
    (87680495823 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1267 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1267 / 5120 : ℚ)) ≤ (140288793317 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 19435536582511 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1267 / 5120) (mid := 19435536582511 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_317_1280 :
    (175470289213 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (317 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (317 / 1280 : ℚ)) ≤ (701881156853 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 1945087639039 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 317 / 1280) (mid := 1945087639039 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1269_5120 :
    (43894880179 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1269 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (1269 / 5120 : ℚ)) ≤ (140463616573 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 19466216198269 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1269 / 5120) (mid := 19466216198269 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_127_512 :
    (702754744457 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (127 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (127 / 512 : ℚ)) ≤ (351377372229 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 7792622402459 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 127 / 512) (mid := 7792622402459 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_509_2048 :
    (175961310131 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (509 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (509 / 2048 : ℚ)) ≤ (28153809621 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 3903981105169 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 509 / 2048) (mid := 3903981105169 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1_4 :
    (353553390593 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1 / 4 : ℚ)) ∧
      Real.sin (Real.pi * (1 / 4 : ℚ)) ≤ (707106781187 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_39
  refine sin_interval (mid := 2454369260617 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1 / 4) (mid := 2454369260617 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
