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
    (996820299291 / 1000000000000 ≤
        2 * sinPoly (37275733145621 / 50000000000000) *
          cosPoly (37275733145621 / 50000000000000) ∧
      2 * sinPoly (37275733145621 / 50000000000000) *
          cosPoly (37275733145621 / 50000000000000) ≤
        249205074823 / 250000000000) ∧
    (249235339441 / 250000000000 ≤
        2 * sinPoly (18657041332659 / 25000000000000) *
          cosPoly (18657041332659 / 25000000000000) ∧
      2 * sinPoly (18657041332659 / 25000000000000) *
          cosPoly (18657041332659 / 25000000000000) ≤
        199388271553 / 200000000000) ∧
    (498645228339 / 500000000000 ≤
        2 * sinPoly (74858262448819 / 100000000000000) *
          cosPoly (74858262448819 / 100000000000000) ∧
      2 * sinPoly (74858262448819 / 100000000000000) *
          cosPoly (74858262448819 / 100000000000000) ≤
        997290456679 / 1000000000000) ∧
    (997468007299 / 1000000000000 ≤
        2 * sinPoly (1499619618237 / 2000000000000) *
          cosPoly (1499619618237 / 2000000000000) ∧
      2 * sinPoly (1499619618237 / 2000000000000) *
          cosPoly (1499619618237 / 2000000000000) ≤
        9974680073 / 10000000000) ∧
    (498809217569 / 500000000000 ≤
        2 * sinPoly (37544179783501 / 50000000000000) *
          cosPoly (37544179783501 / 50000000000000) ∧
      2 * sinPoly (37544179783501 / 50000000000000) *
          cosPoly (37544179783501 / 50000000000000) ≤
        997618435139 / 1000000000000) ∧
    (997639549247 / 1000000000000 ≤
        2 * sinPoly (75103699374881 / 100000000000000) *
          cosPoly (75103699374881 / 100000000000000) ∧
      2 * sinPoly (75103699374881 / 100000000000000) *
          cosPoly (75103699374881 / 100000000000000) ≤
        15588117957 / 15625000000) ∧
    (249430766661 / 250000000000 ≤
        2 * sinPoly (18791264651599 / 25000000000000) *
          cosPoly (18791264651599 / 25000000000000) ∧
      2 * sinPoly (18791264651599 / 25000000000000) *
          cosPoly (18791264651599 / 25000000000000) ≤
        199544613329 / 200000000000) ∧
    (62362817593 / 62500000000 ≤
        2 * sinPoly (9403302229739 / 12500000000000) *
          cosPoly (9403302229739 / 12500000000000) ∧
      2 * sinPoly (9403302229739 / 12500000000000) *
          cosPoly (9403302229739 / 12500000000000) ≤
        997805081489 / 1000000000000) ∧
    (498962643099 / 500000000000 ≤
        2 * sinPoly (15063691337037 / 20000000000000) *
          cosPoly (15063691337037 / 20000000000000) ∧
      2 * sinPoly (15063691337037 / 20000000000000) *
          cosPoly (15063691337037 / 20000000000000) ≤
        997925286199 / 1000000000000) ∧
    (498982301513 / 500000000000 ≤
        2 * sinPoly (75349136300943 / 100000000000000) *
          cosPoly (75349136300943 / 100000000000000) ∧
      2 * sinPoly (75349136300943 / 100000000000000) *
          cosPoly (75349136300943 / 100000000000000) ≤
        997964603027 / 1000000000000) ∧
    (9981181129 / 10000000000 ≤
        2 * sinPoly (37735927381987 / 50000000000000) *
          cosPoly (37735927381987 / 50000000000000) ∧
      2 * sinPoly (37735927381987 / 50000000000000) *
          cosPoly (37735927381987 / 50000000000000) ≤
        998118112901 / 1000000000000) ∧
    (124783201273 / 125000000000 ≤
        2 * sinPoly (18898643306751 / 25000000000000) *
          cosPoly (18898643306751 / 25000000000000) ∧
      2 * sinPoly (18898643306751 / 25000000000000) *
          cosPoly (18898643306751 / 25000000000000) ≤
        199653122037 / 200000000000) ∧
    (998301544933 / 1000000000000 ≤
        2 * sinPoly (37812626421381 / 50000000000000) *
          cosPoly (37812626421381 / 50000000000000) ∧
      2 * sinPoly (37812626421381 / 50000000000000) *
          cosPoly (37812626421381 / 50000000000000) ≤
        499150772467 / 500000000000) ∧
    (998407093991 / 1000000000000 ≤
        2 * sinPoly (15143458338007 / 20000000000000) *
          cosPoly (15143458338007 / 20000000000000) ∧
      2 * sinPoly (15143458338007 / 20000000000000) *
          cosPoly (15143458338007 / 20000000000000) ≤
        124800886749 / 125000000000) ∧
    (998475580573 / 1000000000000 ≤
        2 * sinPoly (75778650921551 / 100000000000000) *
          cosPoly (75778650921551 / 100000000000000) ∧
      2 * sinPoly (75778650921551 / 100000000000000) *
          cosPoly (75778650921551 / 100000000000000) ≤
        499237790287 / 500000000000) ∧
    (998559074229 / 1000000000000 ≤
        2 * sinPoly (15171069992189 / 20000000000000) *
          cosPoly (15171069992189 / 20000000000000) ∧
      2 * sinPoly (15171069992189 / 20000000000000) *
          cosPoly (15171069992189 / 20000000000000) ≤
        99855907423 / 100000000000) :=
  by
  decide +kernel

theorem sinIv_243_512 :
    (996820299291 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (243 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (243 / 512 : ℚ)) ≤ (249205074823 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 37275733145621 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 243 / 512) (mid := 37275733145621 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_973_2048 :
    (249235339441 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (973 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (973 / 2048 : ℚ)) ≤ (199388271553 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 18657041332659 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 973 / 2048) (mid := 18657041332659 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_61_128 :
    (498645228339 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (61 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (61 / 128 : ℚ)) ≤ (997290456679 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 74858262448819 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 61 / 128) (mid := 74858262448819 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_611_1280 :
    (997468007299 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (611 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (611 / 1280 : ℚ)) ≤ (9974680073 / 10000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 1499619618237 / 2000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 611 / 1280) (mid := 1499619618237 / 2000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_979_2048 :
    (498809217569 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (979 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (979 / 2048 : ℚ)) ≤ (997618435139 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 37544179783501 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 979 / 2048) (mid := 37544179783501 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_153_320 :
    (997639549247 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (153 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (153 / 320 : ℚ)) ≤ (15588117957 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 75103699374881 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 153 / 320) (mid := 75103699374881 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_245_512 :
    (249430766661 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (245 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (245 / 512 : ℚ)) ≤ (199544613329 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 18791264651599 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 245 / 512) (mid := 18791264651599 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_613_1280 :
    (62362817593 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (613 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (613 / 1280 : ℚ)) ≤ (997805081489 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 9403302229739 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 613 / 1280) (mid := 9403302229739 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_491_1024 :
    (498962643099 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (491 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (491 / 1024 : ℚ)) ≤ (997925286199 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 15063691337037 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 491 / 1024) (mid := 15063691337037 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_307_640 :
    (498982301513 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (307 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (307 / 640 : ℚ)) ≤ (997964603027 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 75349136300943 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 307 / 640) (mid := 75349136300943 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_123_256 :
    (9981181129 / 10000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 256 : ℚ)) ≤ (998118112901 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 37735927381987 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 123 / 256) (mid := 37735927381987 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_77_160 :
    (124783201273 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 160 : ℚ)) ≤ (199653122037 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 18898643306751 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 160) (mid := 18898643306751 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_493_1024 :
    (998301544933 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (493 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (493 / 1024 : ℚ)) ≤ (499150772467 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 37812626421381 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 493 / 1024) (mid := 37812626421381 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_617_1280 :
    (998407093991 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (617 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (617 / 1280 : ℚ)) ≤ (124800886749 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 15143458338007 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 617 / 1280) (mid := 15143458338007 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_247_512 :
    (998475580573 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (247 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (247 / 512 : ℚ)) ≤ (499237790287 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 75778650921551 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 247 / 512) (mid := 75778650921551 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_989_2048 :
    (998559074229 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (989 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (989 / 2048 : ℚ)) ≤ (99855907423 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_44
  refine sin_interval (mid := 15171069992189 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 989 / 2048) (mid := 15171069992189 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_45 :
    (499505342927 / 500000000000 ≤
        2 * sinPoly (76315544197311 / 100000000000000) *
          cosPoly (76315544197311 / 100000000000000) ∧
      2 * sinPoly (76315544197311 / 100000000000000) *
          cosPoly (76315544197311 / 100000000000000) ≤
        199802137171 / 200000000000) ∧
    (124884715969 / 125000000000 ≤
        2 * sinPoly (15278448647341 / 20000000000000) *
          cosPoly (15278448647341 / 20000000000000) ∧
      2 * sinPoly (15278448647341 / 20000000000000) *
          cosPoly (15278448647341 / 20000000000000) ≤
        999077727753 / 1000000000000) ∧
    (999129668611 / 1000000000000 ≤
        2 * sinPoly (3822680123411 / 5000000000000) *
          cosPoly (3822680123411 / 5000000000000) ∧
      2 * sinPoly (3822680123411 / 5000000000000) *
          cosPoly (3822680123411 / 5000000000000) ≤
        249782417153 / 250000000000) ∧
    (499602379309 / 500000000000 ≤
        2 * sinPoly (76545641315493 / 100000000000000) *
          cosPoly (76545641315493 / 100000000000000) ∧
      2 * sinPoly (76545641315493 / 100000000000000) *
          cosPoly (76545641315493 / 100000000000000) ≤
        999204758619 / 1000000000000) ∧
    (249830596147 / 250000000000 ≤
        2 * sinPoly (38349519697141 / 50000000000000) *
          cosPoly (38349519697141 / 50000000000000) ∧
      2 * sinPoly (38349519697141 / 50000000000000) *
          cosPoly (38349519697141 / 50000000000000) ≤
        999322384589 / 1000000000000) ∧
    (249852428273 / 250000000000 ≤
        2 * sinPoly (76821757857313 / 100000000000000) *
          cosPoly (76821757857313 / 100000000000000) ∧
      2 * sinPoly (76821757857313 / 100000000000000) *
          cosPoly (76821757857313 / 100000000000000) ≤
        999409713093 / 1000000000000) ∧
    (199886120911 / 200000000000 ≤
        2 * sinPoly (76852437473071 / 100000000000000) *
          cosPoly (76852437473071 / 100000000000000) ∧
      2 * sinPoly (76852437473071 / 100000000000000) *
          cosPoly (76852437473071 / 100000000000000) ≤
        249857651139 / 250000000000) ∧
    (499745510613 / 500000000000 ≤
        2 * sinPoly (9618059540043 / 12500000000000) *
          cosPoly (9618059540043 / 12500000000000) ∧
      2 * sinPoly (9618059540043 / 12500000000000) *
          cosPoly (9618059540043 / 12500000000000) ≤
        999491021227 / 1000000000000) ∧
    (999529417501 / 1000000000000 ≤
        2 * sinPoly (77005835551859 / 100000000000000) *
          cosPoly (77005835551859 / 100000000000000) ∧
      2 * sinPoly (77005835551859 / 100000000000000) *
          cosPoly (77005835551859 / 100000000000000) ≤
        499764708751 / 500000000000) ∧
    (499783154251 / 500000000000 ≤
        2 * sinPoly (616537558267 / 800000000000) *
          cosPoly (616537558267 / 800000000000) ∧
      2 * sinPoly (616537558267 / 800000000000) *
          cosPoly (616537558267 / 800000000000) ≤
        999566308503 / 1000000000000) ∧
    (499787648023 / 500000000000 ≤
        2 * sinPoly (77082534591253 / 100000000000000) *
          cosPoly (77082534591253 / 100000000000000) ∧
      2 * sinPoly (77082534591253 / 100000000000000) *
          cosPoly (77082534591253 / 100000000000000) ≤
        999575296047 / 1000000000000) ∧
    (15619305851 / 15625000000 ≤
        2 * sinPoly (15437982649281 / 20000000000000) *
          cosPoly (15437982649281 / 20000000000000) ∧
      2 * sinPoly (15437982649281 / 20000000000000) *
          cosPoly (15437982649281 / 20000000000000) ≤
        199927114893 / 200000000000) ∧
    (124962352337 / 125000000000 ≤
        2 * sinPoly (19328157927359 / 25000000000000) *
          cosPoly (19328157927359 / 25000000000000) ∧
      2 * sinPoly (19328157927359 / 25000000000000) *
          cosPoly (19328157927359 / 25000000000000) ≤
        999698818697 / 1000000000000) ∧
    (999801169887 / 1000000000000 ≤
        2 * sinPoly (77542728827619 / 100000000000000) *
          cosPoly (77542728827619 / 100000000000000) ∧
      2 * sinPoly (77542728827619 / 100000000000000) *
          cosPoly (77542728827619 / 100000000000000) ≤
        31243786559 / 31250000000) ∧
    (199966116359 / 200000000000 ≤
        2 * sinPoly (77619427867013 / 100000000000000) *
          cosPoly (77619427867013 / 100000000000000) ∧
      2 * sinPoly (77619427867013 / 100000000000000) *
          cosPoly (77619427867013 / 100000000000000) ≤
        249957645449 / 250000000000) ∧
    (499926208691 / 500000000000 ≤
        2 * sinPoly (77680787098529 / 100000000000000) *
          cosPoly (77680787098529 / 100000000000000) ∧
      2 * sinPoly (77680787098529 / 100000000000000) *
          cosPoly (77680787098529 / 100000000000000) ≤
        999852417383 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_995_2048 :
    (499505342927 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (995 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (995 / 2048 : ℚ)) ≤ (199802137171 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 76315544197311 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 995 / 2048) (mid := 76315544197311 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_249_512 :
    (124884715969 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (249 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (249 / 512 : ℚ)) ≤ (999077727753 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 15278448647341 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 249 / 512) (mid := 15278448647341 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_623_1280 :
    (999129668611 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (623 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (623 / 1280 : ℚ)) ≤ (249782417153 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 3822680123411 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 623 / 1280) (mid := 3822680123411 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_499_1024 :
    (499602379309 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (499 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (499 / 1024 : ℚ)) ≤ (999204758619 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 76545641315493 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 499 / 1024) (mid := 76545641315493 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_125_256 :
    (249830596147 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (125 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (125 / 256 : ℚ)) ≤ (999322384589 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 38349519697141 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 125 / 256) (mid := 38349519697141 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_313_640 :
    (249852428273 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (313 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (313 / 640 : ℚ)) ≤ (999409713093 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 76821757857313 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 313 / 640) (mid := 76821757857313 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_501_1024 :
    (199886120911 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (501 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (501 / 1024 : ℚ)) ≤ (249857651139 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 76852437473071 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 501 / 1024) (mid := 76852437473071 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_627_1280 :
    (499745510613 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (627 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (627 / 1280 : ℚ)) ≤ (999491021227 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 9618059540043 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 627 / 1280) (mid := 9618059540043 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_251_512 :
    (999529417501 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (251 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (251 / 512 : ℚ)) ≤ (499764708751 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 77005835551859 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 251 / 512) (mid := 77005835551859 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_157_320 :
    (499783154251 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 320 : ℚ)) ≤ (999566308503 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 616537558267 / 800000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 320) (mid := 616537558267 / 800000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1005_2048 :
    (499787648023 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1005 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (1005 / 2048 : ℚ)) ≤ (999575296047 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 77082534591253 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1005 / 2048) (mid := 77082534591253 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_629_1280 :
    (15619305851 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (629 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (629 / 1280 : ℚ)) ≤ (199927114893 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 15437982649281 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 629 / 1280) (mid := 15437982649281 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_63_128 :
    (124962352337 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 128 : ℚ)) ≤ (999698818697 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 19328157927359 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 128) (mid := 19328157927359 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_1011_2048 :
    (999801169887 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1011 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (1011 / 2048 : ℚ)) ≤ (31243786559 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 77542728827619 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1011 / 2048) (mid := 77542728827619 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_253_512 :
    (199966116359 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 512 : ℚ)) ≤ (249957645449 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 77619427867013 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 512) (mid := 77619427867013 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_633_1280 :
    (499926208691 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (633 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (633 / 1280 : ℚ)) ≤ (999852417383 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_45
  refine sin_interval (mid := 77680787098529 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 633 / 1280) (mid := 77680787098529 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_46 :
    (499941173727 / 500000000000 ≤
        2 * sinPoly (38886412972901 / 50000000000000) *
          cosPoly (38886412972901 / 50000000000000) ∧
      2 * sinPoly (38886412972901 / 50000000000000) *
          cosPoly (38886412972901 / 50000000000000) ≤
        199976469491 / 200000000000) ∧
    (999891571247 / 1000000000000 ≤
        2 * sinPoly (1945087639039 / 2500000000000) *
          cosPoly (1945087639039 / 2500000000000) ∧
      2 * sinPoly (1945087639039 / 2500000000000) *
          cosPoly (1945087639039 / 2500000000000) ≤
        62493223203 / 62500000000) ∧
    (999957644551 / 1000000000000 ≤
        2 * sinPoly (78079622103379 / 100000000000000) *
          cosPoly (78079622103379 / 100000000000000) ∧
      2 * sinPoly (78079622103379 / 100000000000000) *
          cosPoly (78079622103379 / 100000000000000) ≤
        124994705569 / 125000000000) ∧
    (249993223111 / 250000000000 ≤
        2 * sinPoly (19542915237663 / 25000000000000) *
          cosPoly (19542915237663 / 25000000000000) ∧
      2 * sinPoly (19542915237663 / 25000000000000) *
          cosPoly (19542915237663 / 25000000000000) ≤
        199994578489 / 200000000000) ∧
    (499990587641 / 500000000000 ≤
        2 * sinPoly (9779127522771 / 12500000000000) *
          cosPoly (9779127522771 / 12500000000000) ∧
      2 * sinPoly (9779127522771 / 12500000000000) *
          cosPoly (9779127522771 / 12500000000000) ≤
        999981175283 / 1000000000000) ∧
    (999989411081 / 1000000000000 ≤
        2 * sinPoly (39154859610781 / 50000000000000) *
          cosPoly (39154859610781 / 50000000000000) ∧
      2 * sinPoly (39154859610781 / 50000000000000) *
          cosPoly (39154859610781 / 50000000000000) ≤
        499994705541 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_507_1024 :
    (499941173727 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (507 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (507 / 1024 : ℚ)) ≤ (199976469491 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 38886412972901 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 507 / 1024) (mid := 38886412972901 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_317_640 :
    (999891571247 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (317 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (317 / 640 : ℚ)) ≤ (62493223203 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 1945087639039 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 317 / 640) (mid := 1945087639039 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_509_1024 :
    (999957644551 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (509 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (509 / 1024 : ℚ)) ≤ (124994705569 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 78079622103379 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 509 / 1024) (mid := 78079622103379 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_637_1280 :
    (249993223111 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (637 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (637 / 1280 : ℚ)) ≤ (199994578489 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 19542915237663 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 637 / 1280) (mid := 19542915237663 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_255_512 :
    (499990587641 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (255 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (255 / 512 : ℚ)) ≤ (999981175283 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 9779127522771 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 255 / 512) (mid := 9779127522771 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_1021_2048 :
    (999989411081 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (1021 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (1021 / 2048 : ℚ)) ≤ (499994705541 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_46
  refine sin_interval (mid := 39154859610781 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 1021 / 2048) (mid := 39154859610781 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2

end

end BotgeLean
