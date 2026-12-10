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
theorem sinCenters_12 :
    (117617441733 / 500000000000 ≤
        2 * sinPoly (2374602259647 / 20000000000000) *
          cosPoly (2374602259647 / 20000000000000) ∧
      2 * sinPoly (2374602259647 / 20000000000000) *
          cosPoly (2374602259647 / 20000000000000) ≤
        235234883467 / 1000000000000) ∧
    (235831213173 / 1000000000000 ≤
        2 * sinPoly (11903690913993 / 100000000000000) *
          cosPoly (11903690913993 / 100000000000000) ∧
      2 * sinPoly (11903690913993 / 100000000000000) *
          cosPoly (11903690913993 / 100000000000000) ≤
        117915606587 / 500000000000) ∧
    (23642745409 / 100000000000 ≤
        2 * sinPoly (47737482119 / 400000000000) *
          cosPoly (47737482119 / 400000000000) ∧
      2 * sinPoly (47737482119 / 400000000000) *
          cosPoly (47737482119 / 400000000000) ≤
        236427454091 / 1000000000000) ∧
    (118511802997 / 500000000000 ≤
        2 * sinPoly (2991262536377 / 25000000000000) *
          cosPoly (2991262536377 / 25000000000000) ∧
      2 * sinPoly (2991262536377 / 25000000000000) *
          cosPoly (2991262536377 / 25000000000000) ≤
        47404721199 / 200000000000) ∧
    (59628398711 / 250000000000 ≤
        2 * sinPoly (6020874592451 / 50000000000000) *
          cosPoly (6020874592451 / 50000000000000) ∧
      2 * sinPoly (6020874592451 / 50000000000000) *
          cosPoly (6020874592451 / 50000000000000) ≤
        47702718969 / 200000000000) ∧
    (242980179903 / 1000000000000 ≤
        2 * sinPoly (2454369260617 / 20000000000000) *
          cosPoly (2454369260617 / 20000000000000) ∧
      2 * sinPoly (2454369260617 / 20000000000000) *
          cosPoly (2454369260617 / 20000000000000) ≤
        3796565311 / 15625000000) ∧
    (247441619167 / 1000000000000 ≤
        2 * sinPoly (3125485855317 / 25000000000000) *
          cosPoly (3125485855317 / 25000000000000) ∧
      2 * sinPoly (3125485855317 / 25000000000000) *
          cosPoly (3125485855317 / 25000000000000) ≤
        7732550599 / 31250000000) ∧
    (9909554527 / 40000000000 ≤
        2 * sinPoly (12517283229147 / 100000000000000) *
          cosPoly (12517283229147 / 100000000000000) ∧
      2 * sinPoly (12517283229147 / 100000000000000) *
          cosPoly (12517283229147 / 100000000000000) ≤
        30967357897 / 125000000000) ∧
    (49785521149 / 200000000000 ≤
        2 * sinPoly (6289321230331 / 50000000000000) *
          cosPoly (6289321230331 / 50000000000000) ∧
      2 * sinPoly (6289321230331 / 50000000000000) *
          cosPoly (6289321230331 / 50000000000000) ≤
        124463802873 / 500000000000) ∧
    (124760918281 / 500000000000 ≤
        2 * sinPoly (630466103821 / 5000000000000) *
          cosPoly (630466103821 / 5000000000000) ∧
      2 * sinPoly (630466103821 / 5000000000000) *
          cosPoly (630466103821 / 5000000000000) ≤
        249521836563 / 1000000000000) ∧
    (50023194687 / 200000000000 ≤
        2 * sinPoly (6320000846089 / 50000000000000) *
          cosPoly (6320000846089 / 50000000000000) ∧
      2 * sinPoly (6320000846089 / 50000000000000) *
          cosPoly (6320000846089 / 50000000000000) ≤
        62528993359 / 250000000000) ∧
    (12535500807 / 50000000000 ≤
        2 * sinPoly (2534136261587 / 20000000000000) *
          cosPoly (2534136261587 / 20000000000000) ∧
      2 * sinPoly (2534136261587 / 20000000000000) *
          cosPoly (2534136261587 / 20000000000000) ≤
        250710016141 / 1000000000000) ∧
    (125651982227 / 500000000000 ≤
        2 * sinPoly (12701360923693 / 100000000000000) *
          cosPoly (12701360923693 / 100000000000000) ∧
      2 * sinPoly (12701360923693 / 100000000000000) *
          cosPoly (12701360923693 / 100000000000000) ≤
        50260792891 / 200000000000) ∧
    (125948909077 / 500000000000 ≤
        2 * sinPoly (12732040539451 / 100000000000000) *
          cosPoly (12732040539451 / 100000000000000) ∧
      2 * sinPoly (12732040539451 / 100000000000000) *
          cosPoly (12732040539451 / 100000000000000) ≤
        50379563631 / 200000000000) ∧
    (50498315403 / 200000000000 ≤
        2 * sinPoly (12762720155209 / 100000000000000) *
          cosPoly (12762720155209 / 100000000000000) ∧
      2 * sinPoly (12762720155209 / 100000000000000) *
          cosPoly (12762720155209 / 100000000000000) ≤
        31561447127 / 125000000000) ∧
    (63716414901 / 250000000000 ≤
        2 * sinPoly (12885438618239 / 100000000000000) *
          cosPoly (12885438618239 / 100000000000000) ∧
      2 * sinPoly (12885438618239 / 100000000000000) *
          cosPoly (12885438618239 / 100000000000000) ≤
        50973131921 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_387_5120 :
    (117617441733 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (387 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (387 / 5120 : ℚ)) ≤ (235234883467 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 2374602259647 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 387 / 5120) (mid := 2374602259647 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_97_1280 :
    (235831213173 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (97 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (97 / 1280 : ℚ)) ≤ (117915606587 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 11903690913993 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 97 / 1280) (mid := 11903690913993 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_389_5120 :
    (23642745409 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (389 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (389 / 5120 : ℚ)) ≤ (236427454091 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 47737482119 / 400000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 389 / 5120) (mid := 47737482119 / 400000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_39_512 :
    (118511802997 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (39 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (39 / 512 : ℚ)) ≤ (47404721199 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 2991262536377 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 39 / 512) (mid := 2991262536377 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_157_2048 :
    (59628398711 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (157 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (157 / 2048 : ℚ)) ≤ (47702718969 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 6020874592451 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 157 / 2048) (mid := 6020874592451 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_5_64 :
    (242980179903 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (5 / 64 : ℚ)) ∧
      Real.sin (Real.pi * (5 / 64 : ℚ)) ≤ (3796565311 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 2454369260617 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 5 / 64) (mid := 2454369260617 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_163_2048 :
    (247441619167 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (163 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (163 / 2048 : ℚ)) ≤ (7732550599 / 31250000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 3125485855317 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 163 / 2048) (mid := 3125485855317 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_51_640 :
    (9909554527 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (51 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (51 / 640 : ℚ)) ≤ (30967357897 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 12517283229147 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 51 / 640) (mid := 12517283229147 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_41_512 :
    (49785521149 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (41 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (41 / 512 : ℚ)) ≤ (124463802873 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 6289321230331 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 41 / 512) (mid := 6289321230331 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_411_5120 :
    (124760918281 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (411 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (411 / 5120 : ℚ)) ≤ (249521836563 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 630466103821 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 411 / 5120) (mid := 630466103821 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_103_1280 :
    (50023194687 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (103 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (103 / 1280 : ℚ)) ≤ (62528993359 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 6320000846089 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 103 / 1280) (mid := 6320000846089 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_413_5120 :
    (12535500807 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (413 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (413 / 5120 : ℚ)) ≤ (250710016141 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 2534136261587 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 413 / 5120) (mid := 2534136261587 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_207_2560 :
    (125651982227 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (207 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (207 / 2560 : ℚ)) ≤ (50260792891 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 12701360923693 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 207 / 2560) (mid := 12701360923693 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_83_1024 :
    (125948909077 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (83 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (83 / 1024 : ℚ)) ≤ (50379563631 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 12732040539451 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 83 / 1024) (mid := 12732040539451 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_13_160 :
    (50498315403 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (13 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (13 / 160 : ℚ)) ≤ (31561447127 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 12762720155209 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 13 / 160) (mid := 12762720155209 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_21_256 :
    (63716414901 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (21 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (21 / 256 : ℚ)) ≤ (50973131921 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_12
  refine sin_interval (mid := 12885438618239 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 21 / 256) (mid := 12885438618239 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_13 :
    (128026063029 / 500000000000 ≤
        2 * sinPoly (2589359569951 / 20000000000000) *
          cosPoly (2589359569951 / 20000000000000) ∧
      2 * sinPoly (2589359569951 / 20000000000000) *
          cosPoly (2589359569951 / 20000000000000) ≤
        256052126059 / 1000000000000) ∧
    (128619103451 / 500000000000 ≤
        2 * sinPoly (1300815708127 / 10000000000000) *
          cosPoly (1300815708127 / 10000000000000) ∧
      2 * sinPoly (1300815708127 / 10000000000000) *
          cosPoly (1300815708127 / 10000000000000) ≤
        257238206903 / 1000000000000) ∧
    (128915551081 / 500000000000 ≤
        2 * sinPoly (3259709174257 / 25000000000000) *
          cosPoly (3259709174257 / 25000000000000) ∧
      2 * sinPoly (3259709174257 / 25000000000000) *
          cosPoly (3259709174257 / 25000000000000) ≤
        257831102163 / 1000000000000) ∧
    (258423900349 / 1000000000000 ≤
        2 * sinPoly (6534758156393 / 50000000000000) *
          cosPoly (6534758156393 / 50000000000000) ∧
      2 * sinPoly (6534758156393 / 50000000000000) *
          cosPoly (6534758156393 / 50000000000000) ≤
        5168478007 / 20000000000) ∧
    (129508300621 / 500000000000 ≤
        2 * sinPoly (13100195928543 / 100000000000000) *
          cosPoly (13100195928543 / 100000000000000) ∧
      2 * sinPoly (13100195928543 / 100000000000000) *
          cosPoly (13100195928543 / 100000000000000) ≤
        259016601243 / 1000000000000) ∧
    (51921840923 / 200000000000 ≤
        2 * sinPoly (13130875544301 / 100000000000000) *
          cosPoly (13130875544301 / 100000000000000) ∧
      2 * sinPoly (13130875544301 / 100000000000000) *
          cosPoly (13130875544301 / 100000000000000) ≤
        32451150577 / 125000000000) ∧
    (32525213781 / 125000000000 ≤
        2 * sinPoly (13161555160059 / 100000000000000) *
          cosPoly (13161555160059 / 100000000000000) ∧
      2 * sinPoly (13161555160059 / 100000000000000) *
          cosPoly (13161555160059 / 100000000000000) ≤
        260201710249 / 1000000000000) ∧
    (52158823583 / 200000000000 ≤
        2 * sinPoly (13192234775817 / 100000000000000) *
          cosPoly (13192234775817 / 100000000000000) ∧
      2 * sinPoly (13192234775817 / 100000000000000) *
          cosPoly (13192234775817 / 100000000000000) ≤
        65198529479 / 250000000000) ∧
    (261978638463 / 1000000000000 ≤
        2 * sinPoly (3313398501833 / 25000000000000) *
          cosPoly (3313398501833 / 25000000000000) ∧
      2 * sinPoly (3313398501833 / 25000000000000) *
          cosPoly (3313398501833 / 25000000000000) ≤
        2046708113 / 7812500000) ∧
    (262274707023 / 1000000000000 ≤
        2 * sinPoly (13268933815211 / 100000000000000) *
          cosPoly (13268933815211 / 100000000000000) ∧
      2 * sinPoly (13268933815211 / 100000000000000) *
          cosPoly (13268933815211 / 100000000000000) ≤
        16392169189 / 62500000000) ∧
    (26434649417 / 100000000000 ≤
        2 * sinPoly (13376312470363 / 100000000000000) *
          cosPoly (13376312470363 / 100000000000000) ∧
      2 * sinPoly (13376312470363 / 100000000000000) *
          cosPoly (13376312470363 / 100000000000000) ≤
        264346494171 / 1000000000000) ∧
    (133356378737 / 500000000000 ≤
        2 * sinPoly (6749515466697 / 50000000000000) *
          cosPoly (6749515466697 / 50000000000000) ∧
      2 * sinPoly (6749515466697 / 50000000000000) *
          cosPoly (6749515466697 / 50000000000000) ≤
        10668510299 / 40000000000) ∧
    (135572579763 / 500000000000 ≤
        2 * sinPoly (1716141006447 / 12500000000000) *
          cosPoly (1716141006447 / 12500000000000) ∧
      2 * sinPoly (1716141006447 / 12500000000000) *
          cosPoly (1716141006447 / 12500000000000) ≤
        271145159527 / 1000000000000) ∧
    (54288089973 / 200000000000 ≤
        2 * sinPoly (2748893571891 / 20000000000000) *
          cosPoly (2748893571891 / 20000000000000) ∧
      2 * sinPoly (2748893571891 / 20000000000000) *
          cosPoly (2748893571891 / 20000000000000) ≤
        135720224933 / 500000000000) ∧
    (272621355449 / 1000000000000 ≤
        2 * sinPoly (13805827090971 / 100000000000000) *
          cosPoly (13805827090971 / 100000000000000) ∧
      2 * sinPoly (13805827090971 / 100000000000000) *
          cosPoly (13805827090971 / 100000000000000) ≤
        5452427109 / 20000000000) ∧
    (34151456799 / 125000000000 ≤
        2 * sinPoly (1729563338341 / 12500000000000) *
          cosPoly (1729563338341 / 12500000000000) ∧
      2 * sinPoly (1729563338341 / 12500000000000) *
          cosPoly (1729563338341 / 12500000000000) ≤
        273211654393 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_211_2560 :
    (128026063029 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (211 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (211 / 2560 : ℚ)) ≤ (256052126059 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 2589359569951 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 211 / 2560) (mid := 2589359569951 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_53_640 :
    (128619103451 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (53 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (53 / 640 : ℚ)) ≤ (257238206903 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 1300815708127 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 53 / 640) (mid := 1300815708127 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_85_1024 :
    (128915551081 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (85 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (85 / 1024 : ℚ)) ≤ (257831102163 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 3259709174257 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 85 / 1024) (mid := 3259709174257 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_213_2560 :
    (258423900349 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (213 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (213 / 2560 : ℚ)) ≤ (5168478007 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 6534758156393 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 213 / 2560) (mid := 6534758156393 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_427_5120 :
    (129508300621 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (427 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (427 / 5120 : ℚ)) ≤ (259016601243 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 13100195928543 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 427 / 5120) (mid := 13100195928543 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_107_1280 :
    (51921840923 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (107 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (107 / 1280 : ℚ)) ≤ (32451150577 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 13130875544301 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 107 / 1280) (mid := 13130875544301 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_429_5120 :
    (32525213781 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (429 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (429 / 5120 : ℚ)) ≤ (260201710249 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 13161555160059 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 429 / 5120) (mid := 13161555160059 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_43_512 :
    (52158823583 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 512 : ℚ)) ≤ (65198529479 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 13192234775817 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 512) (mid := 13192234775817 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_27_320 :
    (261978638463 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (27 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (27 / 320 : ℚ)) ≤ (2046708113 / 7812500000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 3313398501833 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 27 / 320) (mid := 3313398501833 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_173_2048 :
    (262274707023 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 2048 : ℚ)) ≤ (16392169189 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 13268933815211 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 2048) (mid := 13268933815211 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_109_1280 :
    (26434649417 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (109 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (109 / 1280 : ℚ)) ≤ (264346494171 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 13376312470363 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 109 / 1280) (mid := 13376312470363 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_11_128 :
    (133356378737 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 128 : ℚ)) ≤ (10668510299 / 40000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 6749515466697 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 128) (mid := 6749515466697 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_179_2048 :
    (135572579763 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (179 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (179 / 2048 : ℚ)) ≤ (271145159527 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 1716141006447 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 179 / 2048) (mid := 1716141006447 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_7_80 :
    (54288089973 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (7 / 80 : ℚ)) ∧
      Real.sin (Real.pi * (7 / 80 : ℚ)) ≤ (135720224933 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 2748893571891 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 7 / 80) (mid := 2748893571891 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_45_512 :
    (272621355449 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (45 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (45 / 512 : ℚ)) ≤ (5452427109 / 20000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 13805827090971 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 45 / 512) (mid := 13805827090971 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_451_5120 :
    (34151456799 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (451 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (451 / 5120 : ℚ)) ≤ (273211654393 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_13
  refine sin_interval (mid := 1729563338341 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 451 / 5120) (mid := 1729563338341 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_14 :
    (273801850471 / 1000000000000 ≤
        2 * sinPoly (6933593161243 / 50000000000000) *
          cosPoly (6933593161243 / 50000000000000) ∧
      2 * sinPoly (6933593161243 / 50000000000000) *
          cosPoly (6933593161243 / 50000000000000) ≤
        34225231309 / 125000000000) ∧
    (137195971733 / 500000000000 ≤
        2 * sinPoly (3474466484561 / 25000000000000) *
          cosPoly (3474466484561 / 25000000000000) ∧
      2 * sinPoly (3474466484561 / 25000000000000) *
          cosPoly (3474466484561 / 25000000000000) ≤
        274391943467 / 1000000000000) ∧
    (274981933153 / 1000000000000 ≤
        2 * sinPoly (6964272777001 / 50000000000000) *
          cosPoly (6964272777001 / 50000000000000) ∧
      2 * sinPoly (6964272777001 / 50000000000000) *
          cosPoly (6964272777001 / 50000000000000) ≤
        137490966577 / 500000000000) ∧
    (27557181931 / 100000000000 ≤
        2 * sinPoly (13959225169759 / 100000000000000) *
          cosPoly (13959225169759 / 100000000000000) ∧
      2 * sinPoly (13959225169759 / 100000000000000) *
          cosPoly (13959225169759 / 100000000000000) ≤
        275571819311 / 1000000000000) ∧
    (69040400429 / 250000000000 ≤
        2 * sinPoly (13989904785517 / 100000000000000) *
          cosPoly (13989904785517 / 100000000000000) ∧
      2 * sinPoly (13989904785517 / 100000000000000) *
          cosPoly (13989904785517 / 100000000000000) ≤
        276161601717 / 1000000000000) ∧
    (138670427193 / 500000000000 ≤
        2 * sinPoly (1756408002129 / 12500000000000) *
          cosPoly (1756408002129 / 12500000000000) ∧
      2 * sinPoly (1756408002129 / 12500000000000) *
          cosPoly (1756408002129 / 12500000000000) ≤
        277340854387 / 1000000000000) ∧
    (55703937877 / 200000000000 ≤
        2 * sinPoly (3528155812137 / 25000000000000) *
          cosPoly (3528155812137 / 25000000000000) ∧
      2 * sinPoly (3528155812137 / 25000000000000) *
          cosPoly (3528155812137 / 25000000000000) ≤
        139259844693 / 500000000000) ∧
    (280876099271 / 1000000000000 ≤
        2 * sinPoly (14235341711579 / 100000000000000) *
          cosPoly (14235341711579 / 100000000000000) ∧
      2 * sinPoly (14235341711579 / 100000000000000) *
          cosPoly (14235341711579 / 100000000000000) ≤
        35109512409 / 125000000000) ∧
    (11258597517 / 40000000000 ≤
        2 * sinPoly (1783252665917 / 12500000000000) *
          cosPoly (1783252665917 / 12500000000000) ∧
      2 * sinPoly (1783252665917 / 12500000000000) *
          cosPoly (1783252665917 / 12500000000000) ≤
        140732468963 / 500000000000) ∧
    (282053670609 / 1000000000000 ≤
        2 * sinPoly (7148350471547 / 50000000000000) *
          cosPoly (7148350471547 / 50000000000000) ∧
      2 * sinPoly (7148350471547 / 50000000000000) *
          cosPoly (7148350471547 / 50000000000000) ≤
        28205367061 / 100000000000) ∧
    (141321148551 / 500000000000 ≤
        2 * sinPoly (3581845139713 / 25000000000000) *
          cosPoly (3581845139713 / 25000000000000) ∧
      2 * sinPoly (3581845139713 / 25000000000000) *
          cosPoly (3581845139713 / 25000000000000) ≤
        282642297103 / 1000000000000) ∧
    (14161540859 / 50000000000 ≤
        2 * sinPoly (1435806017461 / 10000000000000) *
          cosPoly (1435806017461 / 10000000000000) ∧
      2 * sinPoly (1435806017461 / 10000000000000) *
          cosPoly (1435806017461 / 10000000000000) ≤
        283230817181 / 1000000000000) ∧
    (8869350957 / 31250000000 ≤
        2 * sinPoly (14388739790367 / 100000000000000) *
          cosPoly (14388739790367 / 100000000000000) ∧
      2 * sinPoly (14388739790367 / 100000000000000) *
          cosPoly (14388739790367 / 100000000000000) ≤
        454110769 / 1600000000) ∧
    (284407537211 / 1000000000000 ≤
        2 * sinPoly (115355355249 / 800000000000) *
          cosPoly (115355355249 / 800000000000) ∧
      2 * sinPoly (115355355249 / 800000000000) *
          cosPoly (115355355249 / 800000000000) ≤
        71101884303 / 250000000000) ∧
    (285877834727 / 1000000000000 ≤
        2 * sinPoly (14496118445519 / 100000000000000) *
          cosPoly (14496118445519 / 100000000000000) ∧
      2 * sinPoly (14496118445519 / 100000000000000) *
          cosPoly (14496118445519 / 100000000000000) ≤
        35734729341 / 125000000000) ∧
    (145142338627 / 500000000000 ≤
        2 * sinPoly (7363107781851 / 50000000000000) *
          cosPoly (7363107781851 / 50000000000000) ∧
      2 * sinPoly (7363107781851 / 50000000000000) *
          cosPoly (7363107781851 / 50000000000000) ≤
        58056935451 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_113_1280 :
    (273801850471 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (113 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (113 / 1280 : ℚ)) ≤ (34225231309 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 6933593161243 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 113 / 1280) (mid := 6933593161243 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_453_5120 :
    (137195971733 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (453 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (453 / 5120 : ℚ)) ≤ (274391943467 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 3474466484561 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 453 / 5120) (mid := 3474466484561 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_227_2560 :
    (274981933153 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (227 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (227 / 2560 : ℚ)) ≤ (137490966577 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 6964272777001 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 227 / 2560) (mid := 6964272777001 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_91_1024 :
    (27557181931 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (91 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (91 / 1024 : ℚ)) ≤ (275571819311 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 13959225169759 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 91 / 1024) (mid := 13959225169759 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_57_640 :
    (69040400429 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (57 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (57 / 640 : ℚ)) ≤ (276161601717 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 13989904785517 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 57 / 640) (mid := 13989904785517 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_229_2560 :
    (138670427193 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (229 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (229 / 2560 : ℚ)) ≤ (277340854387 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 1756408002129 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 229 / 2560) (mid := 1756408002129 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_23_256 :
    (55703937877 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (23 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (23 / 256 : ℚ)) ≤ (139259844693 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 3528155812137 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 23 / 256) (mid := 3528155812137 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_29_320 :
    (280876099271 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (29 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (29 / 320 : ℚ)) ≤ (35109512409 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 14235341711579 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 29 / 320) (mid := 14235341711579 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_93_1024 :
    (11258597517 / 40000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 1024 : ℚ)) ≤ (140732468963 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 1783252665917 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 1024) (mid := 1783252665917 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_233_2560 :
    (282053670609 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (233 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (233 / 2560 : ℚ)) ≤ (28205367061 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 7148350471547 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 233 / 2560) (mid := 7148350471547 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_467_5120 :
    (141321148551 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (467 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (467 / 5120 : ℚ)) ≤ (282642297103 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 3581845139713 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 467 / 5120) (mid := 3581845139713 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_117_1280 :
    (14161540859 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (117 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (117 / 1280 : ℚ)) ≤ (283230817181 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 1435806017461 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 117 / 1280) (mid := 1435806017461 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_469_5120 :
    (8869350957 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (469 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (469 / 5120 : ℚ)) ≤ (454110769 / 1600000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 14388739790367 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 469 / 5120) (mid := 14388739790367 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_47_512 :
    (284407537211 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 512 : ℚ)) ≤ (71101884303 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 115355355249 / 800000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 512) (mid := 115355355249 / 800000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_189_2048 :
    (285877834727 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (189 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (189 / 2048 : ℚ)) ≤ (35734729341 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 14496118445519 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 189 / 2048) (mid := 14496118445519 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_32 :
    (145142338627 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 32 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 32 : ℚ)) ≤ (58056935451 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_14
  refine sin_interval (mid := 7363107781851 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 32) (mid := 7363107781851 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_15 :
    (18377520327 / 62500000000 ≤
        2 * sinPoly (1865320638069 / 12500000000000) *
          cosPoly (1865320638069 / 12500000000000) ∧
      2 * sinPoly (1865320638069 / 12500000000000) *
          cosPoly (1865320638069 / 12500000000000) ≤
        294040325233 / 1000000000000) ∧
    (14734268609 / 50000000000 ≤
        2 * sinPoly (2991262536377 / 20000000000000) *
          cosPoly (2991262536377 / 20000000000000) ∧
      2 * sinPoly (2991262536377 / 20000000000000) *
          cosPoly (2991262536377 / 20000000000000) ≤
        294685372181 / 1000000000000) ∧
    (296150888243 / 1000000000000 ≤
        2 * sinPoly (15033011721279 / 100000000000000) *
          cosPoly (15033011721279 / 100000000000000) ∧
      2 * sinPoly (15033011721279 / 100000000000000) *
          cosPoly (15033011721279 / 100000000000000) ≤
        74037722061 / 250000000000) ∧
    (296736899737 / 1000000000000 ≤
        2 * sinPoly (15063691337037 / 100000000000000) *
          cosPoly (15063691337037 / 100000000000000) ∧
      2 * sinPoly (15063691337037 / 100000000000000) *
          cosPoly (15063691337037 / 100000000000000) ≤
        148368449869 / 500000000000) ∧
    (37165349939 / 125000000000 ≤
        2 * sinPoly (3018874190559 / 20000000000000) *
          cosPoly (3018874190559 / 20000000000000) ∧
      2 * sinPoly (3018874190559 / 20000000000000) *
          cosPoly (3018874190559 / 20000000000000) ≤
        297322799513 / 1000000000000) ∧
    (59581717469 / 200000000000 ≤
        2 * sinPoly (1890631321069 / 12500000000000) *
          cosPoly (1890631321069 / 12500000000000) ∧
      2 * sinPoly (1890631321069 / 12500000000000) *
          cosPoly (1890631321069 / 12500000000000) ≤
        148954293673 / 500000000000) ∧
    (298494263017 / 1000000000000 ≤
        2 * sinPoly (1515573018431 / 10000000000000) *
          cosPoly (1515573018431 / 10000000000000) ∧
      2 * sinPoly (1515573018431 / 10000000000000) *
          cosPoly (1515573018431 / 10000000000000) ≤
        149247131509 / 500000000000) ∧
    (74769956577 / 250000000000 ≤
        2 * sinPoly (3796602450017 / 25000000000000) *
          cosPoly (3796602450017 / 25000000000000) ∧
      2 * sinPoly (3796602450017 / 25000000000000) *
          cosPoly (3796602450017 / 25000000000000) ≤
        299079826309 / 1000000000000) ∧
    (302005949319 / 1000000000000 ≤
        2 * sinPoly (1917475984857 / 12500000000000) *
          cosPoly (1917475984857 / 12500000000000) ∧
      2 * sinPoly (1917475984857 / 12500000000000) *
          cosPoly (1917475984857 / 12500000000000) ≤
        7550148733 / 25000000000) ∧
    (151587802069 / 500000000000 ≤
        2 * sinPoly (3850291777593 / 25000000000000) *
          cosPoly (3850291777593 / 25000000000000) ∧
      2 * sinPoly (3850291777593 / 25000000000000) *
          cosPoly (3850291777593 / 25000000000000) ≤
        303175604139 / 1000000000000) ∧
    (15217240119 / 50000000000 ≤
        2 * sinPoly (15462526341887 / 100000000000000) *
          cosPoly (15462526341887 / 100000000000000) ∧
      2 * sinPoly (15462526341887 / 100000000000000) *
          cosPoly (15462526341887 / 100000000000000) ≤
        304344802381 / 1000000000000) ∧
    (60985845947 / 200000000000 ≤
        2 * sinPoly (3098641191529 / 20000000000000) *
          cosPoly (3098641191529 / 20000000000000) ∧
      2 * sinPoly (3098641191529 / 20000000000000) *
          cosPoly (3098641191529 / 20000000000000) ≤
        38116153717 / 125000000000) ∧
    (61102708457 / 200000000000 ≤
        2 * sinPoly (15523885573403 / 100000000000000) *
          cosPoly (15523885573403 / 100000000000000) ∧
      2 * sinPoly (15523885573403 / 100000000000000) *
          cosPoly (15523885573403 / 100000000000000) ≤
        152756771143 / 500000000000) ∧
    (30609773981 / 100000000000 ≤
        2 * sinPoly (388864129729 / 2500000000000) *
          cosPoly (388864129729 / 2500000000000) ∧
      2 * sinPoly (388864129729 / 2500000000000) *
          cosPoly (388864129729 / 2500000000000) ≤
        306097739811 / 1000000000000) ∧
    (76670455523 / 250000000000 ≤
        2 * sinPoly (7792622402459 / 50000000000000) *
          cosPoly (7792622402459 / 50000000000000) ∧
      2 * sinPoly (7792622402459 / 50000000000000) *
          cosPoly (7792622402459 / 50000000000000) ≤
        306681822093 / 1000000000000) ∧
    (76816447227 / 250000000000 ≤
        2 * sinPoly (3903981105169 / 25000000000000) *
          cosPoly (3903981105169 / 25000000000000) ∧
      2 * sinPoly (3903981105169 / 25000000000000) *
          cosPoly (3903981105169 / 25000000000000) ≤
        307265788909 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_19_200 :
    (18377520327 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (19 / 200 : ℚ)) ∧
      Real.sin (Real.pi * (19 / 200 : ℚ)) ≤ (294040325233 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 1865320638069 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 19 / 200) (mid := 1865320638069 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_195_2048 :
    (14734268609 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (195 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (195 / 2048 : ℚ)) ≤ (294685372181 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 2991262536377 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 195 / 2048) (mid := 2991262536377 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_49_512 :
    (296150888243 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (49 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (49 / 512 : ℚ)) ≤ (74037722061 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 15033011721279 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 49 / 512) (mid := 15033011721279 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_491_5120 :
    (296736899737 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (491 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (491 / 5120 : ℚ)) ≤ (148368449869 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 15063691337037 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 491 / 5120) (mid := 15063691337037 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_123_1280 :
    (37165349939 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (123 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (123 / 1280 : ℚ)) ≤ (297322799513 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 3018874190559 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 123 / 1280) (mid := 3018874190559 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_493_5120 :
    (59581717469 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (493 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (493 / 5120 : ℚ)) ≤ (148954293673 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 1890631321069 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 493 / 5120) (mid := 1890631321069 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_247_2560 :
    (298494263017 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (247 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (247 / 2560 : ℚ)) ≤ (149247131509 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 1515573018431 / 10000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 247 / 2560) (mid := 1515573018431 / 10000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_99_1024 :
    (74769956577 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (99 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (99 / 1024 : ℚ)) ≤ (299079826309 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 3796602450017 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 99 / 1024) (mid := 3796602450017 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_25_256 :
    (302005949319 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (25 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (25 / 256 : ℚ)) ≤ (7550148733 / 25000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 1917475984857 / 12500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 25 / 256) (mid := 1917475984857 / 12500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_251_2560 :
    (151587802069 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (251 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (251 / 2560 : ℚ)) ≤ (303175604139 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 3850291777593 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 251 / 2560) (mid := 3850291777593 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_63_640 :
    (15217240119 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (63 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (63 / 640 : ℚ)) ≤ (304344802381 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 15462526341887 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 63 / 640) (mid := 15462526341887 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_101_1024 :
    (60985845947 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (101 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (101 / 1024 : ℚ)) ≤ (38116153717 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 3098641191529 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 101 / 1024) (mid := 3098641191529 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_253_2560 :
    (61102708457 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (253 / 2560 : ℚ)) ∧
      Real.sin (Real.pi * (253 / 2560 : ℚ)) ≤ (152756771143 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 15523885573403 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 253 / 2560) (mid := 15523885573403 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_507_5120 :
    (30609773981 / 100000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (507 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (507 / 5120 : ℚ)) ≤ (306097739811 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 388864129729 / 2500000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 507 / 5120) (mid := 388864129729 / 2500000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_127_1280 :
    (76670455523 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (127 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (127 / 1280 : ℚ)) ≤ (306681822093 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 7792622402459 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 127 / 1280) (mid := 7792622402459 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_509_5120 :
    (76816447227 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (509 / 5120 : ℚ)) ∧
      Real.sin (Real.pi * (509 / 5120 : ℚ)) ≤ (307265788909 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_15
  refine sin_interval (mid := 3903981105169 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 509 / 5120) (mid := 3903981105169 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
