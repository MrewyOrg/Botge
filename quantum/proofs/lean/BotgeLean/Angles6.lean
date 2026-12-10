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
    (729304565857 / 1000000000000 ≤
        2 * sinPoly (40865248189273 / 100000000000000) *
          cosPoly (40865248189273 / 100000000000000) ∧
      2 * sinPoly (40865248189273 / 100000000000000) *
          cosPoly (40865248189273 / 100000000000000) ≤
        364652282929 / 500000000000) ∧
    (730562769227 / 1000000000000 ≤
        2 * sinPoly (40957287036547 / 100000000000000) *
          cosPoly (40957287036547 / 100000000000000) ∧
      2 * sinPoly (40957287036547 / 100000000000000) *
          cosPoly (40957287036547 / 100000000000000) ≤
        182640692307 / 250000000000) ∧
    (365490810227 / 500000000000 ≤
        2 * sinPoly (2561747915769 / 6250000000000) *
          cosPoly (2561747915769 / 6250000000000) ∧
      2 * sinPoly (2561747915769 / 6250000000000) *
          cosPoly (2561747915769 / 6250000000000) ≤
        146196324091 / 200000000000) ∧
    (91581783959 / 125000000000 ≤
        2 * sinPoly (8222137023067 / 20000000000000) *
          cosPoly (8222137023067 / 20000000000000) ∧
      2 * sinPoly (8222137023067 / 20000000000000) *
          cosPoly (8222137023067 / 20000000000000) ≤
        732654271673 / 1000000000000) ∧
    (146947775619 / 200000000000 ≤
        2 * sinPoly (10316020798531 / 25000000000000) *
          cosPoly (10316020798531 / 25000000000000) ∧
      2 * sinPoly (10316020798531 / 25000000000000) *
          cosPoly (10316020798531 / 25000000000000) ≤
        45921179881 / 62500000000) ∧
    (367993161847 / 500000000000 ≤
        2 * sinPoly (41356122041397 / 100000000000000) *
          cosPoly (41356122041397 / 100000000000000) ∧
      2 * sinPoly (41356122041397 / 100000000000000) *
          cosPoly (41356122041397 / 100000000000000) ≤
        147197264739 / 200000000000) ∧
    (736816568877 / 1000000000000 ≤
        2 * sinPoly (2588592579557 / 6250000000000) *
          cosPoly (2588592579557 / 6250000000000) ∧
      2 * sinPoly (2588592579557 / 6250000000000) *
          cosPoly (2588592579557 / 6250000000000) ≤
        368408284439 / 500000000000) ∧
    (184463203697 / 250000000000 ≤
        2 * sinPoly (41494180312307 / 100000000000000) *
          cosPoly (41494180312307 / 100000000000000) ∧
      2 * sinPoly (41494180312307 / 100000000000000) *
          cosPoly (41494180312307 / 100000000000000) ≤
        737852814789 / 1000000000000) ∧
    (744033744179 / 1000000000000 ≤
        2 * sinPoly (655537102323 / 1562500000000) *
          cosPoly (655537102323 / 1562500000000) ∧
      2 * sinPoly (655537102323 / 1562500000000) *
          cosPoly (655537102323 / 1562500000000) ≤
        37201687209 / 50000000000) ∧
    (745057785441 / 1000000000000 ≤
        2 * sinPoly (42031073588067 / 100000000000000) *
          cosPoly (42031073588067 / 100000000000000) ∧
      2 * sinPoly (42031073588067 / 100000000000000) *
          cosPoly (42031073588067 / 100000000000000) ≤
        372528892721 / 500000000000) ∧
    (745875756267 / 1000000000000 ≤
        2 * sinPoly (21046216409791 / 50000000000000) *
          cosPoly (21046216409791 / 50000000000000) ∧
      2 * sinPoly (21046216409791 / 50000000000000) *
          cosPoly (21046216409791 / 50000000000000) ≤
        186468939067 / 250000000000) ∧
    (37355030299 / 50000000000 ≤
        2 * sinPoly (8436894333371 / 20000000000000) *
          cosPoly (8436894333371 / 20000000000000) ∧
      2 * sinPoly (8436894333371 / 20000000000000) *
          cosPoly (8436894333371 / 20000000000000) ≤
        747100605981 / 1000000000000) ∧
    (373754163431 / 500000000000 ≤
        2 * sinPoly (42215151282613 / 100000000000000) *
          cosPoly (42215151282613 / 100000000000000) ∧
      2 * sinPoly (42215151282613 / 100000000000000) *
          cosPoly (42215151282613 / 100000000000000) ≤
        747508326863 / 1000000000000) ∧
    (749136394523 / 1000000000000 ≤
        2 * sinPoly (10584467436411 / 25000000000000) *
          cosPoly (10584467436411 / 25000000000000) ∧
      2 * sinPoly (10584467436411 / 25000000000000) *
          cosPoly (10584467436411 / 25000000000000) ≤
        187284098631 / 250000000000) ∧
    (375379974721 / 500000000000 ≤
        2 * sinPoly (1698423528347 / 4000000000000) *
          cosPoly (1698423528347 / 4000000000000) ∧
      2 * sinPoly (1698423528347 / 4000000000000) *
          cosPoly (1698423528347 / 4000000000000) ≤
        750759949443 / 1000000000000) ∧
    (751165131909 / 1000000000000 ≤
        2 * sinPoly (2655704239027 / 6250000000000) *
          cosPoly (2655704239027 / 6250000000000) ∧
      2 * sinPoly (2655704239027 / 6250000000000) *
          cosPoly (2655704239027 / 6250000000000) ≤
        75116513191 / 100000000000) :=
  by
  decide +kernel

theorem sinIv_333_1280 :
    (729304565857 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (333 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (333 / 1280 : ℚ)) ≤ (364652282929 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 40865248189273 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 333 / 1280) (mid := 40865248189273 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_267_1024 :
    (730562769227 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (267 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (267 / 1024 : ℚ)) ≤ (182640692307 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 40957287036547 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 267 / 1024) (mid := 40957287036547 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_167_640 :
    (365490810227 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (167 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (167 / 640 : ℚ)) ≤ (146196324091 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 2561747915769 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 167 / 640) (mid := 2561747915769 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_67_256 :
    (91581783959 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (67 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (67 / 256 : ℚ)) ≤ (732654271673 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 8222137023067 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 67 / 256) (mid := 8222137023067 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_269_1024 :
    (146947775619 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (269 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (269 / 1024 : ℚ)) ≤ (45921179881 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 10316020798531 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 269 / 1024) (mid := 10316020798531 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_337_1280 :
    (367993161847 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (337 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (337 / 1280 : ℚ)) ≤ (147197264739 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 41356122041397 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 337 / 1280) (mid := 41356122041397 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_135_512 :
    (736816568877 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (135 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (135 / 512 : ℚ)) ≤ (368408284439 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 2588592579557 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 135 / 512) (mid := 2588592579557 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_541_2048 :
    (184463203697 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (541 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (541 / 2048 : ℚ)) ≤ (737852814789 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 41494180312307 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 541 / 2048) (mid := 41494180312307 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_547_2048 :
    (744033744179 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (547 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (547 / 2048 : ℚ)) ≤ (37201687209 / 50000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 655537102323 / 1562500000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 547 / 2048) (mid := 655537102323 / 1562500000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_137_512 :
    (745057785441 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (137 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (137 / 512 : ℚ)) ≤ (372528892721 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 42031073588067 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 137 / 512) (mid := 42031073588067 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_343_1280 :
    (745875756267 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (343 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (343 / 1280 : ℚ)) ≤ (186468939067 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 21046216409791 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 343 / 1280) (mid := 21046216409791 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_275_1024 :
    (37355030299 / 50000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (275 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (275 / 1024 : ℚ)) ≤ (747100605981 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 8436894333371 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 275 / 1024) (mid := 8436894333371 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_43_160 :
    (373754163431 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (43 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (43 / 160 : ℚ)) ≤ (747508326863 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 42215151282613 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 43 / 160) (mid := 42215151282613 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_69_256 :
    (749136394523 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (69 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (69 / 256 : ℚ)) ≤ (187284098631 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 10584467436411 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 69 / 256) (mid := 10584467436411 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_173_640 :
    (375379974721 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (173 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (173 / 640 : ℚ)) ≤ (750759949443 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 1698423528347 / 4000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 173 / 640) (mid := 1698423528347 / 4000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_277_1024 :
    (751165131909 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (277 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (277 / 1024 : ℚ)) ≤ (75116513191 / 100000000000 : ℚ) + angleErr := by
  have h := sinCenters_24
  refine sin_interval (mid := 2655704239027 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 277 / 1024) (mid := 2655704239027 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_25 :
    (752378981839 / 1000000000000 ≤
        2 * sinPoly (8516661334341 / 20000000000000) *
          cosPoly (8516661334341 / 20000000000000) ∧
      2 * sinPoly (8516661334341 / 20000000000000) *
          cosPoly (8516661334341 / 20000000000000) ≤
        9404737273 / 12500000000) ∧
    (753186799043 / 1000000000000 ≤
        2 * sinPoly (42644665903221 / 100000000000000) *
          cosPoly (42644665903221 / 100000000000000) ∧
      2 * sinPoly (42644665903221 / 100000000000000) *
          cosPoly (42644665903221 / 100000000000000) ≤
        188296699761 / 250000000000) ∧
    (753993481961 / 1000000000000 ≤
        2 * sinPoly (2669126570921 / 6250000000000) *
          cosPoly (2669126570921 / 6250000000000) ∧
      2 * sinPoly (2669126570921 / 6250000000000) *
          cosPoly (2669126570921 / 6250000000000) ≤
        376996740981 / 500000000000) ∧
    (188548743829 / 250000000000 ≤
        2 * sinPoly (8544272988523 / 20000000000000) *
          cosPoly (8544272988523 / 20000000000000) ∧
      2 * sinPoly (8544272988523 / 20000000000000) *
          cosPoly (8544272988523 / 20000000000000) ≤
        754194975317 / 1000000000000) ∧
    (755603440083 / 1000000000000 ≤
        2 * sinPoly (42828743597767 / 100000000000000) *
          cosPoly (42828743597767 / 100000000000000) ∧
      2 * sinPoly (42828743597767 / 100000000000000) *
          cosPoly (42828743597767 / 100000000000000) ≤
        188900860021 / 250000000000) ∧
    (378604423253 / 500000000000 ≤
        2 * sinPoly (21475731030399 / 50000000000000) *
          cosPoly (21475731030399 / 50000000000000) ∧
      2 * sinPoly (21475731030399 / 50000000000000) *
          cosPoly (21475731030399 / 50000000000000) ≤
        757208846507 / 1000000000000) ∧
    (760206681651 / 1000000000000 ≤
        2 * sinPoly (43181559178981 / 100000000000000) *
          cosPoly (43181559178981 / 100000000000000) ∧
      2 * sinPoly (43181559178981 / 100000000000000) *
          cosPoly (43181559178981 / 100000000000000) ≤
        190051670413 / 250000000000) ∧
    (950507457 / 1250000000 ≤
        2 * sinPoly (2159844949343 / 5000000000000) *
          cosPoly (2159844949343 / 5000000000000) ∧
      2 * sinPoly (2159844949343 / 5000000000000) *
          cosPoly (2159844949343 / 5000000000000) ≤
        760405965601 / 1000000000000) ∧
    (190300596371 / 250000000000 ≤
        2 * sinPoly (346066065747 / 800000000000) *
          cosPoly (346066065747 / 800000000000) ∧
      2 * sinPoly (346066065747 / 800000000000) *
          cosPoly (346066065747 / 800000000000) ≤
        152240477097 / 200000000000) ∧
    (761997659011 / 1000000000000 ≤
        2 * sinPoly (43319617449891 / 100000000000000) *
          cosPoly (43319617449891 / 100000000000000) ∧
      2 * sinPoly (43319617449891 / 100000000000000) *
          cosPoly (43319617449891 / 100000000000000) ≤
        190499414753 / 250000000000) ∧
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
    (153427782387 / 200000000000 ≤
        2 * sinPoly (43718452454741 / 100000000000000) *
          cosPoly (43718452454741 / 100000000000000) ∧
      2 * sinPoly (43718452454741 / 100000000000000) *
          cosPoly (43718452454741 / 100000000000000) ≤
        11986545499 / 15625000000) ∧
    (384159217509 / 500000000000 ≤
        2 * sinPoly (21905245651007 / 50000000000000) *
          cosPoly (21905245651007 / 50000000000000) ∧
      2 * sinPoly (21905245651007 / 50000000000000) *
          cosPoly (21905245651007 / 50000000000000) ≤
        768318435019 / 1000000000000) ∧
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
        385041418497 / 500000000000) :=
  by
  decide +kernel

theorem sinIv_347_1280 :
    (752378981839 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (347 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (347 / 1280 : ℚ)) ≤ (9404737273 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 8516661334341 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 347 / 1280) (mid := 8516661334341 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_139_512 :
    (753186799043 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (139 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (139 / 512 : ℚ)) ≤ (188296699761 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 42644665903221 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 139 / 512) (mid := 42644665903221 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_87_320 :
    (753993481961 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (87 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (87 / 320 : ℚ)) ≤ (376996740981 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 2669126570921 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 87 / 320) (mid := 2669126570921 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_557_2048 :
    (188548743829 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (557 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (557 / 2048 : ℚ)) ≤ (754194975317 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 8544272988523 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 557 / 2048) (mid := 8544272988523 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_349_1280 :
    (755603440083 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (349 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (349 / 1280 : ℚ)) ≤ (188900860021 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 42828743597767 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 349 / 1280) (mid := 42828743597767 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_35_128 :
    (378604423253 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (35 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (35 / 128 : ℚ)) ≤ (757208846507 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 21475731030399 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 35 / 128) (mid := 21475731030399 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_563_2048 :
    (760206681651 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (563 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (563 / 2048 : ℚ)) ≤ (190051670413 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 43181559178981 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 563 / 2048) (mid := 43181559178981 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_11_40 :
    (950507457 / 1250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (11 / 40 : ℚ)) ∧
      Real.sin (Real.pi * (11 / 40 : ℚ)) ≤ (760405965601 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 2159844949343 / 5000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 11 / 40) (mid := 2159844949343 / 5000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_141_512 :
    (190300596371 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (141 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (141 / 512 : ℚ)) ≤ (152240477097 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 346066065747 / 800000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 141 / 512) (mid := 346066065747 / 800000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_353_1280 :
    (761997659011 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (353 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (353 / 1280 : ℚ)) ≤ (190499414753 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 43319617449891 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 353 / 1280) (mid := 43319617449891 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_283_1024 :
    (763188417263 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (283 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (283 / 1024 : ℚ)) ≤ (47699276079 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 10852914074291 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 283 / 1024) (mid := 10852914074291 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_177_640 :
    (152716952441 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (177 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (177 / 640 : ℚ)) ≤ (381792381103 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 43442335912921 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 177 / 640) (mid := 43442335912921 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_285_1024 :
    (153427782387 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (285 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (285 / 1024 : ℚ)) ≤ (11986545499 / 15625000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 43718452454741 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 285 / 1024) (mid := 43718452454741 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_357_1280 :
    (384159217509 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (357 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (357 / 1280 : ℚ)) ≤ (768318435019 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 21905245651007 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 357 / 1280) (mid := 21905245651007 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_143_512 :
    (153820667529 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (143 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (143 / 512 : ℚ)) ≤ (384551668823 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 43871850533529 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 143 / 512) (mid := 43871850533529 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_573_2048 :
    (770082836993 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (573 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (573 / 2048 : ℚ)) ≤ (385041418497 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_25
  refine sin_interval (mid := 10987137393231 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 573 / 2048) (mid := 10987137393231 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_26 :
    (775921699043 / 1000000000000 ≤
        2 * sinPoly (44408743809289 / 100000000000000) *
          cosPoly (44408743809289 / 100000000000000) ∧
      2 * sinPoly (44408743809289 / 100000000000000) *
          cosPoly (44408743809289 / 100000000000000) ≤
        193980424761 / 250000000000) ∧
    (776888465673 / 1000000000000 ≤
        2 * sinPoly (11121360712171 / 25000000000000) *
          cosPoly (11121360712171 / 25000000000000) ∧
      2 * sinPoly (11121360712171 / 25000000000000) *
          cosPoly (11121360712171 / 25000000000000) ≤
        388444232837 / 500000000000) ∧
    (388830281429 / 500000000000 ≤
        2 * sinPoly (44546802080199 / 100000000000000) *
          cosPoly (44546802080199 / 100000000000000) ∧
      2 * sinPoly (44546802080199 / 100000000000000) *
          cosPoly (44546802080199 / 100000000000000) ≤
        777660562859 / 1000000000000) ∧
    (778816512381 / 1000000000000 ≤
        2 * sinPoly (2789927557967 / 6250000000000) *
          cosPoly (2789927557967 / 6250000000000) ∧
      2 * sinPoly (2789927557967 / 6250000000000) *
          cosPoly (2789927557967 / 6250000000000) ≤
        389408256191 / 500000000000) ∧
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
    (391897540951 / 500000000000 ≤
        2 * sinPoly (22518837966161 / 50000000000000) *
          cosPoly (22518837966161 / 50000000000000) ∧
      2 * sinPoly (22518837966161 / 50000000000000) *
          cosPoly (22518837966161 / 50000000000000) ≤
        783795081903 / 1000000000000) ∧
    (156911319431 / 200000000000 ≤
        2 * sinPoly (22549517581919 / 50000000000000) *
          cosPoly (22549517581919 / 50000000000000) ∧
      2 * sinPoly (22549517581919 / 50000000000000) *
          cosPoly (22549517581919 / 50000000000000) ≤
        196139149289 / 250000000000) ∧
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
    (792855033061 / 1000000000000 ≤
        2 * sinPoly (11443496677627 / 25000000000000) *
          cosPoly (11443496677627 / 25000000000000) ∧
      2 * sinPoly (11443496677627 / 25000000000000) *
          cosPoly (11443496677627 / 25000000000000) ≤
        396427516531 / 500000000000) ∧
    (396987738777 / 500000000000 ≤
        2 * sinPoly (45866025557781 / 100000000000000) *
          cosPoly (45866025557781 / 100000000000000) ∧
      2 * sinPoly (45866025557781 / 100000000000000) *
          cosPoly (45866025557781 / 100000000000000) ≤
        158795095511 / 200000000000) :=
  by
  decide +kernel

theorem sinIv_579_2048 :
    (775921699043 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (579 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (579 / 2048 : ℚ)) ≤ (193980424761 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 44408743809289 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 579 / 2048) (mid := 44408743809289 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_145_512 :
    (776888465673 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (145 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (145 / 512 : ℚ)) ≤ (388444232837 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 11121360712171 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 145 / 512) (mid := 11121360712171 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_363_1280 :
    (388830281429 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (363 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (363 / 1280 : ℚ)) ≤ (777660562859 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 44546802080199 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 363 / 1280) (mid := 44546802080199 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_291_1024 :
    (778816512381 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (291 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (291 / 1024 : ℚ)) ≤ (389408256191 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 2789927557967 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 291 / 1024) (mid := 2789927557967 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_183_640 :
    (3911342557 / 5000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (183 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (183 / 640 : ℚ)) ≤ (782268511401 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 11228739367323 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 183 / 640) (mid := 11228739367323 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_293_1024 :
    (391325298083 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (293 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (293 / 1024 : ℚ)) ≤ (782650596167 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 44945637085049 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 293 / 1024) (mid := 44945637085049 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_367_1280 :
    (391897540951 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (367 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (367 / 1280 : ℚ)) ≤ (783795081903 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 22518837966161 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 367 / 1280) (mid := 22518837966161 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_147_512 :
    (156911319431 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (147 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (147 / 512 : ℚ)) ≤ (196139149289 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 22549517581919 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 147 / 512) (mid := 22549517581919 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_589_2048 :
    (196376707391 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (589 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (589 / 2048 : ℚ)) ≤ (157101365913 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 1411741693851 / 3125000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 589 / 2048) (mid := 1411741693851 / 3125000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_37_128 :
    (394173213813 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (37 / 128 : ℚ)) ∧
      Real.sin (Real.pi * (37 / 128 : ℚ)) ≤ (788346427627 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 9081166264283 / 20000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 37 / 128) (mid := 9081166264283 / 20000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_371_1280 :
    (98731757143 / 125000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (371 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (371 / 1280 : ℚ)) ≤ (157970811429 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 22764274892223 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 371 / 1280) (mid := 22764274892223 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_595_2048 :
    (791169330217 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (595 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (595 / 2048 : ℚ)) ≤ (395584665109 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 22817964219799 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 595 / 2048) (mid := 22817964219799 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_93_320 :
    (1236495201 / 1562500000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (93 / 320 : ℚ)) ∧
      Real.sin (Real.pi * (93 / 320 : ℚ)) ≤ (791356928641 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 45651268247477 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 93 / 320) (mid := 45651268247477 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_149_512 :
    (7921065773 / 10000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (149 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (149 / 512 : ℚ)) ≤ (792106577301 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 2857039217437 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 149 / 512) (mid := 2857039217437 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_373_1280 :
    (792855033061 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (373 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (373 / 1280 : ℚ)) ≤ (396427516531 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 11443496677627 / 25000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 373 / 1280) (mid := 11443496677627 / 25000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_299_1024 :
    (396987738777 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (299 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (299 / 1024 : ℚ)) ≤ (158795095511 / 200000000000 : ℚ) + angleErr := by
  have h := sinCenters_26
  refine sin_interval (mid := 45866025557781 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 299 / 1024) (mid := 45866025557781 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sinCenters_27 :
    (397174180691 / 500000000000 ≤
        2 * sinPoly (22948352586769 / 50000000000000) *
          cosPoly (22948352586769 / 50000000000000) ∧
      2 * sinPoly (22948352586769 / 50000000000000) *
          cosPoly (22948352586769 / 50000000000000) ≤
        794348361383 / 1000000000000) ∧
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
        797320653773 / 1000000000000) ∧
    (797690840943 / 1000000000000 ≤
        2 * sinPoly (23086410857679 / 50000000000000) *
          cosPoly (23086410857679 / 50000000000000) ∧
      2 * sinPoly (23086410857679 / 50000000000000) *
          cosPoly (23086410857679 / 50000000000000) ≤
        49855677559 / 62500000000) ∧
    (12481243749 / 15625000000 ≤
        2 * sinPoly (46264860562631 / 100000000000000) *
          cosPoly (46264860562631 / 100000000000000) ∧
      2 * sinPoly (46264860562631 / 100000000000000) *
          cosPoly (46264860562631 / 100000000000000) ≤
        798799599937 / 1000000000000) ∧
    (799537269107 / 1000000000000 ≤
        2 * sinPoly (23163109897073 / 50000000000000) *
          cosPoly (23163109897073 / 50000000000000) ∧
      2 * sinPoly (23163109897073 / 50000000000000) *
          cosPoly (23163109897073 / 50000000000000) ≤
        199884317277 / 250000000000) ∧
    (50028603887 / 62500000000 ≤
        2 * sinPoly (46402918833541 / 100000000000000) *
          cosPoly (46402918833541 / 100000000000000) ∧
      2 * sinPoly (46402918833541 / 100000000000000) *
          cosPoly (46402918833541 / 100000000000000) ≤
        800457662193 / 1000000000000) ∧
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
    (807571917039 / 1000000000000 ≤
        2 * sinPoly (2937573208801 / 6250000000000) *
          cosPoly (2937573208801 / 6250000000000) ∧
      2 * sinPoly (2937573208801 / 6250000000000) *
          cosPoly (2937573208801 / 6250000000000) ≤
        10094648963 / 12500000000) ∧
    (202164045397 / 250000000000 ≤
        2 * sinPoly (47093210188089 / 100000000000000) *
          cosPoly (47093210188089 / 100000000000000) ∧
      2 * sinPoly (47093210188089 / 100000000000000) *
          cosPoly (47093210188089 / 100000000000000) ≤
        808656181589 / 1000000000000) ∧
    (404508497187 / 500000000000 ≤
        2 * sinPoly (47123889803847 / 100000000000000) *
          cosPoly (47123889803847 / 100000000000000) ∧
      2 * sinPoly (47123889803847 / 100000000000000) *
          cosPoly (47123889803847 / 100000000000000) ≤
        1294427191 / 1600000000) ∧
    (202614299563 / 250000000000 ≤
        2 * sinPoly (23623304133439 / 50000000000000) *
          cosPoly (23623304133439 / 50000000000000) ∧
      2 * sinPoly (23623304133439 / 50000000000000) *
          cosPoly (23623304133439 / 50000000000000) ≤
        810457198253 / 1000000000000) ∧
    (202973129999 / 250000000000 ≤
        2 * sinPoly (47369326729909 / 100000000000000) *
          cosPoly (47369326729909 / 100000000000000) ∧
      2 * sinPoly (47369326729909 / 100000000000000) *
          cosPoly (47369326729909 / 100000000000000) ≤
        811892519997 / 1000000000000) ∧
    (162450117317 / 200000000000 ≤
        2 * sinPoly (23700003172833 / 50000000000000) *
          cosPoly (23700003172833 / 50000000000000) ∧
      2 * sinPoly (23700003172833 / 50000000000000) *
          cosPoly (23700003172833 / 50000000000000) ≤
        406125293293 / 500000000000) ∧
    (10166536887 / 12500000000 ≤
        2 * sinPoly (47492045192939 / 100000000000000) *
          cosPoly (47492045192939 / 100000000000000) ∧
      2 * sinPoly (47492045192939 / 100000000000000) *
          cosPoly (47492045192939 / 100000000000000) ≤
        813322950961 / 1000000000000) :=
  by
  decide +kernel

theorem sinIv_187_640 :
    (397174180691 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (187 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (187 / 640 : ℚ)) ≤ (794348361383 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 22948352586769 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 187 / 640) (mid := 22948352586769 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.1.1
  · exact h.1.2

theorem sinIv_75_256 :
    (24869903269 / 31250000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (75 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (75 / 256 : ℚ)) ≤ (795836904609 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 46019423636569 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 75 / 256) (mid := 46019423636569 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.1.1
  · exact h.2.1.2

theorem sinIv_47_160 :
    (199330163443 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (47 / 160 : ℚ)) ∧
      Real.sin (Real.pi * (47 / 160 : ℚ)) ≤ (797320653773 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 115355355249 / 250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 47 / 160) (mid := 115355355249 / 250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.1.1
  · exact h.2.2.1.2

theorem sinIv_301_1024 :
    (797690840943 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (301 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (301 / 1024 : ℚ)) ≤ (49855677559 / 62500000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 23086410857679 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 301 / 1024) (mid := 23086410857679 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.1.1
  · exact h.2.2.2.1.2

theorem sinIv_377_1280 :
    (12481243749 / 15625000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (377 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (377 / 1280 : ℚ)) ≤ (798799599937 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 46264860562631 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 377 / 1280) (mid := 46264860562631 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.2.1.2

theorem sinIv_151_512 :
    (799537269107 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (151 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (151 / 512 : ℚ)) ≤ (199884317277 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 23163109897073 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 151 / 512) (mid := 23163109897073 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.1.2

theorem sinIv_605_2048 :
    (50028603887 / 62500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (605 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (605 / 2048 : ℚ)) ≤ (800457662193 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 46402918833541 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 605 / 2048) (mid := 46402918833541 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.1.2

theorem sinIv_611_2048 :
    (805940390571 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (611 / 2048 : ℚ)) ∧
      Real.sin (Real.pi * (611 / 2048 : ℚ)) ≤ (201485097643 / 250000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 23431556534953 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 611 / 2048) (mid := 23431556534953 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.1.2

theorem sinIv_153_512 :
    (806847553543 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (153 / 512 : ℚ)) ∧
      Real.sin (Real.pi * (153 / 512 : ℚ)) ≤ (100855944193 / 125000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 46939812109301 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 153 / 512) (mid := 46939812109301 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.1.2

theorem sinIv_383_1280 :
    (807571917039 / 1000000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (383 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (383 / 1280 : ℚ)) ≤ (10094648963 / 12500000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 2937573208801 / 6250000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 383 / 1280) (mid := 2937573208801 / 6250000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_307_1024 :
    (202164045397 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (307 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (307 / 1024 : ℚ)) ≤ (808656181589 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 47093210188089 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 307 / 1024) (mid := 47093210188089 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_3_10 :
    (404508497187 / 500000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (3 / 10 : ℚ)) ∧
      Real.sin (Real.pi * (3 / 10 : ℚ)) ≤ (1294427191 / 1600000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 47123889803847 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 3 / 10) (mid := 47123889803847 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_77_256 :
    (202614299563 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (77 / 256 : ℚ)) ∧
      Real.sin (Real.pi * (77 / 256 : ℚ)) ≤ (810457198253 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 23623304133439 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 77 / 256) (mid := 23623304133439 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_193_640 :
    (202973129999 / 250000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (193 / 640 : ℚ)) ∧
      Real.sin (Real.pi * (193 / 640 : ℚ)) ≤ (811892519997 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 47369326729909 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 193 / 640) (mid := 47369326729909 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_309_1024 :
    (162450117317 / 200000000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (309 / 1024 : ℚ)) ∧
      Real.sin (Real.pi * (309 / 1024 : ℚ)) ≤ (406125293293 / 500000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 23700003172833 / 50000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 309 / 1024) (mid := 23700003172833 / 50000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

theorem sinIv_387_1280 :
    (10166536887 / 12500000000 : ℚ) - angleErr ≤ Real.sin (Real.pi * (387 / 1280 : ℚ)) ∧
      Real.sin (Real.pi * (387 / 1280 : ℚ)) ≤ (813322950961 / 1000000000000 : ℚ) + angleErr := by
  have h := sinCenters_27
  refine sin_interval (mid := 47492045192939 / 100000000000000) ?_ ?_ ?_
  · simpa [angleErr] using
      (sin_pi_double
        (t := 387 / 1280) (mid := 47492045192939 / 100000000000000)
        (δ := 1 / 100000000000000)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [piLo]) (by norm_num [piHi]))
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end BotgeLean
