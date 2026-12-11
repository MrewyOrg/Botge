/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module
public import BotgeLean.Kernel73B
public import BotgeLean.Kernel73C
public import BotgeLean.Kernel73D
public import BotgeLean.Kernel73Lo
public import BotgeLean.KernelW7_0
public import BotgeLean.KernelW7_1
public import Mathlib.Tactic.IntervalCases
/-!
# Fejer bounds used for acceptance at `(9, 7, 3)`
-/
namespace BotgeLean
@[expose] public section

def lo97 : ℕ → ℚ
  | 0 => 7368530453 / 10000000000
  | 1 => 676756131 / 5000000000
  | 2 => 114799433 / 5000000000
  | 3 => 11387643 / 1250000000
  | 4 => 48574267 / 10000000000
  | 5 => 30154147 / 10000000000
  | 6 => 4108951 / 2000000000
  | 7 => 14906789 / 10000000000
  | 8 => 11319067 / 10000000000
  | 9 => 4447927 / 5000000000
  | 10 => 7182783 / 10000000000
  | 11 => 1481819 / 2500000000
  | 12 => 4979827 / 10000000000
  | 13 => 2123681 / 5000000000
  | 14 => 917369 / 2500000000
  | 15 => 1602793 / 5000000000
  | 16 => 565521 / 2000000000
  | 17 => 628899 / 2500000000
  | 18 => 140943 / 625000000
  | 19 => 2035373 / 10000000000
  | 20 => 231049 / 1250000000
  | 21 => 1687983 / 10000000000
  | 22 => 1549371 / 10000000000
  | 23 => 1428809 / 10000000000
  | 24 => 661661 / 5000000000
  | 25 => 1230529 / 10000000000
  | 26 => 2297 / 20000000
  | 27 => 1075661 / 10000000000
  | 28 => 505359 / 5000000000
  | 29 => 238149 / 2500000000
  | 30 => 2251 / 25000000
  | 31 => 42669 / 500000000
  | 32 => 810901 / 10000000000
  | 33 => 96553 / 1250000000
  | 34 => 737489 / 10000000000
  | 35 => 705703 / 10000000000
  | 36 => 27069 / 400000000
  | 37 => 81283 / 1250000000
  | 38 => 125213 / 2000000000
  | 39 => 120781 / 2000000000
  | 40 => 583593 / 10000000000
  | 41 => 564957 / 10000000000
  | 42 => 547849 / 10000000000
  | 43 => 532137 / 10000000000
  | 44 => 517707 / 10000000000
  | 45 => 100891 / 2000000000
  | 46 => 492291 / 10000000000
  | 47 => 240567 / 5000000000
  | 48 => 470913 / 10000000000
  | 49 => 92313 / 2000000000
  | 50 => 56629 / 1250000000
  | 51 => 89053 / 2000000000
  | 52 => 438219 / 10000000000
  | 53 => 86371 / 2000000000
  | 54 => 213069 / 5000000000
  | 55 => 210519 / 5000000000
  | 56 => 416527 / 10000000000
  | 57 => 412583 / 10000000000
  | 58 => 81837 / 2000000000
  | 59 => 101579 / 2500000000
  | 60 => 403963 / 10000000000
  | 61 => 6283 / 156250000
  | 62 => 100189 / 2500000000
  | 63 => 399887 / 10000000000
  | 64 => 399501 / 10000000000
  | 65 => 199799 / 5000000000
  | 66 => 25011 / 625000000
  | 67 => 401239 / 10000000000
  | 68 => 50349 / 1250000000
  | 69 => 404843 / 10000000000
  | 70 => 407401 / 10000000000
  | 71 => 5131 / 125000000
  | 72 => 207047 / 5000000000
  | 73 => 209131 / 5000000000
  | 74 => 211503 / 5000000000
  | 75 => 428349 / 10000000000
  | 76 => 434321 / 10000000000
  | 77 => 440953 / 10000000000
  | 78 => 224141 / 5000000000
  | 79 => 9127 / 200000000
  | 80 => 465203 / 10000000000
  | 81 => 237447 / 5000000000
  | 82 => 485481 / 10000000000
  | 83 => 62129 / 1250000000
  | 84 => 509621 / 10000000000
  | 85 => 130833 / 2500000000
  | 86 => 269131 / 5000000000
  | 87 => 554517 / 10000000000
  | 88 => 28611 / 500000000
  | 89 => 591507 / 10000000000
  | 90 => 612537 / 10000000000
  | 91 => 19859 / 312500000
  | 92 => 165141 / 2500000000
  | 93 => 687999 / 10000000000
  | 94 => 359031 / 5000000000
  | 95 => 93883 / 1250000000
  | 96 => 393683 / 5000000000
  | 97 => 103423 / 1250000000
  | 98 => 87161 / 1000000000
  | 99 => 460309 / 5000000000
  | 100 => 975087 / 10000000000
  | 101 => 1035821 / 10000000000
  | 102 => 1103783 / 10000000000
  | 103 => 36879 / 312500000
  | 104 => 79141 / 625000000
  | 105 => 42621 / 312500000
  | 106 => 1475073 / 10000000000
  | 107 => 80123 / 500000000
  | 108 => 174929 / 1000000000
  | 109 => 1919687 / 10000000000
  | 110 => 2118929 / 10000000000
  | 111 => 470773 / 2000000000
  | 112 => 658377 / 2500000000
  | 113 => 296991 / 1000000000
  | 114 => 84487 / 250000000
  | 115 => 3885019 / 10000000000
  | 116 => 1129741 / 2500000000
  | 117 => 1332179 / 2500000000
  | 118 => 3192879 / 5000000000
  | 119 => 3900993 / 5000000000
  | 120 => 9760571 / 10000000000
  | 121 => 125783 / 100000000
  | 122 => 16842183 / 10000000000
  | 123 => 11870931 / 5000000000
  | 124 => 35999101 / 10000000000
  | 125 => 3051459 / 500000000
  | 126 => 125493501 / 10000000000
  | 127 => 392533043 / 10000000000
  | _ => 0

def hi97 : ℕ → ℚ
  | 0 => 7368530457 / 10000000000
  | 1 => 1353512263 / 10000000000
  | 2 => 229598867 / 10000000000
  | 3 => 18220229 / 2000000000
  | 4 => 12143567 / 2500000000
  | 5 => 7538537 / 2500000000
  | 6 => 5136189 / 2500000000
  | 7 => 1490679 / 1000000000
  | 8 => 2829767 / 2500000000
  | 9 => 1779171 / 2000000000
  | 10 => 112231 / 156250000
  | 11 => 5927277 / 10000000000
  | 12 => 1244957 / 2500000000
  | 13 => 4247363 / 10000000000
  | 14 => 3669477 / 10000000000
  | 15 => 3205587 / 10000000000
  | 16 => 1413803 / 5000000000
  | 17 => 2515597 / 10000000000
  | 18 => 2255089 / 10000000000
  | 19 => 1017687 / 5000000000
  | 20 => 1848393 / 10000000000
  | 21 => 105499 / 625000000
  | 22 => 387343 / 2500000000
  | 23 => 142881 / 1000000000
  | 24 => 1323323 / 10000000000
  | 25 => 123053 / 1000000000
  | 26 => 1148501 / 10000000000
  | 27 => 537831 / 5000000000
  | 28 => 1010719 / 10000000000
  | 29 => 952597 / 10000000000
  | 30 => 900401 / 10000000000
  | 31 => 853381 / 10000000000
  | 32 => 405451 / 5000000000
  | 33 => 30897 / 400000000
  | 34 => 73749 / 1000000000
  | 35 => 88213 / 1250000000
  | 36 => 338363 / 5000000000
  | 37 => 130053 / 2000000000
  | 38 => 313033 / 5000000000
  | 39 => 301953 / 5000000000
  | 40 => 291797 / 5000000000
  | 41 => 282479 / 5000000000
  | 42 => 10957 / 200000000
  | 43 => 266069 / 5000000000
  | 44 => 129427 / 2500000000
  | 45 => 63057 / 1250000000
  | 46 => 123073 / 2500000000
  | 47 => 96227 / 2000000000
  | 48 => 235457 / 5000000000
  | 49 => 230783 / 5000000000
  | 50 => 453033 / 10000000000
  | 51 => 222633 / 5000000000
  | 52 => 21911 / 500000000
  | 53 => 26991 / 625000000
  | 54 => 426139 / 10000000000
  | 55 => 421039 / 10000000000
  | 56 => 26033 / 625000000
  | 57 => 51573 / 1250000000
  | 58 => 204593 / 5000000000
  | 59 => 406317 / 10000000000
  | 60 => 100991 / 2500000000
  | 61 => 402113 / 10000000000
  | 62 => 400757 / 10000000000
  | 63 => 24993 / 625000000
  | 64 => 199751 / 5000000000
  | 65 => 399599 / 10000000000
  | 66 => 400177 / 10000000000
  | 67 => 10031 / 250000000
  | 68 => 402793 / 10000000000
  | 69 => 101211 / 2500000000
  | 70 => 203701 / 5000000000
  | 71 => 410481 / 10000000000
  | 72 => 82819 / 2000000000
  | 73 => 418263 / 10000000000
  | 74 => 423007 / 10000000000
  | 75 => 8567 / 200000000
  | 76 => 217161 / 5000000000
  | 77 => 220477 / 5000000000
  | 78 => 448283 / 10000000000
  | 79 => 456351 / 10000000000
  | 80 => 116301 / 2500000000
  | 81 => 94979 / 2000000000
  | 82 => 242741 / 5000000000
  | 83 => 497033 / 10000000000
  | 84 => 254811 / 5000000000
  | 85 => 523333 / 10000000000
  | 86 => 538263 / 10000000000
  | 87 => 277259 / 5000000000
  | 88 => 572221 / 10000000000
  | 89 => 147877 / 2500000000
  | 90 => 306269 / 5000000000
  | 91 => 635489 / 10000000000
  | 92 => 132113 / 2000000000
  | 93 => 43 / 625000
  | 94 => 718063 / 10000000000
  | 95 => 150213 / 2000000000
  | 96 => 787367 / 10000000000
  | 97 => 165477 / 2000000000
  | 98 => 871611 / 10000000000
  | 99 => 920619 / 10000000000
  | 100 => 60943 / 625000000
  | 101 => 517911 / 5000000000
  | 102 => 137973 / 1250000000
  | 103 => 1180129 / 10000000000
  | 104 => 1266257 / 10000000000
  | 105 => 1363873 / 10000000000
  | 106 => 737537 / 5000000000
  | 107 => 1602461 / 10000000000
  | 108 => 1749291 / 10000000000
  | 109 => 239961 / 1250000000
  | 110 => 211893 / 1000000000
  | 111 => 1176933 / 5000000000
  | 112 => 2633509 / 10000000000
  | 113 => 2969911 / 10000000000
  | 114 => 3379481 / 10000000000
  | 115 => 194251 / 500000000
  | 116 => 903793 / 2000000000
  | 117 => 5328717 / 10000000000
  | 118 => 6385759 / 10000000000
  | 119 => 7801987 / 10000000000
  | 120 => 2440143 / 2500000000
  | 121 => 12578301 / 10000000000
  | 122 => 2105273 / 1250000000
  | 123 => 23741863 / 10000000000
  | 124 => 17999551 / 5000000000
  | 125 => 61029181 / 10000000000
  | 126 => 62746751 / 5000000000
  | 127 => 98133261 / 2500000000
  | _ => 0

theorem lo_le (d : ℕ) (hd : d < 128) :
    (lo97 d : ℝ) ≤ fejer 128 ((d : ℝ) - (3 / 10 : ℝ)) := by
  interval_cases d
  · rw [Nat.cast_zero]; rw [show lo97 0 = 7368530453 / 10000000000 by rfl]
    rw [show ((7368530453 / 10000000000 : ℚ) : ℝ) = (7368530453 / 10000000000 : ℝ) by norm_num]
    exact fejer_128_3_0.1
  · rw [Nat.cast_one]; rw [show lo97 1 = 676756131 / 5000000000 by rfl]
    rw [show ((676756131 / 5000000000 : ℚ) : ℝ) = (676756131 / 5000000000 : ℝ) by norm_num]
    exact fejer_128_3_1.1
  · simp only [Nat.cast_ofNat]; rw [show lo97 2 = 114799433 / 5000000000 by rfl]
    rw [show ((114799433 / 5000000000 : ℚ) : ℝ) = (114799433 / 5000000000 : ℝ) by norm_num]
    exact fejer_128_3_2.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 3 = 11387643 / 1250000000 by rfl]; exact fejer_128_3_3.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 4 = 48574267 / 10000000000 by rfl]; exact fejer_128_3_4.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 5 = 30154147 / 10000000000 by rfl]; exact fejer_128_3_5.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 6 = 4108951 / 2000000000 by rfl]; exact fejer_128_3_6.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 7 = 14906789 / 10000000000 by rfl]; exact fejer_128_3_7.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 8 = 11319067 / 10000000000 by rfl]; exact fejer_128_3_8.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 9 = 4447927 / 5000000000 by rfl]; exact fejer_128_3_9.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 10 = 7182783 / 10000000000 by rfl]; exact fejer_128_3_10.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 11 = 1481819 / 2500000000 by rfl]; exact fejer_128_3_11.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 12 = 4979827 / 10000000000 by rfl]; exact fejer_128_3_12.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 13 = 2123681 / 5000000000 by rfl]; exact fejer_128_3_13.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 14 = 917369 / 2500000000 by rfl]; exact fejer_128_3_14.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 15 = 1602793 / 5000000000 by rfl]; exact fejer_128_3_15.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 16 = 565521 / 2000000000 by rfl]; exact fejer_128_3_16.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 17 = 628899 / 2500000000 by rfl]; exact fejer_128_3_17.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 18 = 140943 / 625000000 by rfl]; exact fejer_128_3_18.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 19 = 2035373 / 10000000000 by rfl]; exact fejer_128_3_19.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 20 = 231049 / 1250000000 by rfl]; exact fejer_128_3_20.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 21 = 1687983 / 10000000000 by rfl]; exact fejer_128_3_21.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 22 = 1549371 / 10000000000 by rfl]; exact fejer_128_3_22.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 23 = 1428809 / 10000000000 by rfl]; exact fejer_128_3_23.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 24 = 661661 / 5000000000 by rfl]; exact fejer_128_3_24.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 25 = 1230529 / 10000000000 by rfl]; exact fejer_128_3_25.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 26 = 2297 / 20000000 by rfl]; exact fejer_128_3_26.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 27 = 1075661 / 10000000000 by rfl]; exact fejer_128_3_27.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 28 = 505359 / 5000000000 by rfl]; exact fejer_128_3_28.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 29 = 238149 / 2500000000 by rfl]; exact fejer_128_3_29.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 30 = 2251 / 25000000 by rfl]; exact fejer_128_3_30.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 31 = 42669 / 500000000 by rfl]; exact fejer_128_3_31.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 32 = 810901 / 10000000000 by rfl]; exact fejer_128_3_32.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 33 = 96553 / 1250000000 by rfl]; exact fejer_128_3_33.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 34 = 737489 / 10000000000 by rfl]; exact fejer_128_3_34.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 35 = 705703 / 10000000000 by rfl]; exact fejer_128_3_35.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 36 = 27069 / 400000000 by rfl]; exact fejer_128_3_36.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 37 = 81283 / 1250000000 by rfl]; exact fejer_128_3_37.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 38 = 125213 / 2000000000 by rfl]; exact fejer_128_3_38.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 39 = 120781 / 2000000000 by rfl]; exact fejer_128_3_39.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 40 = 583593 / 10000000000 by rfl]; exact fejer_128_3_40.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 41 = 564957 / 10000000000 by rfl]; exact fejer_128_3_41.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 42 = 547849 / 10000000000 by rfl]; exact fejer_128_3_42.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 43 = 532137 / 10000000000 by rfl]; exact fejer_128_3_43.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 44 = 517707 / 10000000000 by rfl]; exact fejer_128_3_44.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 45 = 100891 / 2000000000 by rfl]; exact fejer_128_3_45.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 46 = 492291 / 10000000000 by rfl]; exact fejer_128_3_46.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 47 = 240567 / 5000000000 by rfl]; exact fejer_128_3_47.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 48 = 470913 / 10000000000 by rfl]; exact fejer_128_3_48.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 49 = 92313 / 2000000000 by rfl]; exact fejer_128_3_49.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 50 = 56629 / 1250000000 by rfl]; exact fejer_128_3_50.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 51 = 89053 / 2000000000 by rfl]; exact fejer_128_3_51.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 52 = 438219 / 10000000000 by rfl]; exact fejer_128_3_52.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 53 = 86371 / 2000000000 by rfl]; exact fejer_128_3_53.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 54 = 213069 / 5000000000 by rfl]; exact fejer_128_3_54.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 55 = 210519 / 5000000000 by rfl]; exact fejer_128_3_55.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 56 = 416527 / 10000000000 by rfl]; exact fejer_128_3_56.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 57 = 412583 / 10000000000 by rfl]; exact fejer_128_3_57.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 58 = 81837 / 2000000000 by rfl]; exact fejer_128_3_58.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 59 = 101579 / 2500000000 by rfl]; exact fejer_128_3_59.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 60 = 403963 / 10000000000 by rfl]; exact fejer_128_3_60.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 61 = 6283 / 156250000 by rfl]; exact fejer_128_3_61.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 62 = 100189 / 2500000000 by rfl]; exact fejer_128_3_62.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 63 = 399887 / 10000000000 by rfl]; exact fejer_128_3_63.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 64 = 399501 / 10000000000 by rfl]; exact fejer_128_3_64.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 65 = 199799 / 5000000000 by rfl]; exact fejer_128_3_65.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 66 = 25011 / 625000000 by rfl]; exact fejer_128_3_66.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 67 = 401239 / 10000000000 by rfl]; exact fejer_128_3_67.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 68 = 50349 / 1250000000 by rfl]; exact fejer_128_3_68.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 69 = 404843 / 10000000000 by rfl]; exact fejer_128_3_69.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 70 = 407401 / 10000000000 by rfl]; exact fejer_128_3_70.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 71 = 5131 / 125000000 by rfl]; exact fejer_128_3_71.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 72 = 207047 / 5000000000 by rfl]; exact fejer_128_3_72.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 73 = 209131 / 5000000000 by rfl]; exact fejer_128_3_73.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 74 = 211503 / 5000000000 by rfl]; exact fejer_128_3_74.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 75 = 428349 / 10000000000 by rfl]; exact fejer_128_3_75.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 76 = 434321 / 10000000000 by rfl]; exact fejer_128_3_76.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 77 = 440953 / 10000000000 by rfl]; exact fejer_128_3_77.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 78 = 224141 / 5000000000 by rfl]; exact fejer_128_3_78.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 79 = 9127 / 200000000 by rfl]; exact fejer_128_3_79.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 80 = 465203 / 10000000000 by rfl]; exact fejer_128_3_80.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 81 = 237447 / 5000000000 by rfl]; exact fejer_128_3_81.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 82 = 485481 / 10000000000 by rfl]; exact fejer_128_3_82.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 83 = 62129 / 1250000000 by rfl]; exact fejer_128_3_83.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 84 = 509621 / 10000000000 by rfl]; exact fejer_128_3_84.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 85 = 130833 / 2500000000 by rfl]; exact fejer_128_3_85.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 86 = 269131 / 5000000000 by rfl]; exact fejer_128_3_86.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 87 = 554517 / 10000000000 by rfl]; exact fejer_128_3_87.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 88 = 28611 / 500000000 by rfl]; exact fejer_128_3_88.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 89 = 591507 / 10000000000 by rfl]; exact fejer_128_3_89.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 90 = 612537 / 10000000000 by rfl]; exact fejer_128_3_90.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 91 = 19859 / 312500000 by rfl]; exact fejer_128_3_91.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 92 = 165141 / 2500000000 by rfl]; exact fejer_128_3_92.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 93 = 687999 / 10000000000 by rfl]; exact fejer_128_3_93.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 94 = 359031 / 5000000000 by rfl]; exact fejer_128_3_94.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 95 = 93883 / 1250000000 by rfl]; exact fejer_128_3_95.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 96 = 393683 / 5000000000 by rfl]; exact fejer_128_3_96.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 97 = 103423 / 1250000000 by rfl]; exact fejer_128_3_97.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 98 = 87161 / 1000000000 by rfl]; exact fejer_128_3_98.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 99 = 460309 / 5000000000 by rfl]; exact fejer_128_3_99.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 100 = 975087 / 10000000000 by rfl]; exact fejer_128_3_100.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 101 = 1035821 / 10000000000 by rfl]; exact fejer_128_3_101.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 102 = 1103783 / 10000000000 by rfl]; exact fejer_128_3_102.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 103 = 36879 / 312500000 by rfl]; exact fejer_128_3_103.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 104 = 79141 / 625000000 by rfl]; exact fejer_128_3_104.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 105 = 42621 / 312500000 by rfl]; exact fejer_128_3_105.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 106 = 1475073 / 10000000000 by rfl]; exact fejer_128_3_106.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 107 = 80123 / 500000000 by rfl]; exact fejer_128_3_107.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 108 = 174929 / 1000000000 by rfl]; exact fejer_128_3_108.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 109 = 1919687 / 10000000000 by rfl]; exact fejer_128_3_109.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 110 = 2118929 / 10000000000 by rfl]; exact fejer_128_3_110.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 111 = 470773 / 2000000000 by rfl]; exact fejer_128_3_111.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 112 = 658377 / 2500000000 by rfl]; exact fejer_128_3_112.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 113 = 296991 / 1000000000 by rfl]; exact fejer_128_3_113.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 114 = 84487 / 250000000 by rfl]; exact fejer_128_3_114.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 115 = 3885019 / 10000000000 by rfl]; exact fejer_128_3_115.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 116 = 1129741 / 2500000000 by rfl]; exact fejer_128_3_116.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 117 = 1332179 / 2500000000 by rfl]; exact fejer_128_3_117.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 118 = 3192879 / 5000000000 by rfl]; exact fejer_128_3_118.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 119 = 3900993 / 5000000000 by rfl]; exact fejer_128_3_119.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 120 = 9760571 / 10000000000 by rfl]; exact fejer_128_3_120.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 121 = 125783 / 100000000 by rfl]; exact fejer_128_3_121.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 122 = 16842183 / 10000000000 by rfl]; exact fejer_128_3_122.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 123 = 11870931 / 5000000000 by rfl]; exact fejer_128_3_123.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 124 = 35999101 / 10000000000 by rfl]; exact fejer_128_3_124.1
  · simp only [Nat.cast_ofNat]
    rw [show lo97 125 = 3051459 / 500000000 by rfl]; exact fejer_128_3_125.1
  · simp only [Nat.cast_ofNat]; rw [show lo97 126 = 125493501 / 10000000000 by rfl]
    rw [show ((125493501 / 10000000000 : ℚ) : ℝ) = (125493501 / 10000000000 : ℝ) by norm_num]
    exact fejer_128_3_126.1
  · simp only [Nat.cast_ofNat]; rw [show lo97 127 = 392533043 / 10000000000 by rfl]
    rw [show ((392533043 / 10000000000 : ℚ) : ℝ) = (392533043 / 10000000000 : ℝ) by norm_num]
    exact fejer_128_3_127.1

theorem hi_le (d : ℕ) (hd : d < 128) :
    fejer 128 ((d : ℝ) - (3 / 10 : ℝ)) ≤ (hi97 d : ℝ) := by
  interval_cases d
  · rw [Nat.cast_zero]; rw [show hi97 0 = 7368530457 / 10000000000 by rfl]
    rw [show ((7368530457 / 10000000000 : ℚ) : ℝ) = (7368530457 / 10000000000 : ℝ) by norm_num]
    exact fejer_128_3_0.2
  · rw [Nat.cast_one]; rw [show hi97 1 = 1353512263 / 10000000000 by rfl]
    rw [show ((1353512263 / 10000000000 : ℚ) : ℝ) = (1353512263 / 10000000000 : ℝ) by norm_num]
    exact fejer_128_3_1.2
  · simp only [Nat.cast_ofNat]; rw [show hi97 2 = 229598867 / 10000000000 by rfl]
    rw [show ((229598867 / 10000000000 : ℚ) : ℝ) = (229598867 / 10000000000 : ℝ) by norm_num]
    exact fejer_128_3_2.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 3 = 18220229 / 2000000000 by rfl]; exact fejer_128_3_3.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 4 = 12143567 / 2500000000 by rfl]; exact fejer_128_3_4.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 5 = 7538537 / 2500000000 by rfl]; exact fejer_128_3_5.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 6 = 5136189 / 2500000000 by rfl]; exact fejer_128_3_6.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 7 = 1490679 / 1000000000 by rfl]; exact fejer_128_3_7.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 8 = 2829767 / 2500000000 by rfl]; exact fejer_128_3_8.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 9 = 1779171 / 2000000000 by rfl]; exact fejer_128_3_9.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 10 = 112231 / 156250000 by rfl]; exact fejer_128_3_10.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 11 = 5927277 / 10000000000 by rfl]; exact fejer_128_3_11.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 12 = 1244957 / 2500000000 by rfl]; exact fejer_128_3_12.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 13 = 4247363 / 10000000000 by rfl]; exact fejer_128_3_13.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 14 = 3669477 / 10000000000 by rfl]; exact fejer_128_3_14.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 15 = 3205587 / 10000000000 by rfl]; exact fejer_128_3_15.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 16 = 1413803 / 5000000000 by rfl]; exact fejer_128_3_16.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 17 = 2515597 / 10000000000 by rfl]; exact fejer_128_3_17.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 18 = 2255089 / 10000000000 by rfl]; exact fejer_128_3_18.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 19 = 1017687 / 5000000000 by rfl]; exact fejer_128_3_19.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 20 = 1848393 / 10000000000 by rfl]; exact fejer_128_3_20.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 21 = 105499 / 625000000 by rfl]; exact fejer_128_3_21.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 22 = 387343 / 2500000000 by rfl]; exact fejer_128_3_22.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 23 = 142881 / 1000000000 by rfl]; exact fejer_128_3_23.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 24 = 1323323 / 10000000000 by rfl]; exact fejer_128_3_24.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 25 = 123053 / 1000000000 by rfl]; exact fejer_128_3_25.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 26 = 1148501 / 10000000000 by rfl]; exact fejer_128_3_26.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 27 = 537831 / 5000000000 by rfl]; exact fejer_128_3_27.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 28 = 1010719 / 10000000000 by rfl]; exact fejer_128_3_28.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 29 = 952597 / 10000000000 by rfl]; exact fejer_128_3_29.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 30 = 900401 / 10000000000 by rfl]; exact fejer_128_3_30.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 31 = 853381 / 10000000000 by rfl]; exact fejer_128_3_31.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 32 = 405451 / 5000000000 by rfl]; exact fejer_128_3_32.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 33 = 30897 / 400000000 by rfl]; exact fejer_128_3_33.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 34 = 73749 / 1000000000 by rfl]; exact fejer_128_3_34.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 35 = 88213 / 1250000000 by rfl]; exact fejer_128_3_35.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 36 = 338363 / 5000000000 by rfl]; exact fejer_128_3_36.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 37 = 130053 / 2000000000 by rfl]; exact fejer_128_3_37.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 38 = 313033 / 5000000000 by rfl]; exact fejer_128_3_38.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 39 = 301953 / 5000000000 by rfl]; exact fejer_128_3_39.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 40 = 291797 / 5000000000 by rfl]; exact fejer_128_3_40.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 41 = 282479 / 5000000000 by rfl]; exact fejer_128_3_41.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 42 = 10957 / 200000000 by rfl]; exact fejer_128_3_42.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 43 = 266069 / 5000000000 by rfl]; exact fejer_128_3_43.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 44 = 129427 / 2500000000 by rfl]; exact fejer_128_3_44.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 45 = 63057 / 1250000000 by rfl]; exact fejer_128_3_45.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 46 = 123073 / 2500000000 by rfl]; exact fejer_128_3_46.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 47 = 96227 / 2000000000 by rfl]; exact fejer_128_3_47.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 48 = 235457 / 5000000000 by rfl]; exact fejer_128_3_48.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 49 = 230783 / 5000000000 by rfl]; exact fejer_128_3_49.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 50 = 453033 / 10000000000 by rfl]; exact fejer_128_3_50.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 51 = 222633 / 5000000000 by rfl]; exact fejer_128_3_51.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 52 = 21911 / 500000000 by rfl]; exact fejer_128_3_52.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 53 = 26991 / 625000000 by rfl]; exact fejer_128_3_53.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 54 = 426139 / 10000000000 by rfl]; exact fejer_128_3_54.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 55 = 421039 / 10000000000 by rfl]; exact fejer_128_3_55.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 56 = 26033 / 625000000 by rfl]; exact fejer_128_3_56.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 57 = 51573 / 1250000000 by rfl]; exact fejer_128_3_57.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 58 = 204593 / 5000000000 by rfl]; exact fejer_128_3_58.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 59 = 406317 / 10000000000 by rfl]; exact fejer_128_3_59.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 60 = 100991 / 2500000000 by rfl]; exact fejer_128_3_60.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 61 = 402113 / 10000000000 by rfl]; exact fejer_128_3_61.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 62 = 400757 / 10000000000 by rfl]; exact fejer_128_3_62.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 63 = 24993 / 625000000 by rfl]; exact fejer_128_3_63.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 64 = 199751 / 5000000000 by rfl]; exact fejer_128_3_64.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 65 = 399599 / 10000000000 by rfl]; exact fejer_128_3_65.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 66 = 400177 / 10000000000 by rfl]; exact fejer_128_3_66.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 67 = 10031 / 250000000 by rfl]; exact fejer_128_3_67.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 68 = 402793 / 10000000000 by rfl]; exact fejer_128_3_68.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 69 = 101211 / 2500000000 by rfl]; exact fejer_128_3_69.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 70 = 203701 / 5000000000 by rfl]; exact fejer_128_3_70.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 71 = 410481 / 10000000000 by rfl]; exact fejer_128_3_71.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 72 = 82819 / 2000000000 by rfl]; exact fejer_128_3_72.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 73 = 418263 / 10000000000 by rfl]; exact fejer_128_3_73.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 74 = 423007 / 10000000000 by rfl]; exact fejer_128_3_74.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 75 = 8567 / 200000000 by rfl]; exact fejer_128_3_75.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 76 = 217161 / 5000000000 by rfl]; exact fejer_128_3_76.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 77 = 220477 / 5000000000 by rfl]; exact fejer_128_3_77.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 78 = 448283 / 10000000000 by rfl]; exact fejer_128_3_78.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 79 = 456351 / 10000000000 by rfl]; exact fejer_128_3_79.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 80 = 116301 / 2500000000 by rfl]; exact fejer_128_3_80.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 81 = 94979 / 2000000000 by rfl]; exact fejer_128_3_81.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 82 = 242741 / 5000000000 by rfl]; exact fejer_128_3_82.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 83 = 497033 / 10000000000 by rfl]; exact fejer_128_3_83.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 84 = 254811 / 5000000000 by rfl]; exact fejer_128_3_84.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 85 = 523333 / 10000000000 by rfl]; exact fejer_128_3_85.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 86 = 538263 / 10000000000 by rfl]; exact fejer_128_3_86.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 87 = 277259 / 5000000000 by rfl]; exact fejer_128_3_87.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 88 = 572221 / 10000000000 by rfl]; exact fejer_128_3_88.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 89 = 147877 / 2500000000 by rfl]; exact fejer_128_3_89.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 90 = 306269 / 5000000000 by rfl]; exact fejer_128_3_90.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 91 = 635489 / 10000000000 by rfl]; exact fejer_128_3_91.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 92 = 132113 / 2000000000 by rfl]; exact fejer_128_3_92.2
  · simp only [Nat.cast_ofNat]; rw [show hi97 93 = 43 / 625000 by rfl]; exact fejer_128_3_93.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 94 = 718063 / 10000000000 by rfl]; exact fejer_128_3_94.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 95 = 150213 / 2000000000 by rfl]; exact fejer_128_3_95.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 96 = 787367 / 10000000000 by rfl]; exact fejer_128_3_96.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 97 = 165477 / 2000000000 by rfl]; exact fejer_128_3_97.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 98 = 871611 / 10000000000 by rfl]; exact fejer_128_3_98.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 99 = 920619 / 10000000000 by rfl]; exact fejer_128_3_99.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 100 = 60943 / 625000000 by rfl]; exact fejer_128_3_100.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 101 = 517911 / 5000000000 by rfl]; exact fejer_128_3_101.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 102 = 137973 / 1250000000 by rfl]; exact fejer_128_3_102.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 103 = 1180129 / 10000000000 by rfl]; exact fejer_128_3_103.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 104 = 1266257 / 10000000000 by rfl]; exact fejer_128_3_104.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 105 = 1363873 / 10000000000 by rfl]; exact fejer_128_3_105.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 106 = 737537 / 5000000000 by rfl]; exact fejer_128_3_106.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 107 = 1602461 / 10000000000 by rfl]; exact fejer_128_3_107.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 108 = 1749291 / 10000000000 by rfl]; exact fejer_128_3_108.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 109 = 239961 / 1250000000 by rfl]; exact fejer_128_3_109.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 110 = 211893 / 1000000000 by rfl]; exact fejer_128_3_110.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 111 = 1176933 / 5000000000 by rfl]; exact fejer_128_3_111.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 112 = 2633509 / 10000000000 by rfl]; exact fejer_128_3_112.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 113 = 2969911 / 10000000000 by rfl]; exact fejer_128_3_113.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 114 = 3379481 / 10000000000 by rfl]; exact fejer_128_3_114.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 115 = 194251 / 500000000 by rfl]; exact fejer_128_3_115.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 116 = 903793 / 2000000000 by rfl]; exact fejer_128_3_116.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 117 = 5328717 / 10000000000 by rfl]; exact fejer_128_3_117.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 118 = 6385759 / 10000000000 by rfl]; exact fejer_128_3_118.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 119 = 7801987 / 10000000000 by rfl]; exact fejer_128_3_119.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 120 = 2440143 / 2500000000 by rfl]; exact fejer_128_3_120.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 121 = 12578301 / 10000000000 by rfl]; exact fejer_128_3_121.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 122 = 2105273 / 1250000000 by rfl]; exact fejer_128_3_122.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 123 = 23741863 / 10000000000 by rfl]; exact fejer_128_3_123.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 124 = 17999551 / 5000000000 by rfl]; exact fejer_128_3_124.2
  · simp only [Nat.cast_ofNat]
    rw [show hi97 125 = 61029181 / 10000000000 by rfl]; exact fejer_128_3_125.2
  · simp only [Nat.cast_ofNat]; rw [show hi97 126 = 62746751 / 5000000000 by rfl]
    rw [show ((62746751 / 5000000000 : ℚ) : ℝ) = (62746751 / 5000000000 : ℝ) by norm_num]
    exact fejer_128_3_126.2
  · simp only [Nat.cast_ofNat]; rw [show hi97 127 = 98133261 / 2500000000 by rfl]
    rw [show ((98133261 / 2500000000 : ℚ) : ℝ) = (98133261 / 2500000000 : ℝ) by norm_num]
    exact fejer_128_3_127.2

theorem sep97 (d : ℕ) (hd : d < 128) (hne : d ≠ 64) :
    ((199751 / 5000000000 : ℚ) : ℝ) < (lo97 d : ℝ) := by
  interval_cases d
  · rw [show lo97 0 = 7368530453 / 10000000000 by rfl]; norm_num
  · rw [show lo97 1 = 676756131 / 5000000000 by rfl]; norm_num
  · rw [show lo97 2 = 114799433 / 5000000000 by rfl]; norm_num
  · rw [show lo97 3 = 11387643 / 1250000000 by rfl]; norm_num
  · rw [show lo97 4 = 48574267 / 10000000000 by rfl]; norm_num
  · rw [show lo97 5 = 30154147 / 10000000000 by rfl]; norm_num
  · rw [show lo97 6 = 4108951 / 2000000000 by rfl]; norm_num
  · rw [show lo97 7 = 14906789 / 10000000000 by rfl]; norm_num
  · rw [show lo97 8 = 11319067 / 10000000000 by rfl]; norm_num
  · rw [show lo97 9 = 4447927 / 5000000000 by rfl]; norm_num
  · rw [show lo97 10 = 7182783 / 10000000000 by rfl]; norm_num
  · rw [show lo97 11 = 1481819 / 2500000000 by rfl]; norm_num
  · rw [show lo97 12 = 4979827 / 10000000000 by rfl]; norm_num
  · rw [show lo97 13 = 2123681 / 5000000000 by rfl]; norm_num
  · rw [show lo97 14 = 917369 / 2500000000 by rfl]; norm_num
  · rw [show lo97 15 = 1602793 / 5000000000 by rfl]; norm_num
  · rw [show lo97 16 = 565521 / 2000000000 by rfl]; norm_num
  · rw [show lo97 17 = 628899 / 2500000000 by rfl]; norm_num
  · rw [show lo97 18 = 140943 / 625000000 by rfl]; norm_num
  · rw [show lo97 19 = 2035373 / 10000000000 by rfl]; norm_num
  · rw [show lo97 20 = 231049 / 1250000000 by rfl]; norm_num
  · rw [show lo97 21 = 1687983 / 10000000000 by rfl]; norm_num
  · rw [show lo97 22 = 1549371 / 10000000000 by rfl]; norm_num
  · rw [show lo97 23 = 1428809 / 10000000000 by rfl]; norm_num
  · rw [show lo97 24 = 661661 / 5000000000 by rfl]; norm_num
  · rw [show lo97 25 = 1230529 / 10000000000 by rfl]; norm_num
  · rw [show lo97 26 = 2297 / 20000000 by rfl]; norm_num
  · rw [show lo97 27 = 1075661 / 10000000000 by rfl]; norm_num
  · rw [show lo97 28 = 505359 / 5000000000 by rfl]; norm_num
  · rw [show lo97 29 = 238149 / 2500000000 by rfl]; norm_num
  · rw [show lo97 30 = 2251 / 25000000 by rfl]; norm_num
  · rw [show lo97 31 = 42669 / 500000000 by rfl]; norm_num
  · rw [show lo97 32 = 810901 / 10000000000 by rfl]; norm_num
  · rw [show lo97 33 = 96553 / 1250000000 by rfl]; norm_num
  · rw [show lo97 34 = 737489 / 10000000000 by rfl]; norm_num
  · rw [show lo97 35 = 705703 / 10000000000 by rfl]; norm_num
  · rw [show lo97 36 = 27069 / 400000000 by rfl]; norm_num
  · rw [show lo97 37 = 81283 / 1250000000 by rfl]; norm_num
  · rw [show lo97 38 = 125213 / 2000000000 by rfl]; norm_num
  · rw [show lo97 39 = 120781 / 2000000000 by rfl]; norm_num
  · rw [show lo97 40 = 583593 / 10000000000 by rfl]; norm_num
  · rw [show lo97 41 = 564957 / 10000000000 by rfl]; norm_num
  · rw [show lo97 42 = 547849 / 10000000000 by rfl]; norm_num
  · rw [show lo97 43 = 532137 / 10000000000 by rfl]; norm_num
  · rw [show lo97 44 = 517707 / 10000000000 by rfl]; norm_num
  · rw [show lo97 45 = 100891 / 2000000000 by rfl]; norm_num
  · rw [show lo97 46 = 492291 / 10000000000 by rfl]; norm_num
  · rw [show lo97 47 = 240567 / 5000000000 by rfl]; norm_num
  · rw [show lo97 48 = 470913 / 10000000000 by rfl]; norm_num
  · rw [show lo97 49 = 92313 / 2000000000 by rfl]; norm_num
  · rw [show lo97 50 = 56629 / 1250000000 by rfl]; norm_num
  · rw [show lo97 51 = 89053 / 2000000000 by rfl]; norm_num
  · rw [show lo97 52 = 438219 / 10000000000 by rfl]; norm_num
  · rw [show lo97 53 = 86371 / 2000000000 by rfl]; norm_num
  · rw [show lo97 54 = 213069 / 5000000000 by rfl]; norm_num
  · rw [show lo97 55 = 210519 / 5000000000 by rfl]; norm_num
  · rw [show lo97 56 = 416527 / 10000000000 by rfl]; norm_num
  · rw [show lo97 57 = 412583 / 10000000000 by rfl]; norm_num
  · rw [show lo97 58 = 81837 / 2000000000 by rfl]; norm_num
  · rw [show lo97 59 = 101579 / 2500000000 by rfl]; norm_num
  · rw [show lo97 60 = 403963 / 10000000000 by rfl]; norm_num
  · rw [show lo97 61 = 6283 / 156250000 by rfl]; norm_num
  · rw [show lo97 62 = 100189 / 2500000000 by rfl]; norm_num
  · rw [show lo97 63 = 399887 / 10000000000 by rfl]; norm_num
  · exact absurd rfl hne
  · rw [show lo97 65 = 199799 / 5000000000 by rfl]; norm_num
  · rw [show lo97 66 = 25011 / 625000000 by rfl]; norm_num
  · rw [show lo97 67 = 401239 / 10000000000 by rfl]; norm_num
  · rw [show lo97 68 = 50349 / 1250000000 by rfl]; norm_num
  · rw [show lo97 69 = 404843 / 10000000000 by rfl]; norm_num
  · rw [show lo97 70 = 407401 / 10000000000 by rfl]; norm_num
  · rw [show lo97 71 = 5131 / 125000000 by rfl]; norm_num
  · rw [show lo97 72 = 207047 / 5000000000 by rfl]; norm_num
  · rw [show lo97 73 = 209131 / 5000000000 by rfl]; norm_num
  · rw [show lo97 74 = 211503 / 5000000000 by rfl]; norm_num
  · rw [show lo97 75 = 428349 / 10000000000 by rfl]; norm_num
  · rw [show lo97 76 = 434321 / 10000000000 by rfl]; norm_num
  · rw [show lo97 77 = 440953 / 10000000000 by rfl]; norm_num
  · rw [show lo97 78 = 224141 / 5000000000 by rfl]; norm_num
  · rw [show lo97 79 = 9127 / 200000000 by rfl]; norm_num
  · rw [show lo97 80 = 465203 / 10000000000 by rfl]; norm_num
  · rw [show lo97 81 = 237447 / 5000000000 by rfl]; norm_num
  · rw [show lo97 82 = 485481 / 10000000000 by rfl]; norm_num
  · rw [show lo97 83 = 62129 / 1250000000 by rfl]; norm_num
  · rw [show lo97 84 = 509621 / 10000000000 by rfl]; norm_num
  · rw [show lo97 85 = 130833 / 2500000000 by rfl]; norm_num
  · rw [show lo97 86 = 269131 / 5000000000 by rfl]; norm_num
  · rw [show lo97 87 = 554517 / 10000000000 by rfl]; norm_num
  · rw [show lo97 88 = 28611 / 500000000 by rfl]; norm_num
  · rw [show lo97 89 = 591507 / 10000000000 by rfl]; norm_num
  · rw [show lo97 90 = 612537 / 10000000000 by rfl]; norm_num
  · rw [show lo97 91 = 19859 / 312500000 by rfl]; norm_num
  · rw [show lo97 92 = 165141 / 2500000000 by rfl]; norm_num
  · rw [show lo97 93 = 687999 / 10000000000 by rfl]; norm_num
  · rw [show lo97 94 = 359031 / 5000000000 by rfl]; norm_num
  · rw [show lo97 95 = 93883 / 1250000000 by rfl]; norm_num
  · rw [show lo97 96 = 393683 / 5000000000 by rfl]; norm_num
  · rw [show lo97 97 = 103423 / 1250000000 by rfl]; norm_num
  · rw [show lo97 98 = 87161 / 1000000000 by rfl]; norm_num
  · rw [show lo97 99 = 460309 / 5000000000 by rfl]; norm_num
  · rw [show lo97 100 = 975087 / 10000000000 by rfl]; norm_num
  · rw [show lo97 101 = 1035821 / 10000000000 by rfl]; norm_num
  · rw [show lo97 102 = 1103783 / 10000000000 by rfl]; norm_num
  · rw [show lo97 103 = 36879 / 312500000 by rfl]; norm_num
  · rw [show lo97 104 = 79141 / 625000000 by rfl]; norm_num
  · rw [show lo97 105 = 42621 / 312500000 by rfl]; norm_num
  · rw [show lo97 106 = 1475073 / 10000000000 by rfl]; norm_num
  · rw [show lo97 107 = 80123 / 500000000 by rfl]; norm_num
  · rw [show lo97 108 = 174929 / 1000000000 by rfl]; norm_num
  · rw [show lo97 109 = 1919687 / 10000000000 by rfl]; norm_num
  · rw [show lo97 110 = 2118929 / 10000000000 by rfl]; norm_num
  · rw [show lo97 111 = 470773 / 2000000000 by rfl]; norm_num
  · rw [show lo97 112 = 658377 / 2500000000 by rfl]; norm_num
  · rw [show lo97 113 = 296991 / 1000000000 by rfl]; norm_num
  · rw [show lo97 114 = 84487 / 250000000 by rfl]; norm_num
  · rw [show lo97 115 = 3885019 / 10000000000 by rfl]; norm_num
  · rw [show lo97 116 = 1129741 / 2500000000 by rfl]; norm_num
  · rw [show lo97 117 = 1332179 / 2500000000 by rfl]; norm_num
  · rw [show lo97 118 = 3192879 / 5000000000 by rfl]; norm_num
  · rw [show lo97 119 = 3900993 / 5000000000 by rfl]; norm_num
  · rw [show lo97 120 = 9760571 / 10000000000 by rfl]; norm_num
  · rw [show lo97 121 = 125783 / 100000000 by rfl]; norm_num
  · rw [show lo97 122 = 16842183 / 10000000000 by rfl]; norm_num
  · rw [show lo97 123 = 11870931 / 5000000000 by rfl]; norm_num
  · rw [show lo97 124 = 35999101 / 10000000000 by rfl]; norm_num
  · rw [show lo97 125 = 3051459 / 500000000 by rfl]; norm_num
  · rw [show lo97 126 = 125493501 / 10000000000 by rfl]; norm_num
  · rw [show lo97 127 = 392533043 / 10000000000 by rfl]; norm_num

end
end BotgeLean
