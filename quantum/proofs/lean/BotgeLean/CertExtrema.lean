/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertExtrema6
public import BotgeLean.CertExtrema7A
public import BotgeLean.CertExtrema7B
public import BotgeLean.CertExtremaLo

/-!
# Global extrema over all 42 kernels and 414 admissible triples

Combines the four slice modules (`CertExtremaLo`, `CertExtrema6`, `CertExtrema7A`,
`CertExtrema7B`) into universal theorems over `Admissible nb no L` for every extremum in
`tab:evaluated` (`min p_A`, `min P(Q)`, `min I`, `min I/n_min`, `min H`, `max H`, `max H(O|B)`,
and `min P`), together with strict uniqueness of the attaining parameters.
-/

namespace BotgeLean

@[expose] public section

/-- Verified specification for every narrow width `1 ≤ n ≤ 7` and schedule level `1 ≤ L ≤ 6`. -/
theorem narrowLevelSpec_all {n L : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (hL1 : 1 ≤ L) (hL6 : L ≤ 6) : NarrowLevelSpec n L := by
  by_cases hn5 : n ≤ 5
  · exact narrowLevelSpec_lo hn1 hn5 hL1 hL6
  · have hge6 : 6 ≤ n := by omega
    rcases Nat.lt_or_eq_of_le hn7 with hn6 | rfl
    · have heq6 : n = 6 := by omega
      subst heq6
      exact narrowLevelSpec_6 hL1 hL6
    · by_cases hL3 : L ≤ 3
      · exact narrowLevelSpec_7_lo hL1 hL3
      · exact narrowLevelSpec_7_hi (by omega) hL6

private theorem narrow_bounds_of_admissible {nb no L : ℕ} (hadm : Admissible nb no L) :
    1 ≤ min nb no ∧ min nb no ≤ 7 ∧ min nb no ≤ max nb no ∧ max nb no ≤ 10 ∧
      max nb no + min nb no ≤ 16 ∧ 1 ≤ L ∧ L ≤ 6 := by
  unfold Admissible at hadm
  omega

/-- Window enclosure for minimum acceptance `p_A` at `(10, 2, 6)`. -/
theorem extremum_min_pA_window :
    (4690305 / 10000000 : ℝ) < pairAcceptProb 10 2 6 ∧
      pairAcceptProb 10 2 6 < 4690315 / 10000000 := by
  have h :=
    (narrowLevelSpec_all (n := 2) (L := 6) (by decide) (by decide) (by decide) (by decide)).2.2.2.2
      10 (by decide) (by decide) (by decide)
  simpa [pairAcceptProb] using h.1

/-- `(10, 2, 6)` strictly minimizes `p_A` across all 414 admissible triples. -/
theorem extremum_min_pA_unique {nb no L : ℕ} (hadm : Admissible nb no L)
    (hne : ¬ (nb = 10 ∧ no = 2 ∧ L = 6)) :
    pairAcceptProb 10 2 6 < pairAcceptProb nb no L := by
  obtain ⟨hn1, hn7, hle, hw10, hsum, hL1, hL6⟩ := narrow_bounds_of_admissible hadm
  have h := (narrowLevelSpec_all hn1 hn7 hL1 hL6).2.2.2.2 (max nb no) hle hw10 hsum
  have hnot : ¬ (max nb no = 10 ∧ min nb no = 2 ∧ L = 6) := by
    intro ⟨hm, hn, hL⟩
    unfold Admissible at hadm
    apply hne
    omega
  have hgt := h.1
  simp only [hnot, ↓reduceIte] at hgt
  exact lt_trans extremum_min_pA_window.2 (by simpa [pairAcceptProb] using hgt)

/-- Every admissible triple satisfies `pairAcceptProb 10 2 6 ≤ pairAcceptProb nb no L`. -/
theorem extremum_min_pA {nb no L : ℕ} (hadm : Admissible nb no L) :
    pairAcceptProb 10 2 6 ≤ pairAcceptProb nb no L := by
  by_cases hc : nb = 10 ∧ no = 2 ∧ L = 6
  · obtain ⟨rfl, rfl, rfl⟩ := hc
    exact le_rfl
  · exact (extremum_min_pA_unique hadm hc).le

/-- Window enclosure for minimum quadrant mass `P(Q)` at `(1, 6)`. -/
theorem extremum_min_quad_window :
    (3456705 / 10000000 : ℝ) < quadProb 1 6 ∧ quadProb 1 6 < 3456715 / 10000000 := by
  have h :=
    (narrowLevelSpec_all (n := 1) (L := 6) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
  simpa using h

/-- `(n_min = 1, L = 6)` strictly minimizes quadrant mass `P(Q)` across all 42 `(n, L)`. -/
theorem extremum_min_quad_unique {n L : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (hL1 : 1 ≤ L) (hL6 : L ≤ 6) (hne : ¬ (n = 1 ∧ L = 6)) :
    quadProb 1 6 < quadProb n L := by
  have h := (narrowLevelSpec_all hn1 hn7 hL1 hL6).2.2.2.1
  simp only [hne, ↓reduceIte] at h
  exact lt_trans extremum_min_quad_window.2 h

/-- Window enclosure for minimum mutual information `I(B;O)` at `(n_min = 1, L = 6)`. -/
theorem extremum_min_info_window :
    (1083805 / 10000000 : ℝ) < (1 : ℝ) - kernelEnt 1 6 ∧
      (1 : ℝ) - kernelEnt 1 6 < 1083815 / 10000000 := by
  have h :=
    (narrowLevelSpec_all (n := 1) (L := 6) (by decide) (by decide) (by decide) (by decide)).2.1
  simpa using h

/-- `(n_min = 1, L = 6)` strictly minimizes `I(B;O)` across all admissible triples. -/
theorem extremum_min_info_unique {nb no L : ℕ} (hadm : Admissible nb no L)
    (hne : ¬ (min nb no = 1 ∧ L = 6)) :
    (1 : ℝ) - kernelEnt 1 6 < pairInfo nb no L := by
  obtain ⟨hn1, hn7, _, _, _, hL1, hL6⟩ := narrow_bounds_of_admissible hadm
  have h := (narrowLevelSpec_all hn1 hn7 hL1 hL6).2.1
  simp only [hne, ↓reduceIte] at h
  exact lt_trans extremum_min_info_window.2 (by simpa [pairInfo] using h)

/-- Window enclosure for minimum `I / n_min` (`n_min ≥ 2`) at `(n_min = 2, L = 6)`. -/
theorem extremum_min_normInfo_window :
    (2920975 / 10000000 : ℝ) < ((2 : ℝ) - kernelEnt 2 6) / 2 ∧
      ((2 : ℝ) - kernelEnt 2 6) / 2 < 2920985 / 10000000 := by
  have h :=
    (narrowLevelSpec_all (n := 2) (L := 6) (by decide) (by decide) (by decide) (by decide)).2.2.1
  simpa using h

/-- `(n_min = 2, L = 6)` strictly minimizes `I / n_min` across all triples with `n_min ≥ 2`. -/
theorem extremum_min_normInfo_unique {nb no L : ℕ} (hadm : Admissible nb no L)
    (hn2 : 2 ≤ min nb no) (hne : ¬ (min nb no = 2 ∧ L = 6)) :
    ((2 : ℝ) - kernelEnt 2 6) / 2 < pairNormInfo nb no L := by
  obtain ⟨hn1, hn7, _, _, _, hL1, hL6⟩ := narrow_bounds_of_admissible hadm
  have h := (narrowLevelSpec_all hn1 hn7 hL1 hL6).2.2.1
  simp only [hne, hn2, ↓reduceIte] at h
  exact lt_trans extremum_min_normInfo_window.2 (by simpa [pairNormInfo, pairInfo] using h)

/-- Window enclosure for minimum kernel entropy `min H(q_{s_L})` at `(n_min = 1, L = 1)`. -/
theorem extremum_min_kernelEnt_window :
    (6008755 / 10000000 : ℝ) < kernelEnt 1 1 ∧ kernelEnt 1 1 < 6008765 / 10000000 := by
  have h :=
    (narrowLevelSpec_all (n := 1) (L := 1) (by decide) (by decide) (by decide) (by decide)).1
  simpa using h

/-- `(1, 1)` strictly minimizes kernel entropy `H(q_{s_L})` across all 42 `(n, L)`. -/
theorem extremum_min_kernelEnt_unique {n L : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (hL1 : 1 ≤ L) (hL6 : L ≤ 6) (hne : ¬ (n = 1 ∧ L = 1)) :
    kernelEnt 1 1 < kernelEnt n L := by
  have h := (narrowLevelSpec_all hn1 hn7 hL1 hL6).1
  simp only [hne, ↓reduceIte] at h
  split_ifs at h
  · exact lt_trans extremum_min_kernelEnt_window.2 (lt_trans (by norm_num) h.1)
  · exact lt_trans extremum_min_kernelEnt_window.2 h.1

/-- Window enclosure for maximum kernel entropy `max H(q_{s_L})` at `(n_min = 7, L = 6)`. -/
theorem extremum_max_kernelEnt_window :
    (19810155 / 10000000 : ℝ) < kernelEnt 7 6 ∧ kernelEnt 7 6 < 19810165 / 10000000 := by
  have h :=
    (narrowLevelSpec_all (n := 7) (L := 6) (by decide) (by decide) (by decide) (by decide)).1
  simpa using h

/-- `(7, 6)` strictly maximizes kernel entropy `H(q_{s_L})` across all 42 `(n, L)`. -/
theorem extremum_max_kernelEnt_unique {n L : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (hL1 : 1 ≤ L) (hL6 : L ≤ 6) (hne : ¬ (n = 7 ∧ L = 6)) :
    kernelEnt n L < kernelEnt 7 6 := by
  have h := (narrowLevelSpec_all hn1 hn7 hL1 hL6).1
  simp only [hne, ↓reduceIte] at h
  split_ifs at h
  · exact lt_trans h.2 (lt_trans (by norm_num) extremum_max_kernelEnt_window.1)
  · exact lt_trans h.2 extremum_max_kernelEnt_window.1

/-- Window enclosure for maximum conditional entropy `max H(O|B)` at `(1, 7, 6)`. -/
theorem extremum_max_condEnt_window :
    (68916185 / 10000000 : ℝ) < pairCondEnt 1 7 6 ∧
      pairCondEnt 1 7 6 < 68916195 / 10000000 := by
  have h :=
    (narrowLevelSpec_all (n := 1) (L := 6) (by decide) (by decide) (by decide) (by decide)).2.2.2.2
      7 (by decide) (by decide) (by decide)
  simpa [pairCondEnt] using h.2.2

/-- `(1, 7, 6)` strictly maximizes `H(O|B)` across all 414 admissible triples. -/
theorem extremum_max_condEnt_unique {nb no L : ℕ} (hadm : Admissible nb no L)
    (hne : ¬ (nb = 1 ∧ no = 7 ∧ L = 6)) :
    pairCondEnt nb no L < pairCondEnt 1 7 6 := by
  obtain ⟨hn1, hn7, hle, hw10, hsum, hL1, hL6⟩ := narrow_bounds_of_admissible hadm
  unfold Admissible at hadm
  by_cases hswap : nb < no
  · have hmax : max nb no = no := by omega
    have hmin : min nb no = nb := by omega
    have hw7 : max nb no ≤ 7 := by omega
    have hnot : ¬ (max nb no = 7 ∧ min nb no = 1 ∧ L = 6) := by
      intro ⟨h1, h2, h3⟩
      apply hne
      omega
    have h := (narrowLevelSpec_all hn1 hn7 hL1 hL6).2.2.2.2 (max nb no) hle hw10 hsum
    have hlt := h.2.2
    simp only [hw7, hnot, ↓reduceIte] at hlt
    rw [hmax, hmin] at hlt
    exact lt_trans (by simpa [pairCondEnt, hmin] using hlt) extremum_max_condEnt_window.1
  · have hno : no - min nb no = 0 := by omega
    have hent := (narrowLevelSpec_all hn1 hn7 hL1 hL6).1
    have hlt2 : kernelEnt (min nb no) L < 68916185 / 10000000 := by
      split_ifs at hent <;> linarith [hent.2]
    unfold pairCondEnt
    rw [hno, Nat.cast_zero, zero_add]
    exact lt_trans hlt2 extremum_max_condEnt_window.1

/-- Window enclosure for minimum outcome point mass `min P` at `(9, 7, 1)`. -/
theorem extremum_min_pointMass_window :
    (59606885 / 1000000000000000 : ℝ) < pairMinProb 9 7 1 ∧
      pairMinProb 9 7 1 < 59606895 / 1000000000000000 := by
  have h :=
    (narrowLevelSpec_all (n := 7) (L := 1) (by decide) (by decide) (by decide) (by decide)).2.2.2.2
      9 (by decide) (by decide) (by decide)
  simpa [pairMinProb] using h.2.1

/-- `(9, 7, 1)` strictly minimizes `min P` across all 414 admissible triples. -/
theorem extremum_min_pointMass_unique {nb no L : ℕ} (hadm : Admissible nb no L)
    (hne : ¬ (nb = 9 ∧ no = 7 ∧ L = 1)) :
    pairMinProb 9 7 1 < pairMinProb nb no L := by
  obtain ⟨hn1, hn7, hle, hw10, hsum, hL1, hL6⟩ := narrow_bounds_of_admissible hadm
  have h := (narrowLevelSpec_all hn1 hn7 hL1 hL6).2.2.2.2 (max nb no) hle hw10 hsum
  have hnot : ¬ (max nb no = 9 ∧ min nb no = 7 ∧ L = 1) := by
    intro ⟨hm, hn, hL⟩
    unfold Admissible at hadm
    apply hne
    omega
  have hgt := h.2.1
  simp only [hnot, ↓reduceIte] at hgt
  exact lt_trans extremum_min_pointMass_window.2 (by simpa [pairMinProb] using hgt)

end

end BotgeLean
