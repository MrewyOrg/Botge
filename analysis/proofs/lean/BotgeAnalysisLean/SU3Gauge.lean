/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.Embedding
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# 2D SU(3) Lattice Gauge Theory, Plaquette Embedding, and Steiner Deltoid

Formalizes the admissible 2D `SU(3)` lattice domain and trace-grid projection (`def:su3-embedding`),
the special unitary group `SU(3)`, finite open/cylinder/torus 2D lattice gauge configurations,
plaquette covariance, exact gauge and `ℤ₃` center invariance, explicit axial-gauge fixing, and
nonnegativity of the Wilson action (`thm:su3-gauge-invariance`), and the Steiner 3-cusped
hypocycloid (deltoid) characterization of the normalized trace `1/3 Tr(U)` (`thm:su3-deltoid`).
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix

/-- Minimum 2D Wilson-loop lattice width `R`. -/
def su3MinWidth : ℕ := 2
/-- Maximum 2D Wilson-loop lattice width `R`. -/
def su3MaxWidth : ℕ := 6
/-- Default 2D Wilson-loop lattice width `R`. -/
def su3DefaultWidth : ℕ := 4
/-- Minimum 2D Wilson-loop lattice height `T`. -/
def su3MinHeight : ℕ := 2
/-- Maximum 2D Wilson-loop lattice height `T`. -/
def su3MaxHeight : ℕ := 6
/-- Default 2D Wilson-loop lattice height `T`. -/
def su3DefaultHeight : ℕ := 4
/-- Maximum total plaquettes `R * T` in a 2D composition. -/
def su3MaxPlaquettes : ℕ := 36
/-- Default coupling numerator `β = 6 / 1`. -/
def su3DefaultCouplingNum : ℕ := 6
/-- Default coupling denominator `β = 6 / 1`. -/
def su3DefaultCouplingDen : ℕ := 1

/-- Allowed exact rational couplings `(beta_num, beta_den)` covering strong to weak coupling. -/
def su3AllowedCouplings : List (ℕ × ℕ) :=
  [(1, 2), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (9, 1), (12, 1), (18, 1)]

/-- Admissible `(M, R, T, betaNum, betaDen)` parameter tuple for 2D `SU(3)` evaluations. -/
def SU3AdmissibleParams (M R T betaNum betaDen : ℕ) : Prop :=
  minPool ≤ M ∧ M ≤ maxPool ∧
    su3MinWidth ≤ R ∧ R ≤ su3MaxWidth ∧
    su3MinHeight ≤ T ∧ T ≤ su3MaxHeight ∧
    (betaNum, betaDen) ∈ su3AllowedCouplings

theorem su3_plaquettes_bounded {M R T bN bD : ℕ} (h : SU3AdmissibleParams M R T bN bD) :
    R * T ≤ su3MaxPlaquettes := by
  rcases h with ⟨_, _, _, hR, _, hT, _⟩
  unfold su3MaxWidth at hR
  unfold su3MaxHeight at hT
  unfold su3MaxPlaquettes
  nlinarith

/-- Normalized trace grid coordinate `y_i = -1/2 + 3 i / (2 (M - 1))` on `[-1/2, 1]`. -/
noncomputable def su3TraceGrid (M : ℕ) (i : Fin M) : ℝ :=
  -(1 / 2 : ℝ) + 3 * (i.1 : ℝ) / (2 * ((M : ℝ) - 1))

theorem su3TraceGrid_mem_Icc {M : ℕ} (hM : 2 ≤ M) (i : Fin M) :
    -(1 / 2 : ℝ) ≤ su3TraceGrid M i ∧ su3TraceGrid M i ≤ 1 := by
  unfold su3TraceGrid
  have hm1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
  have him : (i.1 : ℝ) ≤ (M : ℝ) - 1 := by
    have hlt : i.1 + 1 ≤ M := i.2
    have : (i.1 : ℝ) + 1 ≤ M := by exact_mod_cast hlt
    linarith
  constructor
  · have : 0 ≤ 3 * (i.1 : ℝ) / (2 * ((M : ℝ) - 1)) := by positivity
    linarith
  · have hdiv : 3 * (i.1 : ℝ) / (2 * ((M : ℝ) - 1)) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

theorem su3TraceGrid_strictMono {M : ℕ} (hM : 2 ≤ M) {i j : Fin M} (hij : i.1 < j.1) :
    su3TraceGrid M i < su3TraceGrid M j := by
  unfold su3TraceGrid
  have hm1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hijR : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  gcongr

/-- Nearest-grid index `⌊2 (clamp(w, -1/2, 1) + 1/2) (M - 1) / 3 + 1/2⌋` clamped to `[0, M - 1]`. -/
noncomputable def su3ProjectNat (M : ℕ) (w : ℝ) : ℕ :=
  Int.toNat (min ((M : ℤ) - 1)
    (max 0 ⌊2 * (min 1 (max (-(1 / 2 : ℝ)) w) + 1 / 2) * ((M : ℝ) - 1) / 3 + 1 / 2⌋))

theorem su3ProjectNat_lt {M : ℕ} (hM : 2 ≤ M) (w : ℝ) : su3ProjectNat M w < M := by
  unfold su3ProjectNat
  have h1 : min ((M : ℤ) - 1)
      (max 0 ⌊2 * (min 1 (max (-(1 / 2 : ℝ)) w) + 1 / 2) * ((M : ℝ) - 1) / 3 + 1 / 2⌋) ≤
        (M : ℤ) - 1 :=
    min_le_left _ _
  have h0 : (0 : ℤ) ≤ min ((M : ℤ) - 1)
      (max 0 ⌊2 * (min 1 (max (-(1 / 2 : ℝ)) w) + 1 / 2) * ((M : ℝ) - 1) / 3 + 1 / 2⌋) :=
    le_min (by omega) (le_max_left _ _)
  omega

/-- Total nearest-grid `SU(3)` trace projection into `Fin M`. -/
noncomputable def su3ProjectGrid (M : ℕ) (hM : 2 ≤ M) (w : ℝ) : Fin M :=
  ⟨su3ProjectNat M w, su3ProjectNat_lt hM w⟩

theorem su3ProjectGrid_gridCoord {M : ℕ} (hM : 2 ≤ M) (i : Fin M) :
    su3ProjectGrid M hM (su3TraceGrid M i) = i := by
  apply Fin.ext
  simp only [su3ProjectGrid, su3ProjectNat]
  have hmem := su3TraceGrid_mem_Icc hM i
  have hclamp : min 1 (max (-(1 / 2 : ℝ)) (su3TraceGrid M i)) = su3TraceGrid M i := by
    rw [max_eq_right hmem.1, min_eq_right hmem.2]
  have hm1 : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hcoord :
      2 * (su3TraceGrid M i + 1 / 2) * ((M : ℝ) - 1) / 3 + 1 / 2 = (i.1 : ℝ) + 1 / 2 := by
    unfold su3TraceGrid
    field_simp [hm1]
    ring
  have hfloor : ⌊(i.1 : ℝ) + 1 / 2⌋ = (i.1 : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hclamp, hcoord, hfloor]
  have hi0 : (0 : ℤ) ≤ (i.1 : ℤ) := Int.natCast_nonneg i.1
  have him : (i.1 : ℤ) ≤ (M : ℤ) - 1 := by omega
  rw [max_eq_right hi0, min_eq_right him]
  exact Int.toNat_natCast i.1

theorem su3ProjectGrid_clamp_lo {M : ℕ} (hM : 2 ≤ M) {w : ℝ} (hw : w ≤ -(1 / 2 : ℝ)) :
    (su3ProjectGrid M hM w).1 = 0 := by
  simp only [su3ProjectGrid, su3ProjectNat]
  have hclamp : min 1 (max (-(1 / 2 : ℝ)) w) = -(1 / 2 : ℝ) := by
    rw [max_eq_left hw]
    norm_num
  rw [hclamp]
  have hval : 2 * (-(1 / 2 : ℝ) + 1 / 2) * ((M : ℝ) - 1) / 3 + 1 / 2 = 1 / 2 := by ring
  rw [hval]
  have hfloor : ⌊(1 / 2 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [hfloor]
  simp

theorem su3ProjectGrid_clamp_hi {M : ℕ} (hM : 2 ≤ M) {w : ℝ} (hw : 1 ≤ w) :
    (su3ProjectGrid M hM w).1 = M - 1 := by
  simp only [su3ProjectGrid, su3ProjectNat]
  have hclamp : min 1 (max (-(1 / 2 : ℝ)) w) = 1 := by
    rw [max_eq_right (by linarith), min_eq_left hw]
  rw [hclamp]
  have hval : 2 * ((1 : ℝ) + 1 / 2) * ((M : ℝ) - 1) / 3 + 1 / 2 =
      ((M - 1 : ℕ) : ℝ) + 1 / 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hval]
  have hfloor : ⌊((M - 1 : ℕ) : ℝ) + 1 / 2⌋ = ((M - 1 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hfloor]
  have h0 : (0 : ℤ) ≤ ((M - 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  have hm : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
  rw [max_eq_right h0, hm, min_self]
  omega

/-- Bundled `def:su3-embedding` theorem. -/
theorem def_su3_embedding (M R T bN bD : ℕ) (hM : 2 ≤ M) (i : Fin M)
    (hAdm : SU3AdmissibleParams M R T bN bD) :
    R * T ≤ su3MaxPlaquettes ∧
      (-(1 / 2 : ℝ) ≤ su3TraceGrid M i ∧ su3TraceGrid M i ≤ 1) ∧
      (∀ a b : Fin M, a.1 < b.1 → su3TraceGrid M a < su3TraceGrid M b) ∧
      su3ProjectGrid M hM (su3TraceGrid M i) = i ∧
      (∀ w : ℝ, w ≤ -(1 / 2 : ℝ) → (su3ProjectGrid M hM w).1 = 0) ∧
      (∀ w : ℝ, 1 ≤ w → (su3ProjectGrid M hM w).1 = M - 1) :=
  ⟨su3_plaquettes_bounded hAdm, su3TraceGrid_mem_Icc hM i,
    fun _ _ h => su3TraceGrid_strictMono hM h,
    su3ProjectGrid_gridCoord hM i, fun _ h => su3ProjectGrid_clamp_lo hM h,
    fun _ h => su3ProjectGrid_clamp_hi hM h⟩

/-! ### Algebraic `SU(3)` and 2D Lattice Gauge Configurations -/

/-- The special unitary group `SU(3)` as `{ U ∈ U(3) | det U = 1 }`. -/
structure SU3 : Type where
  /-- Underlying `3 × 3` unitary matrix. -/
  toUnitary : Matrix.unitaryGroup (Fin 3) ℂ
  /-- Special determinant-1 constraint. -/
  det_one : toUnitary.1.det = 1

/-- Underlying `3 × 3` complex matrix of an `SU(3)` element. -/
def SU3.mat (U : SU3) : Matrix (Fin 3) (Fin 3) ℂ := U.toUnitary.1

@[ext]
theorem SU3.ext {U V : SU3} (h : U.mat = V.mat) : U = V := by
  cases U; cases V
  simp only [SU3.mat] at h
  have hu : _ = _ := Subtype.ext h
  subst hu
  rfl

theorem SU3.det_eq_one (U : SU3) : U.mat.det = 1 := U.det_one

theorem SU3.conjTranspose_mul_self (U : SU3) : U.matᴴ * U.mat = 1 := by
  simpa [SU3.mat, star_eq_conjTranspose] using U.toUnitary.2.1

theorem SU3.mul_conjTranspose_self (U : SU3) : U.mat * U.matᴴ = 1 := by
  simpa [SU3.mat, star_eq_conjTranspose] using U.toUnitary.2.2

noncomputable instance : One SU3 where
  one := ⟨1, by simp⟩

noncomputable instance : Mul SU3 where
  mul U V := ⟨U.toUnitary * V.toUnitary, by simp [Matrix.det_mul, U.det_one, V.det_one]⟩

noncomputable instance : Inv SU3 where
  inv U := ⟨U.toUnitary⁻¹, by
    have hinv : (U.toUnitary⁻¹).1 = U.toUnitary.1ᴴ := star_eq_conjTranspose U.toUnitary.1
    change (U.toUnitary⁻¹).1.det = 1
    rw [hinv, Matrix.det_conjTranspose, U.det_one, star_one]⟩

noncomputable instance : Group SU3 where
  mul_assoc U V W := by
    apply SU3.ext
    change U.mat * V.mat * W.mat = U.mat * (V.mat * W.mat)
    exact Matrix.mul_assoc U.mat V.mat W.mat
  one_mul U := by
    apply SU3.ext
    change (1 : Matrix (Fin 3) (Fin 3) ℂ) * U.mat = U.mat
    exact Matrix.one_mul U.mat
  mul_one U := by
    apply SU3.ext
    change U.mat * (1 : Matrix (Fin 3) (Fin 3) ℂ) = U.mat
    exact Matrix.mul_one U.mat
  inv_mul_cancel U := by
    apply SU3.ext
    change (U.toUnitary⁻¹).1 * U.mat = 1
    have hinv : (U.toUnitary⁻¹).1 = U.matᴴ := star_eq_conjTranspose U.toUnitary.1
    rw [hinv]
    exact U.conjTranspose_mul_self

@[simp]
theorem SU3.mat_one : (1 : SU3).mat = 1 := rfl

@[simp]
theorem SU3.mat_mul (U V : SU3) : (U * V).mat = U.mat * V.mat := rfl

@[simp]
theorem SU3.mat_inv (U : SU3) : (U⁻¹).mat = U.matᴴ := by
  change (U.toUnitary⁻¹).1 = U.toUnitary.1ᴴ
  exact star_eq_conjTranspose U.toUnitary.1

/-- Embed a scalar cube root of unity `ω` (`ω^3 = 1`) as a central element `ω I₃ ∈ SU(3)`. -/
noncomputable def su3CenterElem {ω : ℂ} (hω : ω ^ 3 = 1) : SU3 :=
  ⟨⟨Matrix.scalar (Fin 3) ω, by
      have hnormSq : Complex.normSq ω = 1 := by
        have hpow : Complex.normSq ω ^ 3 = 1 := by
          rw [← map_pow, hω, map_one]
        have hnn : 0 ≤ Complex.normSq ω := Complex.normSq_nonneg ω
        nlinarith [sq_nonneg (Complex.normSq ω - 1)]
      have hsq : (‖ω‖ : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, hnormSq, Complex.ofReal_one]
      have hunit : ω ∈ unitary ℂ := by
        rw [Unitary.mem_iff, Complex.star_def, Complex.mul_conj', mul_comm (starRingEnd ℂ ω),
          Complex.mul_conj', hsq]
        simp
      rw [Matrix.scalar_apply, Matrix.diagonal_mem_unitary]
      exact Pi.const_mem_unitary_iff.mpr hunit⟩, by
    change (Matrix.scalar (Fin 3) ω).det = 1
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_three]
    linear_combination hω⟩

theorem su3CenterElem_comm {ω : ℂ} (hω : ω ^ 3 = 1) (U : SU3) :
    su3CenterElem hω * U = U * su3CenterElem hω := by
  apply SU3.ext
  ext i j
  change ((su3CenterElem hω).mat * U.mat) i j = (U.mat * (su3CenterElem hω).mat) i j
  simp only [su3CenterElem, SU3.mat, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  simp [mul_comm]

theorem SU3.trace_re_le_three (U : SU3) : U.mat.trace.re ≤ 3 := by
  have hcol : ∀ i : Fin 3, (U.mat i i).re ≤ 1 := by
    intro i
    have hdiag : (U.matᴴ * U.mat) i i = 1 := by rw [U.conjTranspose_mul_self]; simp
    have hsum : ∑ k : Fin 3, Complex.normSq (U.mat k i) = 1 := by
      have hc := congrArg Complex.re hdiag
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.one_re] at hc
      rw [← hc, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
    have hle : Complex.normSq (U.mat i i) ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U.mat k i)) (Finset.mem_univ i)
    have hre_sq : (U.mat i i).re ^ 2 ≤ 1 := by
      have hsq : (U.mat i i).re ^ 2 ≤ Complex.normSq (U.mat i i) := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg (U.mat i i).im]
      linarith
    nlinarith
  have htr : U.mat.trace.re = ∑ i : Fin 3, (U.mat i i).re := by
    simp [Matrix.trace, Complex.re_sum]
  rw [htr]
  calc
    ∑ i : Fin 3, (U.mat i i).re ≤ ∑ _i : Fin 3, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => hcol i
    _ = 3 := by norm_num

theorem SU3.trace_re_eq_three_iff (U : SU3) : U.mat.trace.re = 3 ↔ U = 1 := by
  constructor
  · intro htr
    have hsum_col : ∀ i : Fin 3, ∑ k : Fin 3, Complex.normSq (U.mat k i) = 1 := by
      intro i
      have hdiag : (U.matᴴ * U.mat) i i = 1 := by rw [U.conjTranspose_mul_self]; simp
      have hc := congrArg Complex.re hdiag
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.one_re] at hc
      rw [← hc, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
    have hle_col : ∀ i : Fin 3, (U.mat i i).re ≤ 1 := by
      intro i
      have hle : Complex.normSq (U.mat i i) ≤ 1 := by
        rw [← hsum_col i]
        exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U.mat k i))
          (Finset.mem_univ i)
      have hsq : (U.mat i i).re ^ 2 ≤ Complex.normSq (U.mat i i) := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg (U.mat i i).im]
      nlinarith
    have hdiag_re : ∀ i : Fin 3, (U.mat i i).re = 1 := by
      have htr' : ∑ i : Fin 3, (U.mat i i).re = 3 := by
        simpa [Matrix.trace, Complex.re_sum] using htr
      have hsum_zero : ∑ i : Fin 3, (1 - (U.mat i i).re) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num
        linarith
      intro i
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by linarith [hle_col j])).mp
        hsum_zero i (Finset.mem_univ i)
      linarith
    have hdiag_eq : ∀ i : Fin 3, U.mat i i = 1 := by
      intro i
      have hle : Complex.normSq (U.mat i i) ≤ 1 := by
        rw [← hsum_col i]
        exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U.mat k i))
          (Finset.mem_univ i)
      have him : (U.mat i i).im = 0 := by
        rw [Complex.normSq_apply, hdiag_re i] at hle
        nlinarith
      exact Complex.ext (hdiag_re i) him
    apply SU3.ext
    ext k i
    simp only [SU3.mat_one, Matrix.one_apply]
    by_cases hki : k = i
    · subst hki; simp [hdiag_eq k]
    · simp only [hki, ↓reduceIte]
      have hsplit : ∑ j : Fin 3, Complex.normSq (U.mat j i) =
          Complex.normSq (U.mat i i) +
            ∑ j ∈ Finset.univ.erase i, Complex.normSq (U.mat j i) :=
        (Finset.add_sum_erase Finset.univ (fun j => Complex.normSq (U.mat j i))
          (Finset.mem_univ i)).symm
      rw [hsum_col i, hdiag_eq i, map_one] at hsplit
      have hrest : ∑ j ∈ Finset.univ.erase i, Complex.normSq (U.mat j i) = 0 := by linarith
      have hk0 : Complex.normSq (U.mat k i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hrest k
          (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
      exact Complex.normSq_eq_zero.mp hk0
  · rintro rfl
    simp [Matrix.trace]

/-- Link configuration on a `R × T` lattice (`open` horizontal/vertical links). -/
structure LinkConfig (R T : ℕ) where
  /-- Horizontal spatial links `U^x(r, t)`. -/
  horiz : Fin R → Fin (T + 1) → SU3
  /-- Vertical temporal links `U^t(r, t)`. -/
  vert : Fin (R + 1) → Fin T → SU3

@[ext]
theorem LinkConfig.ext {R T : ℕ} {U V : LinkConfig R T}
    (hh : U.horiz = V.horiz) (hv : U.vert = V.vert) : U = V := by
  cases U; cases V; simp only at hh hv; subst hh; subst hv; rfl

noncomputable instance {R T : ℕ} : One (LinkConfig R T) where
  one := ⟨fun _ _ => 1, fun _ _ => 1⟩

@[simp] theorem LinkConfig.one_horiz {R T : ℕ} (r : Fin R) (t : Fin (T + 1)) :
    (1 : LinkConfig R T).horiz r t = 1 := rfl

@[simp] theorem LinkConfig.one_vert {R T : ℕ} (r : Fin (R + 1)) (t : Fin T) :
    (1 : LinkConfig R T).vert r t = 1 := rfl

/-- Local gauge transformation `g : Fin (R + 1) × Fin (T + 1) → SU3`. -/
abbrev GaugeTransform (R T : ℕ) : Type := Fin (R + 1) → Fin (T + 1) → SU3

/-- Action of a gauge transformation `g` on a lattice link configuration `U`. -/
noncomputable def gaugeAct {R T : ℕ} (g : GaugeTransform R T) (U : LinkConfig R T) :
    LinkConfig R T where
  horiz r t := g r.castSucc t * U.horiz r t * (g r.succ t)⁻¹
  vert r t := g r t.castSucc * U.vert r t * (g r t.succ)⁻¹

/-- Elementary plaquette holonomy `U_p(r, t)` on cell `(r, t)`. -/
noncomputable def plaquette {R T : ℕ} (U : LinkConfig R T) (r : Fin R) (t : Fin T) : SU3 :=
  U.horiz r t.castSucc * U.vert r.succ t * (U.horiz r t.succ)⁻¹ * (U.vert r.castSucc t)⁻¹

theorem plaquette_gaugeAct {R T : ℕ} (g : GaugeTransform R T) (U : LinkConfig R T)
    (r : Fin R) (t : Fin T) :
    plaquette (gaugeAct g U) r t =
      g r.castSucc t.castSucc * plaquette U r t * (g r.castSucc t.castSucc)⁻¹ := by
  unfold plaquette gaugeAct
  dsimp only
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- Fundamental Wilson plaquette action `S_W(β, U) = (β / 3) ∑_p Re Tr(I₃ - U_p)`. -/
noncomputable def wilsonAction {R T : ℕ} (β : ℝ) (U : LinkConfig R T) : ℝ :=
  (β / 3) * ∑ r : Fin R, ∑ t : Fin T, (3 - (plaquette U r t).mat.trace.re)

private theorem trace_conj_eq (A B : SU3) : (A * B * A⁻¹).mat.trace = B.mat.trace := by
  simp only [SU3.mat_mul, SU3.mat_inv]
  rw [Matrix.trace_mul_cycle, A.conjTranspose_mul_self, Matrix.one_mul]

theorem wilsonAction_gauge_invariant {R T : ℕ} (β : ℝ) (g : GaugeTransform R T)
    (U : LinkConfig R T) :
    wilsonAction β (gaugeAct g U) = wilsonAction β U := by
  unfold wilsonAction
  refine congrArg ((β / 3) * ·) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_)
  refine congrArg (fun z : ℂ => 3 - z.re) ?_
  rw [plaquette_gaugeAct, trace_conj_eq]

theorem wilsonAction_nonneg {R T : ℕ} {β : ℝ} (hβ : 0 ≤ β) (U : LinkConfig R T) :
    0 ≤ wilsonAction β U := by
  unfold wilsonAction
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => ?_
  linarith [(plaquette U r t).trace_re_le_three]

/-- Ordered horizontal link product along row `t`. -/
noncomputable def horizLine {R T : ℕ} (U : LinkConfig R T) (t : Fin (T + 1)) : SU3 :=
  (List.ofFn fun r : Fin R => U.horiz r t).prod

/-- Ordered vertical link product along column `r`. -/
noncomputable def vertLine {R T : ℕ} (U : LinkConfig R T) (r : Fin (R + 1)) : SU3 :=
  (List.ofFn fun t : Fin T => U.vert r t).prod

/-- Rectangular boundary Wilson loop `W(R, T)` starting at `(0, 0)`. -/
noncomputable def rectWilsonLoop {R T : ℕ} (U : LinkConfig R T) : SU3 :=
  horizLine U 0 * vertLine U (Fin.last R) *
    (horizLine U (Fin.last T))⁻¹ * (vertLine U 0)⁻¹

private theorem telescope_gauge_prod {n : ℕ} (g : Fin (n + 1) → SU3) (u : Fin n → SU3) :
    (List.ofFn fun i : Fin n => g i.castSucc * u i * (g i.succ)⁻¹).prod =
      g 0 * (List.ofFn u).prod * (g (Fin.last n))⁻¹ := by
  induction n with
  | zero =>
    simp [Fin.last]
  | succ n ih =>
    rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat]
    have ih' := ih (fun i => g i.castSucc) (fun i => u i.castSucc)
    have hg0 : g (Fin.castSucc 0) = g 0 := rfl
    have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hg0] at ih'
    have hcast_eq :
        (List.ofFn fun i : Fin n =>
            g i.castSucc.castSucc * u i.castSucc * (g i.castSucc.succ)⁻¹) =
          List.ofFn fun i : Fin n =>
            g i.castSucc.castSucc * u i.castSucc * (g i.succ.castSucc)⁻¹ := rfl
    change (List.ofFn fun i : Fin n =>
        g i.castSucc.castSucc * u i.castSucc * (g i.castSucc.succ)⁻¹).prod *
        (g (Fin.last n).castSucc * u (Fin.last n) * (g (Fin.last n).succ)⁻¹) =
      g 0 * ((List.ofFn fun i : Fin n => u i.castSucc).prod * u (Fin.last n)) *
        (g (Fin.last (n + 1)))⁻¹
    rw [hcast_eq, ih', hlast_succ]
    simp only [mul_assoc, inv_mul_cancel_left]

theorem horizLine_gaugeAct {R T : ℕ} (g : GaugeTransform R T) (U : LinkConfig R T)
    (t : Fin (T + 1)) :
    horizLine (gaugeAct g U) t = g 0 t * horizLine U t * (g (Fin.last R) t)⁻¹ :=
  telescope_gauge_prod (fun r => g r t) (fun r => U.horiz r t)

theorem vertLine_gaugeAct {R T : ℕ} (g : GaugeTransform R T) (U : LinkConfig R T)
    (r : Fin (R + 1)) :
    vertLine (gaugeAct g U) r = g r 0 * vertLine U r * (g r (Fin.last T))⁻¹ :=
  telescope_gauge_prod (fun t => g r t) (fun t => U.vert r t)

theorem rectWilsonLoop_gaugeAct {R T : ℕ} (g : GaugeTransform R T) (U : LinkConfig R T) :
    rectWilsonLoop (gaugeAct g U) = g 0 0 * rectWilsonLoop U * (g 0 0)⁻¹ := by
  unfold rectWilsonLoop
  rw [horizLine_gaugeAct, vertLine_gaugeAct, horizLine_gaugeAct, vertLine_gaugeAct]
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem rectWilsonLoop_trace_gauge_invariant {R T : ℕ} (g : GaugeTransform R T)
    (U : LinkConfig R T) :
    (rectWilsonLoop (gaugeAct g U)).mat.trace = (rectWilsonLoop U).mat.trace := by
  rw [rectWilsonLoop_gaugeAct, trace_conj_eq]

/-- Periodic spatial gauge transform (cylinder/torus boundary `g (Fin.last R) t = g 0 t`). -/
def PeriodicSpatialGauge {R T : ℕ} (g : GaugeTransform R T) : Prop :=
  ∀ t : Fin (T + 1), g (Fin.last R) t = g 0 t

theorem polyakov_gauge_covariant {R T : ℕ} (g : GaugeTransform R T) (hg : PeriodicSpatialGauge g)
    (U : LinkConfig R T) (t : Fin (T + 1)) :
    horizLine (gaugeAct g U) t = g 0 t * horizLine U t * (g 0 t)⁻¹ := by
  rw [horizLine_gaugeAct, hg t]

/-- Scale every horizontal link on spatial slice `r = 0` by a `ℤ₃` center element `ω I₃`. -/
noncomputable def centerSliceAct {R T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1) (U : LinkConfig R T) :
    LinkConfig R T where
  horiz r t := if r.1 = 0 then su3CenterElem hω * U.horiz r t else U.horiz r t
  vert r t := U.vert r t

theorem centerSliceAct_plaquette {R T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1) (U : LinkConfig R T)
    (r : Fin R) (t : Fin T) :
    plaquette (centerSliceAct hω U) r t = plaquette U r t := by
  unfold plaquette centerSliceAct
  dsimp only
  split_ifs with h
  · have hcomm2 :
        (U.horiz r t.succ)⁻¹ * (su3CenterElem hω)⁻¹ =
          (su3CenterElem hω)⁻¹ * (U.horiz r t.succ)⁻¹ := by
      have hc := su3CenterElem_comm hω (U.horiz r t.succ)
      have hinv := congrArg (· ⁻¹) hc
      simpa [_root_.mul_inv_rev] using hinv
    rw [_root_.mul_inv_rev, hcomm2]
    have hc1 : su3CenterElem hω * U.horiz r t.castSucc =
        U.horiz r t.castSucc * su3CenterElem hω := su3CenterElem_comm hω _
    have hc2 : su3CenterElem hω * U.vert r.succ t =
        U.vert r.succ t * su3CenterElem hω := su3CenterElem_comm hω _
    calc
      (su3CenterElem hω * U.horiz r t.castSucc) * U.vert r.succ t *
          ((su3CenterElem hω)⁻¹ * (U.horiz r t.succ)⁻¹) * (U.vert r.castSucc t)⁻¹
          = (U.horiz r t.castSucc * su3CenterElem hω) * U.vert r.succ t *
            ((su3CenterElem hω)⁻¹ * (U.horiz r t.succ)⁻¹) * (U.vert r.castSucc t)⁻¹ := by
            rw [hc1]
      _ = U.horiz r t.castSucc * (su3CenterElem hω * U.vert r.succ t) *
            ((su3CenterElem hω)⁻¹ * (U.horiz r t.succ)⁻¹) * (U.vert r.castSucc t)⁻¹ := by
            simp only [mul_assoc]
      _ = U.horiz r t.castSucc * (U.vert r.succ t * su3CenterElem hω) *
            ((su3CenterElem hω)⁻¹ * (U.horiz r t.succ)⁻¹) * (U.vert r.castSucc t)⁻¹ := by
            rw [hc2]
      _ = U.horiz r t.castSucc * U.vert r.succ t * (U.horiz r t.succ)⁻¹ *
            (U.vert r.castSucc t)⁻¹ := by
            simp only [mul_assoc, mul_inv_cancel_left]
  · rfl

theorem centerSliceAct_wilsonAction {R T : ℕ} {ω : ℂ} (hω : ω ^ 3 = 1) (β : ℝ)
    (U : LinkConfig R T) :
    wilsonAction β (centerSliceAct hω U) = wilsonAction β U := by
  unfold wilsonAction
  refine congrArg ((β / 3) * ·) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_)
  refine congrArg (fun U' : SU3 => 3 - U'.mat.trace.re) ?_
  exact centerSliceAct_plaquette hω U r t

theorem centerSliceAct_polyakov {R T : ℕ} (hR : 0 < R) {ω : ℂ} (hω : ω ^ 3 = 1)
    (U : LinkConfig R T) (t : Fin (T + 1)) :
    horizLine (centerSliceAct hω U) t = su3CenterElem hω * horizLine U t := by
  rcases Nat.exists_eq_succ_of_ne_zero hR.ne' with ⟨R', rfl⟩
  unfold horizLine centerSliceAct
  rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
  have hhead : (0 : Fin (R' + 1)).1 = 0 := rfl
  simp only [hhead, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    mul_assoc]

/-- Prefix vertical link product `U^t(r, 0) * ... * U^t(r, t - 1)`. -/
noncomputable def vertPrefix {R T : ℕ} (U : LinkConfig R T) (r : Fin (R + 1)) :
    Fin (T + 1) → SU3
  | ⟨0, _⟩ => 1
  | ⟨t + 1, ht⟩ => vertPrefix U r ⟨t, by omega⟩ * U.vert r ⟨t, by omega⟩

/-- Axial-gauge transformation fixing every vertical link `U^t(r, t)` to `1`. -/
noncomputable def axialGauge {R T : ℕ} (U : LinkConfig R T) : GaugeTransform R T :=
  fun r t => vertPrefix U r t

theorem gaugeAct_axialGauge_vert {R T : ℕ} (U : LinkConfig R T) (r : Fin (R + 1)) (t : Fin T) :
    (gaugeAct (axialGauge U) U).vert r t = 1 := by
  rcases t with ⟨t, ht⟩
  simp only [gaugeAct, axialGauge]
  have hcast : (⟨t, ht⟩ : Fin T).castSucc = ⟨t, by omega⟩ := rfl
  have hsucc : (⟨t, ht⟩ : Fin T).succ = ⟨t + 1, by omega⟩ := rfl
  rw [hcast, hsucc, vertPrefix]
  simp only [mul_inv_cancel]

/-- Reconstruct horizontal links from `(bottom spatial row, plaquettes)` in axial gauge. -/
noncomputable def axialReconstruct {R T : ℕ} (base : Fin R → SU3) (plaq : Fin R → Fin T → SU3)
    (r : Fin R) : ℕ → SU3
  | 0 => base r
  | k + 1 =>
    if hk : k < T then (plaq r ⟨k, hk⟩)⁻¹ * axialReconstruct base plaq r k else 1

private theorem axialReconstruct_eq {R T : ℕ} (h : Fin R → Fin (T + 1) → SU3) (r : Fin R)
    (k : ℕ) (hk : k ≤ T) :
    axialReconstruct (fun r => h r 0) (fun r t => h r t.castSucc * (h r t.succ)⁻¹) r k =
      h r ⟨k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkT : k < T := by omega
    rw [axialReconstruct, dite_eq_left_of_eq_true (eq_true hkT), ih (by omega)]
    have hcast : (⟨k, hkT⟩ : Fin T).castSucc = ⟨k, by omega⟩ := rfl
    have hsucc : (⟨k, hkT⟩ : Fin T).succ = ⟨k + 1, by omega⟩ := rfl
    rw [hcast, hsucc, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Bijection between axial-gauge horizontal links and `(bottom spatial row, plaquette grid)`. -/
noncomputable def axialPlaquetteEquiv (R T : ℕ) :
    (Fin R → Fin (T + 1) → SU3) ≃ (Fin R → SU3) × (Fin R → Fin T → SU3) where
  toFun h := (fun r => h r 0, fun r t => h r t.castSucc * (h r t.succ)⁻¹)
  invFun p r t := axialReconstruct p.1 p.2 r t.1
  left_inv h := by
    ext1 r
    ext1 t
    exact axialReconstruct_eq h r t.1 (by omega)
  right_inv p := by
    rcases p with ⟨base, plaq⟩
    ext1
    · ext1 r
      rfl
    · ext1 r
      ext1 t
      dsimp only
      have hcast : t.castSucc.1 = t.1 := rfl
      have hsucc : t.succ.1 = t.1 + 1 := rfl
      rw [hcast, hsucc, axialReconstruct, dite_eq_left_of_eq_true (eq_true t.isLt)]
      have hfin : (⟨t.1, t.2⟩ : Fin T) = t := Fin.eta t t.2
      rw [hfin, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-! ### Pure-Gauge Vacuum Uniqueness and Non-Abelian Plaquette Product -/

/-- Prefix horizontal link product `U^x(0, t) * ... * U^x(r - 1, t)` along row `t`. -/
noncomputable def horizPrefix {R T : ℕ} (U : LinkConfig R T) (t : Fin (T + 1)) :
    Fin (R + 1) → SU3
  | ⟨0, _⟩ => 1
  | ⟨r + 1, hr⟩ => horizPrefix U t ⟨r, by omega⟩ * U.horiz ⟨r, by omega⟩ t

@[simp] theorem vertPrefix_zero {R T : ℕ} (U : LinkConfig R T) (r : Fin (R + 1)) :
    vertPrefix U r 0 = 1 := by
  change vertPrefix U r ⟨0, Nat.zero_lt_succ T⟩ = 1
  rw [vertPrefix]

@[simp] theorem horizPrefix_zero {R T : ℕ} (U : LinkConfig R T) (t : Fin (T + 1)) :
    horizPrefix U t 0 = 1 := by
  change horizPrefix U t ⟨0, Nat.zero_lt_succ R⟩ = 1
  rw [horizPrefix]

theorem gaugeAct_comp {R T : ℕ} (g₁ g₂ : GaugeTransform R T) (U : LinkConfig R T) :
    gaugeAct g₁ (gaugeAct g₂ U) = gaugeAct (fun r t => g₁ r t * g₂ r t) U := by
  apply LinkConfig.ext
  · funext r t; simp [gaugeAct, _root_.mul_inv_rev, mul_assoc]
  · funext r t; simp [gaugeAct, _root_.mul_inv_rev, mul_assoc]

theorem gaugeAct_one_transform {R T : ℕ} (U : LinkConfig R T) :
    gaugeAct (fun _ _ => 1) U = U := by
  apply LinkConfig.ext
  · funext r t; simp [gaugeAct]
  · funext r t; simp [gaugeAct]

theorem wilsonAction_one {R T : ℕ} (β : ℝ) : wilsonAction β (1 : LinkConfig R T) = 0 := by
  unfold wilsonAction
  have hterm : ∀ (r : Fin R) (t : Fin T),
      3 - (plaquette (1 : LinkConfig R T) r t).mat.trace.re = 0 := by
    intro r t
    have hp : plaquette (1 : LinkConfig R T) r t = 1 := by simp [plaquette]
    rw [hp, (SU3.trace_re_eq_three_iff 1).mpr rfl, sub_self]
  simp [hterm]

theorem wilsonAction_eq_zero_iff {R T : ℕ} {β : ℝ} (hβ : 0 < β) (U : LinkConfig R T) :
    wilsonAction β U = 0 ↔ ∃ g : GaugeTransform R T, U = gaugeAct g 1 := by
  constructor
  · intro hzero
    unfold wilsonAction at hzero
    have hsum : ∑ r : Fin R, ∑ t : Fin T, (3 - (plaquette U r t).mat.trace.re) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by positivity)
    have hplaq_one : ∀ (r : Fin R) (t : Fin T), plaquette U r t = 1 := by
      intro r t
      have hnn_inner : ∀ r' : Fin R,
          0 ≤ ∑ t' : Fin T, (3 - (plaquette U r' t').mat.trace.re) := fun r' =>
        Finset.sum_nonneg fun t' _ => by linarith [(plaquette U r' t').trace_re_le_three]
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hnn_inner r').mp hsum r
        (Finset.mem_univ r)
      have hcell := (Finset.sum_eq_zero_iff_of_nonneg fun t' _ => by
        linarith [(plaquette U r t').trace_re_le_three]).mp hrow t (Finset.mem_univ t)
      exact (SU3.trace_re_eq_three_iff _).mp (by linarith)
    let U' : LinkConfig R T := gaugeAct (axialGauge U) U
    have hU'_vert : ∀ r t, U'.vert r t = 1 := gaugeAct_axialGauge_vert U
    have hU'_plaq : ∀ r t, plaquette U' r t = 1 := by
      intro r t
      rw [show U' = gaugeAct (axialGauge U) U from rfl, plaquette_gaugeAct, hplaq_one r t,
        mul_one, mul_inv_cancel]
    have hU'_horiz_const : ∀ (r : Fin R) (t : Fin (T + 1)), U'.horiz r t = U'.horiz r 0 := by
      intro r ⟨k, hk⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkT : k < T := by omega
        have hp := hU'_plaq r ⟨k, hkT⟩
        unfold plaquette at hp
        rw [hU'_vert, hU'_vert, mul_one, inv_one, mul_one] at hp
        have hstep : U'.horiz r ⟨k + 1, hk⟩ = U'.horiz r ⟨k, by omega⟩ :=
          (mul_inv_eq_one.mp hp).symm
        exact hstep.trans (ih (by omega))
    let g' : GaugeTransform R T := fun r _ => (horizPrefix U' 0 r)⁻¹
    have hU'_eq : U' = gaugeAct g' 1 := by
      apply LinkConfig.ext
      · funext r t
        rw [hU'_horiz_const r t]
        simp only [gaugeAct, LinkConfig.one_horiz, mul_one, g', inv_inv]
        rcases r with ⟨r, hr⟩
        have hcast : (⟨r, hr⟩ : Fin R).castSucc = ⟨r, by omega⟩ := rfl
        have hsucc : (⟨r, hr⟩ : Fin R).succ = ⟨r + 1, by omega⟩ := rfl
        rw [hcast, hsucc, horizPrefix]
        simp only [inv_mul_cancel_left]
      · funext r t
        rw [hU'_vert r t]
        simp [gaugeAct, g']
    refine ⟨fun r t => (axialGauge U r t)⁻¹ * g' r t, ?_⟩
    rw [← gaugeAct_comp, ← hU'_eq, show U' = gaugeAct (axialGauge U) U from rfl, gaugeAct_comp]
    simp only [inv_mul_cancel]
    exact (gaugeAct_one_transform U).symm
  · rintro ⟨g, rfl⟩
    rw [wilsonAction_gauge_invariant, wilsonAction_one]

/-- Path-ordered parallel transport tail from `(0, 0)` to `(r, t)` along the bottom row then up. -/
noncomputable def plaquetteTail {R T : ℕ} (U : LinkConfig R T) (r : Fin R) (t : Fin T) : SU3 :=
  horizPrefix U 0 r.castSucc * vertPrefix U r.castSucc t.castSucc

/-- Plaquette `(r, t)` conjugated back to the basepoint `(0, 0)` along `plaquetteTail`. -/
noncomputable def conjPlaquette {R T : ℕ} (U : LinkConfig R T) (r : Fin R) (t : Fin T) : SU3 :=
  plaquetteTail U r t * plaquette U r t * (plaquetteTail U r t)⁻¹

private theorem list_prod_conj (g : SU3) (L : List SU3) :
    g * L.prod * g⁻¹ = (L.map fun x => g * x * g⁻¹).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, List.map_cons]
    rw [← ih]
    simp only [mul_assoc, inv_mul_cancel_left]

private theorem vertPrefix_last {R T : ℕ} (U : LinkConfig R T) (r : Fin (R + 1)) :
    vertPrefix U r (Fin.last T) = vertLine U r := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ T),
      vertPrefix U r ⟨k, by omega⟩ =
        (List.ofFn fun t : Fin k => U.vert r ⟨t.1, by omega⟩).prod by
    simpa [Fin.last, vertLine] using h T le_rfl
  intro k hk
  induction k with
  | zero =>
    change vertPrefix U r 0 = _
    simp
  | succ k ih =>
    rw [vertPrefix, ih (by omega), List.ofFn_succ', List.prod_concat]
    rfl

private theorem horizPrefix_last {R T : ℕ} (U : LinkConfig R T) (t : Fin (T + 1)) :
    horizPrefix U t (Fin.last R) = horizLine U t := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ R),
      horizPrefix U t ⟨k, by omega⟩ =
        (List.ofFn fun r : Fin k => U.horiz ⟨r.1, by omega⟩ t).prod by
    simpa [Fin.last, horizLine] using h R le_rfl
  intro k hk
  induction k with
  | zero =>
    change horizPrefix U t 0 = _
    simp
  | succ k ih =>
    rw [horizPrefix, ih (by omega), List.ofFn_succ', List.prod_concat]
    rfl

private theorem col_plaquette_prod {R T : ℕ} (U : LinkConfig R T) (r : Fin R) :
    (List.ofFn fun t : Fin T =>
        vertPrefix U r.castSucc t.castSucc * plaquette U r t *
          (vertPrefix U r.castSucc t.castSucc)⁻¹).prod =
      U.horiz r 0 * vertLine U r.succ *
        (U.horiz r (Fin.last T))⁻¹ * (vertLine U r.castSucc)⁻¹ := by
  let rung : Fin (T + 1) → SU3 := fun t =>
    vertPrefix U r.castSucc t * U.horiz r t * (vertPrefix U r.succ t)⁻¹
  have hstep : ∀ t : Fin T,
      vertPrefix U r.castSucc t.castSucc * plaquette U r t *
          (vertPrefix U r.castSucc t.castSucc)⁻¹ =
        rung t.castSucc * (rung t.succ)⁻¹ := by
    intro ⟨t, ht⟩
    have hvL : vertPrefix U r.castSucc ⟨t + 1, by omega⟩ =
        vertPrefix U r.castSucc ⟨t, by omega⟩ * U.vert r.castSucc ⟨t, ht⟩ := by
      rw [vertPrefix]
    have hvR : vertPrefix U r.succ ⟨t + 1, by omega⟩ =
        vertPrefix U r.succ ⟨t, by omega⟩ * U.vert r.succ ⟨t, ht⟩ := by
      rw [vertPrefix]
    simp only [rung, plaquette]
    have hcast : (⟨t, ht⟩ : Fin T).castSucc = ⟨t, by omega⟩ := rfl
    have hsucc : (⟨t, ht⟩ : Fin T).succ = ⟨t + 1, by omega⟩ := rfl
    rw [hcast, hsucc, hvL, hvR]
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have htele : ∀ (k : ℕ) (hk : k ≤ T),
      (List.ofFn fun t : Fin k =>
          rung ⟨t.1, by omega⟩ * (rung ⟨t.1 + 1, by omega⟩)⁻¹).prod =
        rung 0 * (rung ⟨k, by omega⟩)⁻¹ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ', List.prod_concat]
      have hsub : (List.ofFn fun i : Fin k =>
          rung ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩ *
            (rung ⟨(i.castSucc : Fin (k + 1)).1 + 1, by omega⟩)⁻¹) =
          List.ofFn fun t : Fin k =>
            rung ⟨t.1, by omega⟩ * (rung ⟨t.1 + 1, by omega⟩)⁻¹ := rfl
      rw [hsub, ih (by omega)]
      simp only [Fin.val_last, mul_assoc, inv_mul_cancel_left]
  have hlist :
      (List.ofFn fun t : Fin T =>
          vertPrefix U r.castSucc t.castSucc * plaquette U r t *
            (vertPrefix U r.castSucc t.castSucc)⁻¹) =
        List.ofFn fun t : Fin T =>
          rung ⟨t.1, by omega⟩ * (rung ⟨t.1 + 1, by omega⟩)⁻¹ := by
    congr 1; funext t; exact hstep t
  rw [hlist, htele T le_rfl]
  have hlast : (⟨T, by omega⟩ : Fin (T + 1)) = Fin.last T := rfl
  rw [hlast]
  simp only [rung, vertPrefix_zero, one_mul, inv_one, mul_one, vertPrefix_last]
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]

/-- Non-Abelian Stokes / plaquette-product identity for a rectangular Wilson loop. -/
theorem rectWilsonLoop_eq_plaquette_prod {R T : ℕ} (U : LinkConfig R T) :
    rectWilsonLoop U =
      ((List.ofFn fun r : Fin R =>
        (List.ofFn fun t : Fin T => conjPlaquette U r t).prod).reverse).prod := by
  have hcol : ∀ r : Fin R,
      (List.ofFn fun t : Fin T => conjPlaquette U r t).prod =
        horizPrefix U 0 r.castSucc *
          (U.horiz r 0 * vertLine U r.succ *
            (U.horiz r (Fin.last T))⁻¹ * (vertLine U r.castSucc)⁻¹) *
          (horizPrefix U 0 r.castSucc)⁻¹ := by
    intro r
    rw [← col_plaquette_prod U r, list_prod_conj, List.map_ofFn]
    congr 2
    funext t
    simp only [Function.comp_apply, conjPlaquette, plaquetteTail, _root_.mul_inv_rev, mul_assoc]
  have htele : ∀ (k : ℕ) (hk : k ≤ R),
      ((List.ofFn fun r : Fin k =>
          horizPrefix U 0 ⟨r.1, by omega⟩ *
            (U.horiz ⟨r.1, by omega⟩ 0 * vertLine U ⟨r.1 + 1, by omega⟩ *
              (U.horiz ⟨r.1, by omega⟩ (Fin.last T))⁻¹ *
              (vertLine U ⟨r.1, by omega⟩)⁻¹) *
            (horizPrefix U 0 ⟨r.1, by omega⟩)⁻¹).reverse).prod =
        horizPrefix U 0 ⟨k, by omega⟩ * vertLine U ⟨k, by omega⟩ *
          (horizPrefix U (Fin.last T) ⟨k, by omega⟩)⁻¹ * (vertLine U 0)⁻¹ := by
    intro k hk
    induction k with
    | zero =>
      change (List.ofFn _).reverse.prod =
        horizPrefix U 0 0 * vertLine U 0 * (horizPrefix U (Fin.last T) 0)⁻¹ * (vertLine U 0)⁻¹
      simp
    | succ k ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons]
      have hsub : (List.ofFn fun i : Fin k =>
          horizPrefix U 0 ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩ *
            (U.horiz ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩ 0 *
              vertLine U ⟨(i.castSucc : Fin (k + 1)).1 + 1, by omega⟩ *
              (U.horiz ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩ (Fin.last T))⁻¹ *
              (vertLine U ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩)⁻¹) *
            (horizPrefix U 0 ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩)⁻¹) =
          List.ofFn fun r : Fin k =>
            horizPrefix U 0 ⟨r.1, by omega⟩ *
              (U.horiz ⟨r.1, by omega⟩ 0 * vertLine U ⟨r.1 + 1, by omega⟩ *
                (U.horiz ⟨r.1, by omega⟩ (Fin.last T))⁻¹ *
                (vertLine U ⟨r.1, by omega⟩)⁻¹) *
              (horizPrefix U 0 ⟨r.1, by omega⟩)⁻¹ := rfl
      rw [hsub, ih (by omega)]
      have hh0 : horizPrefix U 0 ⟨k + 1, by omega⟩ =
          horizPrefix U 0 ⟨k, by omega⟩ * U.horiz ⟨k, by omega⟩ 0 := by rw [horizPrefix]
      have hhT : horizPrefix U (Fin.last T) ⟨k + 1, by omega⟩ =
          horizPrefix U (Fin.last T) ⟨k, by omega⟩ * U.horiz ⟨k, by omega⟩ (Fin.last T) := by
        rw [horizPrefix]
      rw [hh0, hhT]
      simp only [Fin.val_last, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hofFn :
      (List.ofFn fun r : Fin R => (List.ofFn fun t : Fin T => conjPlaquette U r t).prod) =
        List.ofFn fun r : Fin R =>
          horizPrefix U 0 ⟨r.1, by omega⟩ *
            (U.horiz ⟨r.1, by omega⟩ 0 * vertLine U ⟨r.1 + 1, by omega⟩ *
              (U.horiz ⟨r.1, by omega⟩ (Fin.last T))⁻¹ *
              (vertLine U ⟨r.1, by omega⟩)⁻¹) *
            (horizPrefix U 0 ⟨r.1, by omega⟩)⁻¹ := by
    congr 1; funext r; exact hcol r
  rw [hofFn, htele R le_rfl]
  have hlast : (⟨R, by omega⟩ : Fin (R + 1)) = Fin.last R := rfl
  rw [hlast, horizPrefix_last, horizPrefix_last]
  rfl

theorem vertPrefix_eq_one_of_axial {R T : ℕ} {U : LinkConfig R T}
    (hvert : ∀ r t, U.vert r t = 1) (r : Fin (R + 1)) (t : Fin (T + 1)) :
    vertPrefix U r t = 1 := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => exact vertPrefix_zero U r
  | succ k ih =>
    rw [vertPrefix, ih (by omega), hvert, mul_one]

theorem horizPrefix_eq_one_of_unit_base {R T : ℕ} {U : LinkConfig R T}
    (hbase : ∀ r, U.horiz r 0 = 1) (r : Fin (R + 1)) :
    horizPrefix U 0 r = 1 := by
  rcases r with ⟨k, hk⟩
  induction k with
  | zero => exact horizPrefix_zero U 0
  | succ k ih =>
    rw [horizPrefix, ih (by omega), hbase, mul_one]

/-- In axial gauge (`U^t = 1`), `rectWilsonLoop` factors into bottom-conjugated columns. -/
theorem rectWilsonLoop_axial {R T : ℕ} {U : LinkConfig R T}
    (hvert : ∀ r t, U.vert r t = 1) :
    rectWilsonLoop U =
      ((List.ofFn fun r : Fin R =>
        horizPrefix U 0 r.castSucc *
          (List.ofFn fun t : Fin T => plaquette U r t).prod *
          (horizPrefix U 0 r.castSucc)⁻¹).reverse).prod := by
  rw [rectWilsonLoop_eq_plaquette_prod]
  congr 3
  funext r
  rw [list_prod_conj, List.map_ofFn]
  congr 2
  funext t
  simp only [Function.comp_apply, conjPlaquette, plaquetteTail,
    vertPrefix_eq_one_of_axial hvert, mul_one]

/-- In axial gauge with unit bottom row, `rectWilsonLoop` is a direct product of plaquettes. -/
theorem rectWilsonLoop_axial_unit_base {R T : ℕ} {U : LinkConfig R T}
    (hvert : ∀ r t, U.vert r t = 1) (hbase : ∀ r, U.horiz r 0 = 1) :
    rectWilsonLoop U =
      ((List.ofFn fun r : Fin R =>
        (List.ofFn fun t : Fin T => plaquette U r t).prod).reverse).prod := by
  rw [rectWilsonLoop_axial hvert]
  congr 3
  funext r
  rw [horizPrefix_eq_one_of_unit_base hbase, one_mul, inv_one, mul_one]

/-- Bundled `thm:su3-gauge-invariance` theorem. -/
theorem thm_su3_gauge_invariance {R T : ℕ} (hR : 0 < R) {β : ℝ} (hβ : 0 ≤ β)
    (g : GaugeTransform R T) (U : LinkConfig R T) (r : Fin R) (t : Fin T) {ω : ℂ}
    (hω : ω ^ 3 = 1) :
    plaquette (gaugeAct g U) r t =
        g r.castSucc t.castSucc * plaquette U r t * (g r.castSucc t.castSucc)⁻¹ ∧
      wilsonAction β (gaugeAct g U) = wilsonAction β U ∧
      (rectWilsonLoop (gaugeAct g U)).mat.trace = (rectWilsonLoop U).mat.trace ∧
      su3CenterElem hω * U.horiz r t.castSucc = U.horiz r t.castSucc * su3CenterElem hω ∧
      wilsonAction β (centerSliceAct hω U) = wilsonAction β U ∧
      horizLine (centerSliceAct hω U) t.castSucc =
        su3CenterElem hω * horizLine U t.castSucc ∧
      (∀ r' t', (gaugeAct (axialGauge U) U).vert r' t' = 1) ∧
      0 ≤ wilsonAction β U :=
  ⟨plaquette_gaugeAct g U r t, wilsonAction_gauge_invariant β g U,
    rectWilsonLoop_trace_gauge_invariant g U, su3CenterElem_comm hω (U.horiz r t.castSucc),
    centerSliceAct_wilsonAction hω β U, centerSliceAct_polyakov hR hω U t.castSucc,
    gaugeAct_axialGauge_vert U, wilsonAction_nonneg hβ U⟩

/-! ### Steiner 3-Cusped Deltoid Geometry (`thm:su3-deltoid`) -/

/-- Normalized trace `w(θ₁, θ₂) = (1/3) (e^{iθ₁} + e^{iθ₂} + e^{-i(θ₁+θ₂)})` in `ℂ`. -/
noncomputable def su3CharTrace (θ₁ θ₂ : ℝ) : ℂ :=
  (1 / 3 : ℂ) *
    (Complex.exp (Complex.I * θ₁) + Complex.exp (Complex.I * θ₂) +
      Complex.exp (-Complex.I * (θ₁ + θ₂)))

/-- Real part `su3Trace θ₁ θ₂ = cos θ₁ + cos θ₂ + cos (θ₁ + θ₂)`. -/
noncomputable def su3Trace (θ₁ θ₂ : ℝ) : ℝ :=
  Real.cos θ₁ + Real.cos θ₂ + Real.cos (θ₁ + θ₂)

theorem su3CharTrace_re (θ₁ θ₂ : ℝ) :
    (su3CharTrace θ₁ θ₂).re = su3Trace θ₁ θ₂ / 3 := by
  unfold su3CharTrace su3Trace
  have h1 : (Complex.exp (Complex.I * (θ₁ : ℂ))).re = Real.cos θ₁ := by
    rw [mul_comm Complex.I (θ₁ : ℂ), Complex.exp_ofReal_mul_I_re]
  have h2 : (Complex.exp (Complex.I * (θ₂ : ℂ))).re = Real.cos θ₂ := by
    rw [mul_comm Complex.I (θ₂ : ℂ), Complex.exp_ofReal_mul_I_re]
  have h3 : (Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))).re = Real.cos (θ₁ + θ₂) := by
    have hneg : -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hneg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hone_third : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hone_third, Complex.re_ofReal_mul]
  simp only [Complex.add_re, h1, h2, h3]
  ring

theorem su3CharTrace_im (θ₁ θ₂ : ℝ) :
    (su3CharTrace θ₁ θ₂).im = (Real.sin θ₁ + Real.sin θ₂ - Real.sin (θ₁ + θ₂)) / 3 := by
  unfold su3CharTrace
  have h1 : (Complex.exp (Complex.I * (θ₁ : ℂ))).im = Real.sin θ₁ := by
    rw [mul_comm Complex.I (θ₁ : ℂ), Complex.exp_ofReal_mul_I_im]
  have h2 : (Complex.exp (Complex.I * (θ₂ : ℂ))).im = Real.sin θ₂ := by
    rw [mul_comm Complex.I (θ₂ : ℂ), Complex.exp_ofReal_mul_I_im]
  have h3 : (Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))).im = -Real.sin (θ₁ + θ₂) := by
    have hneg : -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hneg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hone_third : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hone_third, Complex.im_ofReal_mul]
  simp only [Complex.add_im, h1, h2, h3]
  ring

/-- Steiner 3-cusped hypocycloid quartic polynomial
`1 + 8(x³ - 3xy²) - 6(x² + y²) - 3(x² + y²)²`. -/
def su3DeltoidPoly (x y : ℝ) : ℝ :=
  1 + 8 * (x ^ 3 - 3 * x * y ^ 2) - 6 * (x ^ 2 + y ^ 2) - 3 * (x ^ 2 + y ^ 2) ^ 2

/-- Vandermonde squared weight `64 sin²((θ₁ - θ₂)/2) sin²((2θ₂ + θ₁)/2) sin²((2θ₁ + θ₂)/2)`. -/
noncomputable def su3VandermondeSq (θ₁ θ₂ : ℝ) : ℝ :=
  64 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 * Real.sin ((2 * θ₂ + θ₁) / 2) ^ 2 *
    Real.sin ((2 * θ₁ + θ₂) / 2) ^ 2

/-- Parametric Steiner deltoid boundary `φ ↦ (1/3) (2 e^{iφ} + e^{-2iφ})`. -/
noncomputable def su3DeltoidBoundary (φ : ℝ) : ℂ :=
  (1 / 3 : ℂ) * (2 * Complex.exp (Complex.I * φ) + Complex.exp (-2 * Complex.I * φ))

private theorem normSq_exp_sub_exp (a b : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)) =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
  have ha : Complex.exp (Complex.I * a) = (Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (a : ℂ), Complex.exp_ofReal_mul_I]
  have hb : Complex.exp (Complex.I * b) = (Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (b : ℂ), Complex.exp_ofReal_mul_I]
  rw [ha, hb]
  have hsub :
      ((Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I) -
          ((Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I) =
        ((Real.cos a - Real.cos b : ℝ) : ℂ) + ((Real.sin a - Real.sin b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsub, Complex.normSq_add_mul_I]
  have hcos : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b :=
    Real.cos_sub a b
  have hhalf : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
    have hd := Real.cos_two_mul ((a - b) / 2)
    have h2 : 2 * ((a - b) / 2) = a - b := by ring
    rw [h2] at hd
    linarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

theorem su3VandermondeSq_eq_normSq (θ₁ θ₂ : ℝ) :
    let z₁ : ℂ := Complex.exp (Complex.I * θ₁)
    let z₂ : ℂ := Complex.exp (Complex.I * θ₂)
    let z₃ : ℂ := Complex.exp (-Complex.I * (θ₁ + θ₂))
    su3VandermondeSq θ₁ θ₂ = Complex.normSq ((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)) := by
  intro z₁ z₂ z₃
  have hz3 : z₃ = Complex.exp (Complex.I * (-(θ₁ + θ₂) : ℝ)) := by
    simp only [z₃]
    congr 1
    push_cast
    ring
  rw [map_mul, map_mul, normSq_exp_sub_exp θ₁ θ₂, hz3,
    normSq_exp_sub_exp θ₂ (-(θ₁ + θ₂)), normSq_exp_sub_exp (-(θ₁ + θ₂)) θ₁]
  have hs1 : (θ₂ - -(θ₁ + θ₂)) / 2 = (2 * θ₂ + θ₁) / 2 := by ring
  have hs2 : (-(θ₁ + θ₂) - θ₁) / 2 = -((2 * θ₁ + θ₂) / 2) := by ring
  rw [hs1, hs2, Real.sin_neg, neg_sq]
  unfold su3VandermondeSq
  ring

theorem su3VandermondeSq_eq_deltoid (θ₁ θ₂ : ℝ) :
    su3VandermondeSq θ₁ θ₂ =
      27 * su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im := by
  set z₁ : ℂ := Complex.exp (Complex.I * θ₁)
  set z₂ : ℂ := Complex.exp (Complex.I * θ₂)
  set z₃ : ℂ := Complex.exp (-Complex.I * (θ₁ + θ₂))
  set D : ℂ := (z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)
  have hz1_star : star z₁ = z₁⁻¹ := by
    have h : z₁ * star z₁ = 1 := by
      rw [Complex.star_def, Complex.mul_conj']
      have hn : ‖z₁‖ = 1 := by
        simp only [z₁]
        rw [mul_comm Complex.I (θ₁ : ℂ)]
        exact Complex.norm_exp_ofReal_mul_I θ₁
      rw [hn]
      simp
    exact eq_inv_of_mul_eq_one_right h
  have hz2_star : star z₂ = z₂⁻¹ := by
    have h : z₂ * star z₂ = 1 := by
      rw [Complex.star_def, Complex.mul_conj']
      have hn : ‖z₂‖ = 1 := by
        simp only [z₂]
        rw [mul_comm Complex.I (θ₂ : ℂ)]
        exact Complex.norm_exp_ofReal_mul_I θ₂
      rw [hn]
      simp
    exact eq_inv_of_mul_eq_one_right h
  have hz3_star : star z₃ = z₃⁻¹ := by
    have h : z₃ * star z₃ = 1 := by
      rw [Complex.star_def, Complex.mul_conj']
      have harg : -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hn : ‖z₃‖ = 1 := by
        rw [show z₃ = Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) from rfl, harg]
        exact Complex.norm_exp_ofReal_mul_I (-(θ₁ + θ₂))
      rw [hn]
      simp
    exact eq_inv_of_mul_eq_one_right h
  have hprod : z₁ * z₂ * z₃ = 1 := by
    simp only [z₁, z₂, z₃, ← Complex.exp_add]
    have hsum :
        Complex.I * (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) + -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = 0 := by
      ring
    rw [hsum, Complex.exp_zero]
  have hz1_ne : z₁ ≠ 0 := Complex.exp_ne_zero _
  have hz2_ne : z₂ ≠ 0 := Complex.exp_ne_zero _
  have hz3_ne : z₃ ≠ 0 := Complex.exp_ne_zero _
  have hstar_D : star D = -D := by
    have hz1_inv : z₁⁻¹ = z₂ * z₃ := inv_eq_of_mul_eq_one_right (by linear_combination hprod)
    have hz2_inv : z₂⁻¹ = z₁ * z₃ := inv_eq_of_mul_eq_one_right (by linear_combination hprod)
    have hz3_inv : z₃⁻¹ = z₁ * z₂ := inv_eq_of_mul_eq_one_right (by linear_combination hprod)
    simp only [D, star_mul, star_sub, hz1_star, hz2_star, hz3_star, hz1_inv, hz2_inv, hz3_inv]
    calc
      (z₁ * z₂ - z₂ * z₃) * ((z₁ * z₃ - z₁ * z₂) * (z₂ * z₃ - z₁ * z₃))
          = (z₁ * z₂ * z₃) * (-((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁))) := by ring
      _ = -((z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)) := by rw [hprod, one_mul]
  have hns : (Complex.normSq D : ℂ) = -D ^ 2 := by
    have h1 : (Complex.normSq D : ℂ) = D * star D := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [h1, hstar_D]
    ring
  set w : ℂ := su3CharTrace θ₁ θ₂
  have he1 : z₁ + z₂ + z₃ = 3 * w := by
    simp only [w, su3CharTrace, z₁, z₂, z₃]
    ring
  have he2 : z₁ * z₂ + z₂ * z₃ + z₃ * z₁ = 3 * star w := by
    have hstar_w : star w = (1 / 3 : ℂ) * (z₁⁻¹ + z₂⁻¹ + z₃⁻¹) := by
      simp only [w, su3CharTrace, z₁, z₂, z₃, star_mul, star_add, hz1_star, hz2_star, hz3_star]
      have hc : star (1 / 3 : ℂ) = (1 / 3 : ℂ) := by
        rw [Complex.star_def, Complex.conj_eq_iff_re]
        simp
      rw [hc]
      ring
    have hz1_inv : z₁⁻¹ = z₂ * z₃ := inv_eq_of_mul_eq_one_right (by linear_combination hprod)
    have hz2_inv : z₂⁻¹ = z₁ * z₃ := inv_eq_of_mul_eq_one_right (by linear_combination hprod)
    have hz3_inv : z₃⁻¹ = z₁ * z₂ := inv_eq_of_mul_eq_one_right (by linear_combination hprod)
    rw [hstar_w, hz1_inv, hz2_inv, hz3_inv]
    ring
  have hdisc :
      -D ^ 2 = -( (z₁ + z₂ + z₃) ^ 2 * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) ^ 2 -
          4 * (z₁ + z₂ + z₃) ^ 3 - 4 * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) ^ 3 +
          18 * (z₁ + z₂ + z₃) * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) - 27 ) := by
    -- Expand with `z₁ * z₂ * z₃ = 1`: subtract and factor by `z₁ * z₂ * z₃ - 1`
    have hpoly :
        (z₁ - z₂) ^ 2 * (z₂ - z₃) ^ 2 * (z₃ - z₁) ^ 2 -
          ((z₁ + z₂ + z₃) ^ 2 * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) ^ 2 -
            4 * (z₁ + z₂ + z₃) ^ 3 * (z₁ * z₂ * z₃) -
            4 * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) ^ 3 +
            18 * (z₁ + z₂ + z₃) * (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) * (z₁ * z₂ * z₃) -
            27 * (z₁ * z₂ * z₃) ^ 2) = 0 := by ring
    rw [hprod] at hpoly
    simp only [D]
    have hsq : D ^ 2 = (z₁ - z₂) ^ 2 * (z₂ - z₃) ^ 2 * (z₃ - z₁) ^ 2 := by
      simp only [D]; ring
    rw [hsq]
    linear_combination -hpoly
  set x : ℝ := w.re
  set y : ℝ := w.im
  have hw_eq : w = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hstar_eq : star w = (x : ℂ) - (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [x, y]
  have hcalc : (Complex.normSq D : ℂ) = ((27 * su3DeltoidPoly x y : ℝ) : ℂ) := by
    conv_lhs => rw [hns, hdisc, he1, he2, hstar_eq, hw_eq]
    unfold su3DeltoidPoly
    push_cast
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hi4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
      norm_num
    ring_nf
    simp only [hi2, hi4]
    ring
  have hre := congrArg Complex.re hcalc
  simp only [Complex.ofReal_re] at hre
  rw [su3VandermondeSq_eq_normSq θ₁ θ₂]
  exact hre

theorem su3DeltoidPoly_nonneg (θ₁ θ₂ : ℝ) :
    0 ≤ su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im := by
  have h := su3VandermondeSq_eq_deltoid θ₁ θ₂
  have hnn : 0 ≤ su3VandermondeSq θ₁ θ₂ := by
    unfold su3VandermondeSq
    positivity
  linarith

theorem su3DeltoidPoly_eq_zero_iff (θ₁ θ₂ : ℝ) :
    su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im = 0 ↔
      Complex.exp (Complex.I * θ₁) = Complex.exp (Complex.I * θ₂) ∨
        Complex.exp (Complex.I * θ₂) = Complex.exp (-Complex.I * (θ₁ + θ₂)) ∨
        Complex.exp (-Complex.I * (θ₁ + θ₂)) = Complex.exp (Complex.I * θ₁) := by
  have h1 : 27 * su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im =
      Complex.normSq ((Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)) *
        (Complex.exp (Complex.I * θ₂) - Complex.exp (-Complex.I * (θ₁ + θ₂))) *
        (Complex.exp (-Complex.I * (θ₁ + θ₂)) - Complex.exp (Complex.I * θ₁))) := by
    rw [← su3VandermondeSq_eq_deltoid, su3VandermondeSq_eq_normSq]
  constructor
  · intro hz
    rw [hz, mul_zero] at h1
    have hzero : (Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)) *
        (Complex.exp (Complex.I * θ₂) - Complex.exp (-Complex.I * (θ₁ + θ₂))) *
        (Complex.exp (-Complex.I * (θ₁ + θ₂)) - Complex.exp (Complex.I * θ₁)) = 0 :=
      Complex.normSq_eq_zero.mp h1.symm
    rcases mul_eq_zero.mp hzero with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact Or.inl (sub_eq_zero.mp h1')
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  · intro heq
    have hzero : (Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)) *
        (Complex.exp (Complex.I * θ₂) - Complex.exp (-Complex.I * (θ₁ + θ₂))) *
        (Complex.exp (-Complex.I * (θ₁ + θ₂)) - Complex.exp (Complex.I * θ₁)) = 0 := by
      rcases heq with h | h | h
      · rw [h, sub_self, zero_mul, zero_mul]
      · rw [h, sub_self, mul_zero, zero_mul]
      · rw [h, sub_self, mul_zero]
    rw [hzero, map_zero] at h1
    linarith

theorem su3Deltoid_boundary_of_eq_zero {θ₁ θ₂ : ℝ}
    (hz : su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im = 0) :
    ∃ φ : ℝ, su3CharTrace θ₁ θ₂ = su3DeltoidBoundary φ := by
  rcases (su3DeltoidPoly_eq_zero_iff θ₁ θ₂).mp hz with h | h | h
  · refine ⟨θ₁, ?_⟩
    unfold su3CharTrace su3DeltoidBoundary
    have h3 : Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) =
        Complex.exp (-2 * Complex.I * (θ₁ : ℂ)) := by
      have hm : Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)) *
          Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        have : Complex.I * (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) +
            -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = 0 := by ring
        rw [this, Complex.exp_zero]
      have hm2 : Complex.exp (Complex.I * (θ₁ : ℂ)) ^ 2 *
          Complex.exp (-2 * Complex.I * (θ₁ : ℂ)) = 1 := by
        rw [sq, ← Complex.exp_add, ← Complex.exp_add]
        have : Complex.I * (θ₁ : ℂ) + Complex.I * (θ₁ : ℂ) +
            -2 * Complex.I * (θ₁ : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      have hsq_eq : Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)) =
          Complex.exp (Complex.I * (θ₁ : ℂ)) ^ 2 := by rw [h, sq]
      rw [hsq_eq] at hm
      exact mul_left_cancel₀ (pow_ne_zero 2 (Complex.exp_ne_zero _)) (hm.trans hm2.symm)
    rw [← h, h3]
    ring
  · refine ⟨θ₂, ?_⟩
    unfold su3CharTrace su3DeltoidBoundary
    have h1 : Complex.exp (Complex.I * (θ₁ : ℂ)) = Complex.exp (-2 * Complex.I * (θ₂ : ℂ)) := by
      have hm : Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)) *
          Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        have : Complex.I * (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) +
            -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = 0 := by ring
        rw [this, Complex.exp_zero]
      have hm2 : Complex.exp (-2 * Complex.I * (θ₂ : ℂ)) *
          Complex.exp (Complex.I * (θ₂ : ℂ)) ^ 2 = 1 := by
        rw [sq, ← Complex.exp_add, ← Complex.exp_add]
        have : -2 * Complex.I * (θ₂ : ℂ) + (Complex.I * (θ₂ : ℂ) + Complex.I * (θ₂ : ℂ)) = 0 := by
          ring
        rw [this, Complex.exp_zero]
      rw [← h, mul_assoc, ← sq] at hm
      exact mul_right_cancel₀ (pow_ne_zero 2 (Complex.exp_ne_zero _)) (hm.trans hm2.symm)
    rw [← h, h1]
    ring
  · refine ⟨θ₁, ?_⟩
    unfold su3CharTrace su3DeltoidBoundary
    have h2 : Complex.exp (Complex.I * (θ₂ : ℂ)) = Complex.exp (-2 * Complex.I * (θ₁ : ℂ)) := by
      have hm : Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)) *
          Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        have : Complex.I * (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) +
            -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) = 0 := by ring
        rw [this, Complex.exp_zero]
      have hm2 : Complex.exp (Complex.I * (θ₁ : ℂ)) ^ 2 *
          Complex.exp (-2 * Complex.I * (θ₁ : ℂ)) = 1 := by
        rw [sq, ← Complex.exp_add, ← Complex.exp_add]
        have : Complex.I * (θ₁ : ℂ) + Complex.I * (θ₁ : ℂ) +
            -2 * Complex.I * (θ₁ : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      rw [h] at hm
      have hm' : Complex.exp (Complex.I * (θ₁ : ℂ)) ^ 2 *
          Complex.exp (Complex.I * (θ₂ : ℂ)) = 1 := by
        calc
          Complex.exp (Complex.I * (θ₁ : ℂ)) ^ 2 * Complex.exp (Complex.I * (θ₂ : ℂ))
              = Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)) *
                Complex.exp (Complex.I * (θ₁ : ℂ)) := by ring
          _ = 1 := hm
      exact mul_left_cancel₀ (pow_ne_zero 2 (Complex.exp_ne_zero _)) (hm'.trans hm2.symm)
    rw [h, h2]
    ring

theorem su3DeltoidBoundary_eq_diag (φ : ℝ) :
    su3DeltoidBoundary φ = su3CharTrace φ φ := by
  unfold su3DeltoidBoundary su3CharTrace
  have h2 : (-2 * Complex.I * (φ : ℂ)) = -Complex.I * ((φ : ℂ) + (φ : ℂ)) := by ring
  rw [h2]
  ring

theorem su3CharTrace_z3_rot (θ₁ θ₂ : ℝ) :
    su3CharTrace (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3) =
      Complex.exp (2 * Real.pi / 3 * Complex.I) * su3CharTrace θ₁ θ₂ := by
  unfold su3CharTrace
  have h1 : Complex.I * ((θ₁ + 2 * Real.pi / 3 : ℝ) : ℂ) =
      (2 * Real.pi / 3 * Complex.I) + Complex.I * (θ₁ : ℂ) := by push_cast; ring
  have h2 : Complex.I * ((θ₂ + 2 * Real.pi / 3 : ℝ) : ℂ) =
      (2 * Real.pi / 3 * Complex.I) + Complex.I * (θ₂ : ℂ) := by push_cast; ring
  have h3 : -Complex.I * (((θ₁ + 2 * Real.pi / 3 : ℝ) : ℂ) + ((θ₂ + 2 * Real.pi / 3 : ℝ) : ℂ)) =
      (-4 * Real.pi / 3 * Complex.I) + (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) := by
    push_cast; ring
  have h4 : Complex.exp (-4 * Real.pi / 3 * Complex.I) =
      Complex.exp (2 * Real.pi / 3 * Complex.I) := by
    have hadd : (2 * Real.pi / 3 * Complex.I) =
        (-4 * Real.pi / 3 * Complex.I) + (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2, h3, Complex.exp_add, Complex.exp_add, Complex.exp_add, h4]
  ring

theorem su3CharTrace_conj_symm (θ₁ θ₂ : ℝ) :
    su3CharTrace (-θ₁) (-θ₂) = star (su3CharTrace θ₁ θ₂) := by
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re, su3CharTrace_re, su3CharTrace_re]
    unfold su3Trace
    have h : -θ₁ + -θ₂ = -(θ₁ + θ₂) := by ring
    rw [h, Real.cos_neg, Real.cos_neg, Real.cos_neg]
  · rw [Complex.star_def, Complex.conj_im, su3CharTrace_im, su3CharTrace_im]
    have h : -θ₁ + -θ₂ = -(θ₁ + θ₂) := by ring
    rw [h, Real.sin_neg, Real.sin_neg, Real.sin_neg]
    ring

theorem su3Trace_bounds (θ₁ θ₂ : ℝ) :
    -(3 / 2 : ℝ) ≤ su3Trace θ₁ θ₂ ∧ su3Trace θ₁ θ₂ ≤ 3 := by
  unfold su3Trace
  refine ⟨?_, ?_⟩
  · have ha : θ₁ = (θ₁ + θ₂) / 2 + (θ₁ - θ₂) / 2 := by ring
    have hb : θ₂ = (θ₁ + θ₂) / 2 - (θ₁ - θ₂) / 2 := by ring
    have hsum : Real.cos θ₁ + Real.cos θ₂ =
        2 * Real.cos ((θ₁ + θ₂) / 2) * Real.cos ((θ₁ - θ₂) / 2) := by
      have h1 : Real.cos θ₁ =
          Real.cos ((θ₁ + θ₂) / 2) * Real.cos ((θ₁ - θ₂) / 2) -
            Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2) := by
        conv_lhs => rw [ha, Real.cos_add]
      have h2 : Real.cos θ₂ =
          Real.cos ((θ₁ + θ₂) / 2) * Real.cos ((θ₁ - θ₂) / 2) +
            Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2) := by
        conv_lhs => rw [hb, Real.cos_sub]
      rw [h1, h2]
      ring
    have hd : Real.cos (θ₁ + θ₂) = 2 * Real.cos ((θ₁ + θ₂) / 2) ^ 2 - 1 := by
      have htwo := Real.cos_two_mul ((θ₁ + θ₂) / 2)
      have hc : 2 * ((θ₁ + θ₂) / 2) = θ₁ + θ₂ := by ring
      rw [hc] at htwo
      exact htwo
    rw [hsum, hd]
    have hcos_sq : Real.cos ((θ₁ - θ₂) / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hsq : 0 ≤ 2 * (Real.cos ((θ₁ + θ₂) / 2) + Real.cos ((θ₁ - θ₂) / 2) / 2) ^ 2 := by
      positivity
    linarith
  · linarith [Real.cos_le_one θ₁, Real.cos_le_one θ₂, Real.cos_le_one (θ₁ + θ₂)]

theorem su3CharTrace_box_bounds (θ₁ θ₂ : ℝ) :
    (-(1 / 2 : ℝ) ≤ (su3CharTrace θ₁ θ₂).re ∧ (su3CharTrace θ₁ θ₂).re ≤ 1) ∧
      (-(Real.sqrt 3 / 2) ≤ (su3CharTrace θ₁ θ₂).im ∧
        (su3CharTrace θ₁ θ₂).im ≤ Real.sqrt 3 / 2) := by
  have hre_bound : ∀ a b : ℝ, -(1 / 2 : ℝ) ≤ (su3CharTrace a b).re ∧ (su3CharTrace a b).re ≤ 1 := by
    intro a b
    rw [su3CharTrace_re]
    rcases su3Trace_bounds a b with ⟨hlo, hhi⟩
    constructor <;> linarith
  refine ⟨hre_bound θ₁ θ₂, ?_⟩
  have hrot_pos :
      (su3CharTrace (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3)).re =
        -(1 / 2 : ℝ) * (su3CharTrace θ₁ θ₂).re -
          (Real.sqrt 3 / 2) * (su3CharTrace θ₁ θ₂).im := by
    rw [su3CharTrace_z3_rot]
    have harg : (2 * Real.pi / 3 * Complex.I : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; rfl
    rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hc, hs]
  have hrot_neg :
      (su3CharTrace (θ₁ + 4 * Real.pi / 3) (θ₂ + 4 * Real.pi / 3)).re =
        -(1 / 2 : ℝ) * (su3CharTrace θ₁ θ₂).re +
          (Real.sqrt 3 / 2) * (su3CharTrace θ₁ θ₂).im := by
    have hshift : su3CharTrace (θ₁ + 4 * Real.pi / 3) (θ₂ + 4 * Real.pi / 3) =
        Complex.exp (2 * Real.pi / 3 * Complex.I) *
          su3CharTrace (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3) := by
      have : θ₁ + 4 * Real.pi / 3 = (θ₁ + 2 * Real.pi / 3) + 2 * Real.pi / 3 := by ring
      have this2 : θ₂ + 4 * Real.pi / 3 = (θ₂ + 2 * Real.pi / 3) + 2 * Real.pi / 3 := by ring
      rw [this, this2, su3CharTrace_z3_rot]
    rw [hshift, su3CharTrace_z3_rot, ← mul_assoc, ← Complex.exp_add]
    have harg : (2 * Real.pi / 3 * Complex.I + 2 * Real.pi / 3 * Complex.I) =
        ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hc : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
    have hs : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
    rw [hc, hs]
    ring
  have h1 := (hre_bound θ₁ θ₂).1
  have h2 := (hre_bound (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3)).1
  have h3 := (hre_bound (θ₁ + 4 * Real.pi / 3) (θ₂ + 4 * Real.pi / 3)).1
  rw [hrot_pos] at h2
  rw [hrot_neg] at h3
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := by positivity
  constructor <;> nlinarith

/-- Bundled `thm:su3-deltoid` theorem. -/
theorem thm_su3_deltoid (θ₁ θ₂ φ : ℝ) :
    su3VandermondeSq θ₁ θ₂ =
        27 * su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im ∧
      0 ≤ su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im ∧
      (su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im = 0 ↔
        Complex.exp (Complex.I * θ₁) = Complex.exp (Complex.I * θ₂) ∨
          Complex.exp (Complex.I * θ₂) = Complex.exp (-Complex.I * (θ₁ + θ₂)) ∨
          Complex.exp (-Complex.I * (θ₁ + θ₂)) = Complex.exp (Complex.I * θ₁)) ∧
      (su3DeltoidPoly (su3CharTrace θ₁ θ₂).re (su3CharTrace θ₁ θ₂).im = 0 →
        ∃ ψ : ℝ, su3CharTrace θ₁ θ₂ = su3DeltoidBoundary ψ) ∧
      su3DeltoidPoly (su3DeltoidBoundary φ).re (su3DeltoidBoundary φ).im = 0 ∧
      su3CharTrace 0 0 = 1 ∧
      su3CharTrace (2 * Real.pi / 3) (2 * Real.pi / 3) =
        Complex.exp (2 * Real.pi / 3 * Complex.I) ∧
      su3CharTrace (-2 * Real.pi / 3) (-2 * Real.pi / 3) =
        Complex.exp (-2 * Real.pi / 3 * Complex.I) ∧
      su3CharTrace (-θ₁) (-θ₂) = star (su3CharTrace θ₁ θ₂) ∧
      (-(1 / 2 : ℝ) ≤ (su3CharTrace θ₁ θ₂).re ∧ (su3CharTrace θ₁ θ₂).re ≤ 1) ∧
      (-(Real.sqrt 3 / 2) ≤ (su3CharTrace θ₁ θ₂).im ∧
        (su3CharTrace θ₁ θ₂).im ≤ Real.sqrt 3 / 2) := by
  refine ⟨su3VandermondeSq_eq_deltoid θ₁ θ₂, su3DeltoidPoly_nonneg θ₁ θ₂,
    su3DeltoidPoly_eq_zero_iff θ₁ θ₂, su3Deltoid_boundary_of_eq_zero, ?_, ?_, ?_, ?_,
    su3CharTrace_conj_symm θ₁ θ₂, (su3CharTrace_box_bounds θ₁ θ₂).1,
    (su3CharTrace_box_bounds θ₁ θ₂).2⟩
  · rw [su3DeltoidBoundary_eq_diag φ]
    exact (su3DeltoidPoly_eq_zero_iff φ φ).mpr (Or.inl rfl)
  · simp [su3CharTrace]; norm_num
  · have h := su3CharTrace_z3_rot 0 0
    have h0 : su3CharTrace 0 0 = 1 := by simp [su3CharTrace]; norm_num
    simpa [h0] using h
  · have h := su3CharTrace_conj_symm (2 * Real.pi / 3) (2 * Real.pi / 3)
    have h2 : su3CharTrace (2 * Real.pi / 3) (2 * Real.pi / 3) =
        Complex.exp (2 * Real.pi / 3 * Complex.I) := by
      have hr := su3CharTrace_z3_rot 0 0
      have h0 : su3CharTrace 0 0 = 1 := by simp [su3CharTrace]; norm_num
      simpa [h0] using hr
    have hneg : -(2 * Real.pi / 3) = -2 * Real.pi / 3 := by ring
    rw [hneg] at h
    rw [h, h2, Complex.star_def, ← Complex.exp_conj]
    congr 1
    have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) / 3 * Complex.I) =
        -2 * (Real.pi : ℂ) / 3 * Complex.I := by
      simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    exact hconj

end

end BotgeAnalysisLean
