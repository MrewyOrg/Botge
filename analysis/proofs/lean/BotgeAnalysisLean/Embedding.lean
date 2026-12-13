/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Deterministic catalog embedding and parameter budget (`def:embedding`)

Formalizes the guild base-pool ordering (`Prod.Lex` on `(fnv1a64 id, id)`), the admissible
parameter domain (`M ∈ [2, 1024]`, `N ∈ [2, 14]`, `T ∈ {1..4}`, `ω ∈ {1/2, 1, 2}`), the
symmetric coordinate grid `x_i = -2 + 4 i / (M - 1) ∈ [-2, 2]`, and the total nearest-grid
projection `π_M : ℝ → Fin M` with exact round-trip `π_M(x_i) = i`.
-/

namespace BotgeAnalysisLean

@[expose] public section

/-- Minimum base-emote pool size. -/
def minPool : ℕ := 2
/-- Maximum base-emote pool size. -/
def maxPool : ℕ := 1024
/-- Minimum interior time slices `N`. -/
def minSlices : ℕ := 2
/-- Maximum interior time slices `N`. -/
def maxSlices : ℕ := 14
/-- Default interior time slices `N`. -/
def defaultSlices : ℕ := 7
/-- Maximum FFmpeg input layers per composition. -/
def maxLayers : ℕ := 32

/-- Admissible `(M, N, T, 2ω)` parameter tuple. -/
def AdmissibleParams (M N T wNum : ℕ) : Prop :=
  minPool ≤ M ∧ M ≤ maxPool ∧
    minSlices ≤ N ∧ N ≤ maxSlices ∧
    1 ≤ T ∧ T ≤ 4 ∧
    (wNum = 1 ∨ wNum = 2 ∨ wNum = 4)

theorem totalSlices_bounded {M N T wNum : ℕ} (h : AdmissibleParams M N T wNum) :
    N + 2 ≤ 16 ∧ 16 ≤ maxLayers := by
  rcases h with ⟨_, _, _, hN, _, _, _⟩
  unfold maxSlices at hN
  unfold maxLayers
  omega

/-- Identifier order: a fixed 64-bit hash, then the identifier. Display names are excluded. -/
def orderKey {α : Type} (hash : α → UInt64) (id : α) : UInt64 × α := (hash id, id)

theorem orderKey_injective {α : Type} (hash : α → UInt64) :
    Function.Injective (orderKey hash) := by
  intro id₁ id₂ h
  exact (Prod.ext_iff.mp h).2

/-- Strict lexicographic comparison on `(hash id, id)`. -/
def orderLt {α : Type} [LT α] (hash : α → UInt64) (id₁ id₂ : α) : Prop :=
  Prod.Lex (· < ·) (· < ·) (orderKey hash id₁) (orderKey hash id₂)

private theorem prod_lex_iff {γ α : Type} (r : γ → γ → Prop) (s : α → α → Prop) (x y : γ × α) :
    Prod.Lex r s x y ↔ r x.1 y.1 ∨ (x.1 = y.1 ∧ s x.2 y.2) := by
  constructor
  · intro h
    cases h with
    | left _ _ hlt => exact Or.inl hlt
    | right _ hlt => exact Or.inr ⟨rfl, hlt⟩
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact Prod.Lex.left _ _ hlt
    · rcases x with ⟨x₁, x₂⟩
      rcases y with ⟨y₁, y₂⟩
      dsimp only at heq hlt
      subst heq
      exact Prod.Lex.right _ hlt

private theorem uint64_lt_iff (u v : UInt64) : u < v ↔ u.toNat < v.toNat := Iff.rfl

theorem orderLt_irrefl {α : Type} [Preorder α] (hash : α → UInt64) (a : α) :
    ¬ orderLt hash a a := by
  rw [orderLt, prod_lex_iff, uint64_lt_iff]
  rintro (hlt | ⟨_, hlt⟩)
  · exact Nat.lt_irrefl _ hlt
  · exact lt_irrefl _ hlt

theorem orderLt_trichotomous {α : Type} [LinearOrder α] (hash : α → UInt64) (a b : α) :
    orderLt hash a b ∨ a = b ∨ orderLt hash b a := by
  rw [orderLt, orderLt, prod_lex_iff, prod_lex_iff]
  simp only [orderKey, uint64_lt_iff]
  rcases Nat.lt_trichotomy (hash a).toNat (hash b).toNat with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have heqU : hash a = hash b := UInt64.toNat_inj.mp heq
    rcases lt_trichotomy a b with ha | rfl | hb
    · exact Or.inl (Or.inr ⟨heqU, ha⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heqU.symm, hb⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- An identifier paired with a mutable display label. -/
structure LabeledId (α β : Type) where
  /-- Canonical identifier used in `orderKey`. -/
  id : α
  /-- Mutable display label excluded from `orderKey`. -/
  label : β

theorem orderKey_label_independent {α β : Type} [LT α] (hash : α → UInt64)
    (id : α) (label₁ label₂ : β) :
    let x₁ : LabeledId α β := ⟨id, label₁⟩
    let x₂ : LabeledId α β := ⟨id, label₂⟩
    orderKey hash x₁.id = orderKey hash x₂.id ∧
      (∀ z : α, (orderLt hash x₁.id z ↔ orderLt hash x₂.id z) ∧
        (orderLt hash z x₁.id ↔ orderLt hash z x₂.id)) :=
  ⟨rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩

/-- Generic affine grid coordinate `g_{[lo, hi], M}(i) = lo + (hi - lo) i / (M - 1)`. -/
noncomputable def affineGridCoord (lo hi : ℝ) (M : ℕ) (i : Fin M) : ℝ :=
  lo + (hi - lo) * (i.1 : ℝ) / ((M : ℝ) - 1)

theorem affineGridCoord_mem_Icc {lo hi : ℝ} (hlo : lo < hi) {M : ℕ} (hM : 2 ≤ M) (i : Fin M) :
    lo ≤ affineGridCoord lo hi M i ∧ affineGridCoord lo hi M i ≤ hi := by
  unfold affineGridCoord
  have hm1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hspan : 0 < hi - lo := sub_pos.mpr hlo
  have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
  have him : (i.1 : ℝ) ≤ (M : ℝ) - 1 := by
    have hlt : i.1 + 1 ≤ M := i.2
    have : (i.1 : ℝ) + 1 ≤ M := by exact_mod_cast hlt
    linarith
  constructor
  · have : 0 ≤ (hi - lo) * (i.1 : ℝ) / ((M : ℝ) - 1) :=
      div_nonneg (mul_nonneg hspan.le hi0) hm1.le
    linarith
  · have hdiv : (hi - lo) * (i.1 : ℝ) / ((M : ℝ) - 1) ≤ hi - lo := by
      rw [div_le_iff₀ hm1]
      nlinarith
    linarith

theorem affineGridCoord_strictMono {lo hi : ℝ} (hlo : lo < hi) {M : ℕ} (hM : 2 ≤ M)
    {i j : Fin M} (hij : i.1 < j.1) :
    affineGridCoord lo hi M i < affineGridCoord lo hi M j := by
  unfold affineGridCoord
  have hm1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hspan : 0 < hi - lo := sub_pos.mpr hlo
  have hijR : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  gcongr

/-- Generic nearest-grid index on `[lo, hi]`. -/
noncomputable def affineProjectNat (lo hi : ℝ) (M : ℕ) (x : ℝ) : ℕ :=
  Int.toNat (min ((M : ℤ) - 1)
    (max 0 ⌊(min hi (max lo x) - lo) * ((M : ℝ) - 1) / (hi - lo) + 1 / 2⌋))

theorem affineProjectNat_lt (lo hi : ℝ) {M : ℕ} (hM : 2 ≤ M) (x : ℝ) :
    affineProjectNat lo hi M x < M := by
  unfold affineProjectNat
  have h1 : min ((M : ℤ) - 1)
      (max 0 ⌊(min hi (max lo x) - lo) * ((M : ℝ) - 1) / (hi - lo) + 1 / 2⌋) ≤
        (M : ℤ) - 1 :=
    min_le_left _ _
  have h0 : (0 : ℤ) ≤ min ((M : ℤ) - 1)
      (max 0 ⌊(min hi (max lo x) - lo) * ((M : ℝ) - 1) / (hi - lo) + 1 / 2⌋) :=
    le_min (by omega) (le_max_left _ _)
  omega

/-- Generic nearest-grid projection into `Fin M` on `[lo, hi]`. -/
noncomputable def affineProjectGrid (lo hi : ℝ) (M : ℕ) (hM : 2 ≤ M) (x : ℝ) : Fin M :=
  ⟨affineProjectNat lo hi M x, affineProjectNat_lt lo hi hM x⟩

theorem affineProjectGrid_coord {lo hi : ℝ} (hlo : lo < hi) {M : ℕ} (hM : 2 ≤ M) (i : Fin M) :
    affineProjectGrid lo hi M hM (affineGridCoord lo hi M i) = i := by
  apply Fin.ext
  simp only [affineProjectGrid, affineProjectNat]
  have hmem := affineGridCoord_mem_Icc hlo hM i
  have hclamp : min hi (max lo (affineGridCoord lo hi M i)) = affineGridCoord lo hi M i := by
    rw [max_eq_right hmem.1, min_eq_right hmem.2]
  have hm1 : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hspan : hi - lo ≠ 0 := (sub_pos.mpr hlo).ne'
  have hcoord :
      (affineGridCoord lo hi M i - lo) * ((M : ℝ) - 1) / (hi - lo) + 1 / 2 =
        (i.1 : ℝ) + 1 / 2 := by
    unfold affineGridCoord
    field_simp [hm1, hspan]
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

theorem affineProjectGrid_clamp_lo {lo hi : ℝ} (hlo : lo < hi) {M : ℕ} (hM : 2 ≤ M)
    {x : ℝ} (hx : x ≤ lo) :
    (affineProjectGrid lo hi M hM x).1 = 0 := by
  simp only [affineProjectGrid, affineProjectNat]
  have hclamp : min hi (max lo x) = lo := by
    rw [max_eq_left hx, min_eq_right hlo.le]
  rw [hclamp]
  have hval : (lo - lo) * ((M : ℝ) - 1) / (hi - lo) + 1 / 2 = 1 / 2 := by ring
  rw [hval]
  have hfloor : ⌊(1 / 2 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [hfloor]
  simp

theorem affineProjectGrid_clamp_hi {lo hi : ℝ} (hlo : lo < hi) {M : ℕ} (hM : 2 ≤ M)
    {x : ℝ} (hx : hi ≤ x) :
    (affineProjectGrid lo hi M hM x).1 = M - 1 := by
  simp only [affineProjectGrid, affineProjectNat]
  have hclamp : min hi (max lo x) = hi := by
    rw [max_eq_right (le_trans hlo.le hx), min_eq_left hx]
  rw [hclamp]
  have hspan : hi - lo ≠ 0 := (sub_pos.mpr hlo).ne'
  have hval : (hi - lo) * ((M : ℝ) - 1) / (hi - lo) + 1 / 2 = ((M - 1 : ℕ) : ℝ) + 1 / 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp [hspan]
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

/-- Symmetric coordinate `x_i = -2 + 4 i / (M - 1)` on `[-2, 2]`. -/
noncomputable def gridCoord (M : ℕ) (i : Fin M) : ℝ :=
  affineGridCoord (-2) 2 M i

theorem gridCoord_mem_Icc {M : ℕ} (hM : 2 ≤ M) (i : Fin M) :
    -2 ≤ gridCoord M i ∧ gridCoord M i ≤ 2 :=
  affineGridCoord_mem_Icc (by norm_num : (-2 : ℝ) < 2) hM i

theorem gridCoord_strictMono {M : ℕ} (hM : 2 ≤ M) {i j : Fin M} (hij : i.1 < j.1) :
    gridCoord M i < gridCoord M j :=
  affineGridCoord_strictMono (by norm_num : (-2 : ℝ) < 2) hM hij

/-- Total nearest-grid index `π_M(φ)` via `floor((clamp(φ, -2, 2) + 2)(M - 1)/4 + 1/2)`. -/
noncomputable def projectNat (M : ℕ) (φ : ℝ) : ℕ :=
  affineProjectNat (-2) 2 M φ

theorem projectNat_lt {M : ℕ} (hM : 2 ≤ M) (φ : ℝ) : projectNat M φ < M :=
  affineProjectNat_lt (-2) 2 hM φ

/-- Total nearest-grid projection into `Fin M`. -/
noncomputable def projectGrid (M : ℕ) (hM : 2 ≤ M) (φ : ℝ) : Fin M :=
  affineProjectGrid (-2) 2 M hM φ

theorem projectGrid_gridCoord {M : ℕ} (hM : 2 ≤ M) (i : Fin M) :
    projectGrid M hM (gridCoord M i) = i :=
  affineProjectGrid_coord (by norm_num : (-2 : ℝ) < 2) hM i

theorem projectGrid_clamp_lo {M : ℕ} (hM : 2 ≤ M) {φ : ℝ} (hφ : φ ≤ -2) :
    (projectGrid M hM φ).1 = 0 :=
  affineProjectGrid_clamp_lo (by norm_num : (-2 : ℝ) < 2) hM hφ

theorem projectGrid_clamp_hi {M : ℕ} (hM : 2 ≤ M) {φ : ℝ} (hφ : 2 ≤ φ) :
    (projectGrid M hM φ).1 = M - 1 :=
  affineProjectGrid_clamp_hi (by norm_num : (-2 : ℝ) < 2) hM hφ

/-- Combined `def:embedding` specification statement. -/
theorem def_embedding {α β : Type} [LinearOrder α] (hash : α → UInt64)
    (M : ℕ) (hM : 2 ≤ M) (i : Fin M) (id : α) (label₁ label₂ : β) :
    Function.Injective (orderKey hash) ∧
      (∀ z : α, (orderLt hash id z ↔ orderLt hash id z)) ∧
      orderKey hash (LabeledId.mk id label₁).id = orderKey hash (LabeledId.mk id label₂).id ∧
      (-2 ≤ gridCoord M i ∧ gridCoord M i ≤ 2) ∧
      (∀ a b : Fin M, a.1 < b.1 → gridCoord M a < gridCoord M b) ∧
      projectGrid M hM (gridCoord M i) = i ∧
      (∀ φ : ℝ, φ ≤ -2 → (projectGrid M hM φ).1 = 0) ∧
      (∀ φ : ℝ, 2 ≤ φ → (projectGrid M hM φ).1 = M - 1) :=
  ⟨orderKey_injective hash, fun _ => Iff.rfl, rfl, gridCoord_mem_Icc hM i,
    fun _ _ h => gridCoord_strictMono hM h, projectGrid_gridCoord hM i,
    fun _ h => projectGrid_clamp_lo hM h, fun _ h => projectGrid_clamp_hi hM h⟩

end

end BotgeAnalysisLean
