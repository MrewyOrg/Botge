/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Deterministic catalog embedding and parameter budget (`def:embedding`)

Formalizes the guild base-pool ordering (`Prod.Lex` on `(fold label, id)`), the endpoint-covering
pool window and stride for catalogs above `1024` emotes, the admissible
parameter domain (`M ∈ [2, 1024]`, `N ∈ [2, 14]`, `T ∈ {1..4}`, `ω ∈ {1/2, 1, 2}`), the
symmetric coordinate grid `x_i = -2 + 4 i / (M - 1) ∈ [-2, 2]`, and the total nearest-grid
projection `π_M : ℝ → Fin M` with exact round-trip `π_M(x_i) = i`, and the reflecting fold
`ρ : ℝ → [-2, 2]` that the worldline projection `π_M ∘ ρ` applies before snapping to the grid.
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

/-- A catalog item: canonical identifier and mutable display label. -/
structure LabeledId (α β : Type) where
  /-- Canonical identifier, the tie-break of `orderKey`. -/
  id : α
  /-- Display label, compared after lowercasing. -/
  label : β

/-- Catalog order key: the lowercased display label, then the identifier. -/
def orderKey {α β κ : Type} (fold : β → κ) (x : LabeledId α β) : κ × α :=
  (fold x.label, x.id)

/-- Equal keys mean equal identifiers, so deduplicated catalogs order without ties. -/
theorem orderKey_id_eq {α β κ : Type} (fold : β → κ) {x y : LabeledId α β}
    (h : orderKey fold x = orderKey fold y) : x.id = y.id :=
  (Prod.ext_iff.mp h).2

/-- Labels with the same lowercase form give the same key: a case-only rename moves nothing. -/
theorem orderKey_fold_invariant {α β κ : Type} (fold : β → κ) (id : α) {l₁ l₂ : β}
    (h : fold l₁ = fold l₂) :
    orderKey fold (LabeledId.mk id l₁) = orderKey fold (LabeledId.mk id l₂) := by
  simp only [orderKey, h]

/-- Strict lexicographic comparison on `(fold label, id)`. -/
def orderLt {α β κ : Type} [LT α] [LT κ] (fold : β → κ) (x y : LabeledId α β) : Prop :=
  Prod.Lex (· < ·) (· < ·) (orderKey fold x) (orderKey fold y)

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

theorem orderLt_irrefl {α β κ : Type} [Preorder α] [Preorder κ] (fold : β → κ)
    (x : LabeledId α β) : ¬ orderLt fold x x := by
  rw [orderLt, prod_lex_iff]
  rintro (hlt | ⟨_, hlt⟩)
  · exact lt_irrefl _ hlt
  · exact lt_irrefl _ hlt

theorem orderLt_trans {α β κ : Type} [Preorder α] [Preorder κ] (fold : β → κ)
    {x y z : LabeledId α β} (hxy : orderLt fold x y) (hyz : orderLt fold y z) :
    orderLt fold x z := by
  rw [orderLt, prod_lex_iff] at hxy hyz ⊢
  simp only [orderKey] at hxy hyz ⊢
  rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyz with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (by rw [← e2]; exact h1)
  · exact Or.inl (by rw [e1]; exact h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

theorem orderLt_trichotomous {α β κ : Type} [LinearOrder α] [LinearOrder κ] (fold : β → κ)
    (x y : LabeledId α β) :
    orderLt fold x y ∨ orderKey fold x = orderKey fold y ∨ orderLt fold y x := by
  rw [orderLt, orderLt, prod_lex_iff, prod_lex_iff]
  simp only [orderKey]
  rcases lt_trichotomy (fold x.label) (fold y.label) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy x.id y.id with ha | he | hb
    · exact Or.inl (Or.inr ⟨heq, ha⟩)
    · exact Or.inr (Or.inl (Prod.ext heq he))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hb⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Start of the `W`-wide pool window over sorted endpoint positions `s ≤ e` among `n` items. -/
def windowStart (W n s e : ℕ) : ℕ :=
  min (s - (W - (e - s + 1)) / 2) (n - W)

/-- When the endpoints span at most `W` items, the window holds both and stays in range. -/
theorem windowStart_covers {W n s e : ℕ} (hW : W ≤ n) (hse : s ≤ e) (he : e < n)
    (hspan : e - s + 1 ≤ W) :
    windowStart W n s e ≤ s ∧ e < windowStart W n s e + W ∧ windowStart W n s e + W ≤ n := by
  unfold windowStart
  omega

/-- `k`-th strided pool position between sorted endpoint positions `s ≤ e`. -/
def stridePos (W s e k : ℕ) : ℕ :=
  s + k * (e - s) / (W - 1)

theorem stridePos_zero (W s e : ℕ) : stridePos W s e 0 = s := by
  simp [stridePos]

theorem stridePos_last {W s e : ℕ} (hW : 2 ≤ W) (hse : s ≤ e) : stridePos W s e (W - 1) = e := by
  unfold stridePos
  rw [Nat.mul_div_cancel_left (e - s) (by omega)]
  omega

/-- With more than `W - 1` steps between the endpoints, strided positions strictly increase. -/
theorem stridePos_lt_succ {W s e : ℕ} (hW : 2 ≤ W) (hspan : W - 1 ≤ e - s) (k : ℕ) :
    stridePos W s e k < stridePos W s e (k + 1) := by
  unfold stridePos
  have hc : 0 < W - 1 := by omega
  have h1 : 1 ≤ (e - s) / (W - 1) := (Nat.le_div_iff_mul_le hc).mpr (by omega)
  have h2 := @Nat.div_add_div_le_add_div (k * (e - s)) (e - s) (W - 1)
  have h3 : (k + 1) * (e - s) = k * (e - s) + (e - s) := by ring
  rw [h3]
  omega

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

/-! ### Reflecting walls at `±2` -/

/-- Folds an offset `t ∈ [0, 2w)` back into `[0, w]`, mirroring the upper half. -/
noncomputable def foldOffset (w t : ℝ) : ℝ :=
  if t ≤ w then t else 2 * w - t

private theorem foldOffset_frac_mem {w f : ℝ} (hw : 0 < w) (hf0 : 0 ≤ f) (hf1 : f < 1) :
    0 ≤ foldOffset w (2 * w * f) ∧ foldOffset w (2 * w * f) ≤ w := by
  unfold foldOffset
  split_ifs with h
  · exact ⟨by positivity, h⟩
  · constructor <;> nlinarith

private theorem foldOffset_fract_neg {w : ℝ} (y : ℝ) :
    foldOffset w (2 * w * Int.fract (-y)) = foldOffset w (2 * w * Int.fract y) := by
  by_cases hy : Int.fract y = 0
  · rw [Int.fract_neg_eq_zero.mpr hy, hy]
  · rw [Int.fract_neg hy]
    have hsplit : 2 * w * (1 - Int.fract y) = 2 * w - 2 * w * Int.fract y := by ring
    rw [hsplit]
    unfold foldOffset
    split_ifs <;> linarith

/-- Mirror fold of `ℝ` onto `[lo, hi]` with reflecting walls at both ends. -/
noncomputable def affineReflect (lo hi x : ℝ) : ℝ :=
  lo + foldOffset (hi - lo) (2 * (hi - lo) * Int.fract ((x - lo) / (2 * (hi - lo))))

theorem affineReflect_mem_Icc {lo hi : ℝ} (hlo : lo < hi) (x : ℝ) :
    lo ≤ affineReflect lo hi x ∧ affineReflect lo hi x ≤ hi := by
  obtain ⟨h0, h1⟩ := foldOffset_frac_mem (sub_pos.mpr hlo)
    (Int.fract_nonneg ((x - lo) / (2 * (hi - lo))))
    (Int.fract_lt_one ((x - lo) / (2 * (hi - lo))))
  unfold affineReflect
  constructor <;> linarith

theorem affineReflect_of_mem {lo hi x : ℝ} (hlo : lo < hi) (h0 : lo ≤ x) (h1 : x ≤ hi) :
    affineReflect lo hi x = x := by
  have hw : (0 : ℝ) < 2 * (hi - lo) := by linarith
  have hq : Int.fract ((x - lo) / (2 * (hi - lo))) = (x - lo) / (2 * (hi - lo)) := by
    rw [Int.fract_eq_self]
    exact ⟨div_nonneg (by linarith) hw.le, (div_lt_one hw).mpr (by linarith)⟩
  have ht : 2 * (hi - lo) * ((x - lo) / (2 * (hi - lo))) = x - lo := by
    field_simp
  unfold affineReflect foldOffset
  rw [hq, ht]
  split_ifs with h
  · ring
  · exact absurd (by linarith) h

/-- The fold mirrors at the lower wall: `ρ(2 lo - x) = ρ(x)`. -/
theorem affineReflect_mirror_lo (lo hi x : ℝ) :
    affineReflect lo hi (2 * lo - x) = affineReflect lo hi x := by
  unfold affineReflect
  have h : (2 * lo - x - lo) / (2 * (hi - lo)) = -((x - lo) / (2 * (hi - lo))) := by ring
  rw [h, foldOffset_fract_neg]

/-- The fold mirrors at the upper wall: `ρ(2 hi - x) = ρ(x)`. -/
theorem affineReflect_mirror_hi {lo hi : ℝ} (hlo : lo < hi) (x : ℝ) :
    affineReflect lo hi (2 * hi - x) = affineReflect lo hi x := by
  have hw : 2 * (hi - lo) ≠ 0 := by
    have : (0 : ℝ) < 2 * (hi - lo) := by linarith
    exact this.ne'
  have h : (2 * hi - x - lo) / (2 * (hi - lo)) = -((x - lo) / (2 * (hi - lo))) + 1 := by
    field_simp
    ring
  unfold affineReflect
  rw [h, Int.fract_add_one, foldOffset_fract_neg]

/-- Part I reflecting fold `ρ : ℝ → [-2, 2]`. -/
noncomputable def reflectField (φ : ℝ) : ℝ :=
  affineReflect (-2) 2 φ

theorem reflectField_mem_Icc (φ : ℝ) : -2 ≤ reflectField φ ∧ reflectField φ ≤ 2 :=
  affineReflect_mem_Icc (by norm_num) φ

theorem reflectField_of_mem {φ : ℝ} (h0 : -2 ≤ φ) (h1 : φ ≤ 2) : reflectField φ = φ :=
  affineReflect_of_mem (by norm_num) h0 h1

theorem reflectField_mirror_lo (φ : ℝ) : reflectField (-4 - φ) = reflectField φ := by
  have h : -4 - φ = 2 * (-2) - φ := by ring
  rw [reflectField, reflectField, h, affineReflect_mirror_lo]

theorem reflectField_mirror_hi (φ : ℝ) : reflectField (4 - φ) = reflectField φ := by
  have h : 4 - φ = 2 * 2 - φ := by ring
  rw [reflectField, reflectField, h, affineReflect_mirror_hi (by norm_num)]

private theorem foldOffset_four_eq (f : ℝ) :
    foldOffset 4 (8 * f) = 4 - 8 * |f - 1 / 2| := by
  unfold foldOffset
  split_ifs with h
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem reflectField_eq_abs_fract (φ : ℝ) :
    reflectField φ = 2 - 8 * |Int.fract ((φ + 2) / 8) - 1 / 2| := by
  unfold reflectField affineReflect
  rw [show (2 : ℝ) - (-2) = 4 by norm_num,
    show (φ - -2) / (2 * 4) = (φ + 2) / 8 by ring,
    show 2 * (4 : ℝ) * Int.fract ((φ + 2) / 8) = 8 * Int.fract ((φ + 2) / 8) by ring,
    foldOffset_four_eq]
  ring

private theorem abs_fract_sub_half_le_of_le {u v : ℝ} (huv : u ≤ v) :
    |(|Int.fract u - 1 / 2| - |Int.fract v - 1 / 2|)| ≤ |u - v| := by
  let u' := u - (⌊u⌋ : ℝ)
  let v' := v - (⌊u⌋ : ℝ)
  have hu'0 : 0 ≤ u' := by simp only [u']; exact Int.fract_nonneg u
  have hu'1 : u' < 1 := by simp only [u']; exact Int.fract_lt_one u
  have hfu : Int.fract u = u' := by simp only [u', Int.fract]
  have hfv : Int.fract v = Int.fract v' := by
    simp only [v', sub_eq_add_neg, ← Int.cast_neg, Int.fract_add_intCast]
  have hsub : |u - v| = v' - u' := by
    rw [abs_of_nonpos (sub_nonpos.mpr huv)]
    simp only [u', v']; ring
  rw [hfu, hfv, hsub]
  have huv' : u' ≤ v' := by simp only [u', v']; linarith
  by_cases hv1 : v' < 1
  · have hfv' : Int.fract v' = v' := Int.fract_eq_self.mpr ⟨by linarith, hv1⟩
    rw [hfv']
    have htri := abs_abs_sub_abs_le_abs_sub (u' - 1 / 2) (v' - 1 / 2)
    rw [show u' - 1 / 2 - (v' - 1 / 2) = u' - v' by ring,
      abs_of_nonpos (sub_nonpos.mpr huv')] at htri
    linarith
  · push Not at hv1
    let r := Int.fract v'
    have hr0 : 0 ≤ r := Int.fract_nonneg v'
    have hr1 : r < 1 := Int.fract_lt_one v'
    have hk : (1 : ℤ) ≤ ⌊v'⌋ := Int.le_floor.mpr (by simpa using hv1)
    by_cases hk1 : ⌊v'⌋ = 1
    · have hv_eq : v' = 1 + r := by
        have h := Int.floor_add_fract v'
        rw [hk1, Int.cast_one] at h
        exact h.symm
      have hfr : Int.fract v' = r := rfl
      rw [hfr, hv_eq]
      change |(|u' - 1 / 2| - |r - 1 / 2|)| ≤ 1 + r - u'
      rw [abs_le]
      constructor
      · by_cases hu2 : u' ≤ 1 / 2 <;> by_cases hr2 : r ≤ 1 / 2
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      · by_cases hu2 : u' ≤ 1 / 2 <;> by_cases hr2 : r ≤ 1 / 2
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    · have hk2 : (2 : ℝ) ≤ (⌊v'⌋ : ℝ) := by
        have h2 : (2 : ℤ) ≤ ⌊v'⌋ := by omega
        exact_mod_cast h2
      have hv_ge : 2 + r ≤ v' := by
        have h := Int.floor_add_fract v'
        linarith
      have hbu : |u' - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hbr : |r - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hdiff : |(|u' - 1 / 2| - |r - 1 / 2|)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [abs_nonneg (u' - 1 / 2), abs_nonneg (r - 1 / 2)]
      change |(|u' - 1 / 2| - |r - 1 / 2|)| ≤ v' - u'
      linarith

theorem reflectField_lipschitz : LipschitzWith 1 reflectField := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, reflectField_eq_abs_fract]
  have heq : 2 - 8 * |Int.fract ((x + 2) / 8) - 1 / 2| -
      (2 - 8 * |Int.fract ((y + 2) / 8) - 1 / 2|) =
      (-8) * (|Int.fract ((x + 2) / 8) - 1 / 2| - |Int.fract ((y + 2) / 8) - 1 / 2|) := by ring
  rw [heq, abs_mul, show |(-8 : ℝ)| = 8 by norm_num]
  have hle : |(|Int.fract ((x + 2) / 8) - 1 / 2| - |Int.fract ((y + 2) / 8) - 1 / 2|)| ≤
      |(x + 2) / 8 - (y + 2) / 8| := by
    rcases le_total ((x + 2) / 8) ((y + 2) / 8) with hxy | hyx
    · exact abs_fract_sub_half_le_of_le hxy
    · rw [abs_sub_comm (|Int.fract ((x + 2) / 8) - 1 / 2|),
        abs_sub_comm ((x + 2) / 8) ((y + 2) / 8)]
      exact abs_fract_sub_half_le_of_le hyx
  have hdiv : |(x + 2) / 8 - (y + 2) / 8| = |x - y| / 8 := by
    rw [show (x + 2) / 8 - (y + 2) / 8 = (x - y) / 8 by ring, abs_div,
      show |(8 : ℝ)| = 8 by norm_num]
  linarith

theorem continuous_reflectField : Continuous reflectField :=
  reflectField_lipschitz.continuous

theorem measurable_reflectField : Measurable reflectField :=
  continuous_reflectField.measurable

theorem reflectField_periodic (φ : ℝ) : reflectField (φ + 8) = reflectField φ := by
  rw [reflectField_eq_abs_fract, reflectField_eq_abs_fract,
    show (φ + 8 + 2) / 8 = (φ + 2) / 8 + 1 by ring, Int.fract_add_one]

theorem reflectField_add_mul_eight (φ : ℝ) (k : ℤ) :
    reflectField (φ + 8 * (k : ℝ)) = reflectField φ := by
  rw [reflectField_eq_abs_fract, reflectField_eq_abs_fract,
    show (φ + 8 * (k : ℝ) + 2) / 8 = (φ + 2) / 8 + (k : ℝ) by ring, Int.fract_add_intCast]

theorem reflectField_eq_iff (x y : ℝ) :
    reflectField y = reflectField x ↔
      ∃ k : ℤ, y = x + 8 * (k : ℝ) ∨ y = 4 - x + 8 * (k : ℝ) := by
  constructor
  · intro h
    rw [reflectField_eq_abs_fract, reflectField_eq_abs_fract] at h
    have habs : |Int.fract ((y + 2) / 8) - 1 / 2| = |Int.fract ((x + 2) / 8) - 1 / 2| := by
      linarith
    rcases abs_eq_abs.mp habs with hsame | hopp
    · have hfrac : Int.fract ((y + 2) / 8) = Int.fract ((x + 2) / 8) := by linarith
      refine ⟨⌊(y + 2) / 8⌋ - ⌊(x + 2) / 8⌋, Or.inl ?_⟩
      have hy := Int.floor_add_fract ((y + 2) / 8)
      have hx := Int.floor_add_fract ((x + 2) / 8)
      push_cast
      linarith
    · have hfrac : Int.fract ((y + 2) / 8) + Int.fract ((x + 2) / 8) = 1 := by linarith
      refine ⟨⌊(y + 2) / 8⌋ + ⌊(x + 2) / 8⌋, Or.inr ?_⟩
      have hy := Int.floor_add_fract ((y + 2) / 8)
      have hx := Int.floor_add_fract ((x + 2) / 8)
      push_cast
      linarith
  · rintro ⟨k, rfl | rfl⟩
    · exact reflectField_add_mul_eight x k
    · rw [reflectField_add_mul_eight, reflectField_mirror_hi]

/-- Worldline projection `π_M ∘ ρ`: reflect into `[-2, 2]`, then snap to the nearest grid index. -/
noncomputable def worldlineProject (M : ℕ) (hM : 2 ≤ M) (φ : ℝ) : Fin M :=
  projectGrid M hM (reflectField φ)

theorem worldlineProject_gridCoord {M : ℕ} (hM : 2 ≤ M) (i : Fin M) :
    worldlineProject M hM (gridCoord M i) = i := by
  obtain ⟨h0, h1⟩ := gridCoord_mem_Icc hM i
  rw [worldlineProject, reflectField_of_mem h0 h1, projectGrid_gridCoord]

theorem worldlineProject_mirror_lo {M : ℕ} (hM : 2 ≤ M) (φ : ℝ) :
    worldlineProject M hM (-4 - φ) = worldlineProject M hM φ := by
  rw [worldlineProject, worldlineProject, reflectField_mirror_lo]

theorem worldlineProject_mirror_hi {M : ℕ} (hM : 2 ≤ M) (φ : ℝ) :
    worldlineProject M hM (4 - φ) = worldlineProject M hM φ := by
  rw [worldlineProject, worldlineProject, reflectField_mirror_hi]

/-- Combined `def:embedding` specification statement. -/
theorem def_embedding {α β κ : Type} [LinearOrder α] [LinearOrder κ] (fold : β → κ)
    (M : ℕ) (hM : 2 ≤ M) (i : Fin M) (x y : LabeledId α β) (id : α) (l₁ l₂ : β) :
    (orderKey fold x = orderKey fold y → x.id = y.id) ∧
      ¬ orderLt fold x x ∧
      (∀ z : LabeledId α β, orderLt fold x y → orderLt fold y z → orderLt fold x z) ∧
      (orderLt fold x y ∨ orderKey fold x = orderKey fold y ∨ orderLt fold y x) ∧
      (fold l₁ = fold l₂ →
        orderKey fold (LabeledId.mk id l₁) = orderKey fold (LabeledId.mk id l₂)) ∧
      (∀ W n s e : ℕ, W ≤ n → s ≤ e → e < n → e - s + 1 ≤ W →
        windowStart W n s e ≤ s ∧ e < windowStart W n s e + W ∧
          windowStart W n s e + W ≤ n) ∧
      (∀ W s e : ℕ, 2 ≤ W → s ≤ e → W - 1 ≤ e - s →
        stridePos W s e 0 = s ∧ stridePos W s e (W - 1) = e ∧
          ∀ k : ℕ, stridePos W s e k < stridePos W s e (k + 1)) ∧
      (-2 ≤ gridCoord M i ∧ gridCoord M i ≤ 2) ∧
      (∀ a b : Fin M, a.1 < b.1 → gridCoord M a < gridCoord M b) ∧
      projectGrid M hM (gridCoord M i) = i ∧
      (∀ φ : ℝ, -2 ≤ reflectField φ ∧ reflectField φ ≤ 2) ∧
      (∀ φ : ℝ, -2 ≤ φ → φ ≤ 2 → reflectField φ = φ) ∧
      (∀ φ : ℝ, reflectField (-4 - φ) = reflectField φ ∧ reflectField (4 - φ) = reflectField φ) ∧
      worldlineProject M hM (gridCoord M i) = i ∧
      (∀ φ : ℝ, worldlineProject M hM (-4 - φ) = worldlineProject M hM φ) ∧
      (∀ φ : ℝ, worldlineProject M hM (4 - φ) = worldlineProject M hM φ) :=
  ⟨orderKey_id_eq fold, orderLt_irrefl fold x, fun _ hxy hyz => orderLt_trans fold hxy hyz,
    orderLt_trichotomous fold x y, orderKey_fold_invariant fold id,
    fun _ _ _ _ hW hse he hspan => windowStart_covers hW hse he hspan,
    fun _ _ _ hW hse hspan =>
      ⟨stridePos_zero _ _ _, stridePos_last hW hse, stridePos_lt_succ hW hspan⟩,
    gridCoord_mem_Icc hM i, fun _ _ h => gridCoord_strictMono hM h, projectGrid_gridCoord hM i,
    reflectField_mem_Icc, fun _ h0 h1 => reflectField_of_mem h0 h1,
    fun φ => ⟨reflectField_mirror_lo φ, reflectField_mirror_hi φ⟩,
    worldlineProject_gridCoord hM i, worldlineProject_mirror_lo hM,
    worldlineProject_mirror_hi hM⟩

end

end BotgeAnalysisLean
