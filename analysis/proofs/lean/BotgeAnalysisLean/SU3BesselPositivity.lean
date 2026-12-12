/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3WeylBessel

/-!
# Strict Positivity, Derivative, and Multi-Plaquette Factorization (`thm:su3-weyl-bessel`)

Proves:
1. Pieri multiplicity positivity: `(2 * su3CosTrace)^n = (χ_{1,0} + χ_{0,1})^n` expands
   with non-negative integer multiplicities `pieriCoeff n p q` in the `SU(3)` character basis,
   with `1 ≤ pieriCoeff (p + q) p q`.
2. Strict positivity of every character coefficient `0 < c_{p,q}(β)`, normalized ratio
   `0 < u_{p,q}(β) < 1`, and string tension `0 < σ_{p,q}(β)` for all `β > 0`.
3. Exact plaquette derivative `HasDerivAt su3PlaqZ (su3CharCoeff 1 0 β / 3) β`, i.e.,
   `z₁'(β) = z₁(β) u₃(β)`.
4. Exact multi-plaquette `R × T` planar product factorization
   `su3RectPartition R T β = su3PlaqZ β ^ (R * T)` and exact planar Wilson loop area law.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

private theorem continuous_snd_p {α : Type*} [TopologicalSpace α] {f : ℝ → ℝ → α}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (x : ℝ) :
    Continuous (fun y : ℝ => f x y) :=
  hf.comp (Continuous.prodMk continuous_const continuous_id)

/-! ### Pieri Expansion of `(su3Char 1 0 + su3Char 0 1)^n` -/

/-- One Pieri fusion step for multiplying by the fundamental character `χ_{1,0}`. -/
def pieriFundNext (M : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  (if 0 < a then M (a - 1) b else 0) +
    (if 0 < b then M (a + 1) (b - 1) else 0) +
    M a (b + 1)

/-- One Pieri fusion step for multiplying by the anti-fundamental character `χ_{0,1}`. -/
def pieriAntiNext (M : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  (if 0 < b then M a (b - 1) else 0) +
    (if 0 < a then M (a - 1) (b + 1) else 0) +
    M (a + 1) b

/-- Multiplicity of `(a, b)` in `(χ_{1,0} + χ_{0,1})^n`. -/
def pieriCoeff : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a = 0 ∧ b = 0 then 1 else 0
  | n + 1, a, b => pieriFundNext (pieriCoeff n) a b + pieriAntiNext (pieriCoeff n) a b

theorem pieriCoeff_support : ∀ (n a b : ℕ), n < a + b → pieriCoeff n a b = 0 := by
  intro n
  induction n with
  | zero =>
      intro a b h
      have hne : ¬(a = 0 ∧ b = 0) := by omega
      simp [pieriCoeff, hne]
  | succ n ih =>
      intro a b h
      unfold pieriCoeff pieriFundNext pieriAntiNext
      have h1 : (if 0 < a then pieriCoeff n (a - 1) b else 0) = 0 := by
        split_ifs with ha
        · exact ih (a - 1) b (by omega)
        · rfl
      have h2 : (if 0 < b then pieriCoeff n (a + 1) (b - 1) else 0) = 0 := by
        split_ifs with hb
        · exact ih (a + 1) (b - 1) (by omega)
        · rfl
      have h3 : pieriCoeff n a (b + 1) = 0 := ih a (b + 1) (by omega)
      have h4 : (if 0 < b then pieriCoeff n a (b - 1) else 0) = 0 := by
        split_ifs with hb
        · exact ih a (b - 1) (by omega)
        · rfl
      have h5 : (if 0 < a then pieriCoeff n (a - 1) (b + 1) else 0) = 0 := by
        split_ifs with ha
        · exact ih (a - 1) (b + 1) (by omega)
        · rfl
      have h6 : pieriCoeff n (a + 1) b = 0 := ih (a + 1) b (by omega)
      omega

private theorem pieriCoeff_diag_p (p : ℕ) : 1 ≤ pieriCoeff p p 0 := by
  induction p with
  | zero => simp [pieriCoeff]
  | succ p ih =>
      have hgt : 0 < p + 1 := Nat.succ_pos p
      simp only [pieriCoeff, pieriFundNext, hgt, ↓reduceIte, add_tsub_cancel_right]
      omega

theorem pieriCoeff_pos_at (p q : ℕ) : 1 ≤ pieriCoeff (p + q) p q := by
  induction q with
  | zero =>
      simpa using pieriCoeff_diag_p p
  | succ q ih =>
      have hadd : p + (q + 1) = (p + q) + 1 := by omega
      have hgt : 0 < q + 1 := Nat.succ_pos q
      rw [hadd]
      simp only [pieriCoeff, pieriAntiNext, hgt, ↓reduceIte, add_tsub_cancel_right]
      omega

private theorem sum_shift_up_arg (F : ℕ → ℂ) (N : ℕ) :
    (∑ a ∈ Finset.range (N + 2), if 0 < a then F a else 0) =
      ∑ p ∈ Finset.range (N + 1), F (p + 1) := by
  rw [Finset.sum_range_succ' _ (N + 1)]
  simp

private theorem sum_shift_down2_arg (F : ℕ → ℂ) (N : ℕ)
    (h1 : F (N + 1) = 0) (h2 : F (N + 2) = 0) :
    (∑ a ∈ Finset.range (N + 2), F (a + 1)) =
      ∑ p ∈ Finset.range (N + 1), (if 0 < p then F p else 0) := by
  rw [Finset.sum_range_succ, h2, add_zero]
  symm
  rw [Finset.sum_range_succ' _ N, Finset.sum_range_succ, h1]
  simp

private theorem sum_shift_drop_last (g : ℕ → ℂ) (N : ℕ) (h1 : g (N + 1) = 0) :
    (∑ a ∈ Finset.range (N + 2), g a) = ∑ p ∈ Finset.range (N + 1), g p := by
  rw [Finset.sum_range_succ, h1, add_zero]

private theorem sum_shift_drop_last2 (g : ℕ → ℂ) (N : ℕ)
    (h1 : g N = 0) (h2 : g (N + 1) = 0) :
    (∑ a ∈ Finset.range (N + 2), g a) = ∑ p ∈ Finset.range N, g p := by
  rw [Finset.sum_range_succ, h2, add_zero, Finset.sum_range_succ, h1, add_zero]

private theorem sum_pieriFund (N : ℕ) (M : ℕ → ℕ → ℕ)
    (hM : ∀ p q : ℕ, N < p + q → M p q = 0) (θ₁ θ₂ : ℝ) :
    su3Char 1 0 θ₁ θ₂ *
        ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          (M p q : ℂ) * su3Char p q θ₁ θ₂ =
      ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
        (pieriFundNext M a b : ℂ) * su3Char a b θ₁ θ₂ := by
  rw [Finset.mul_sum]
  have hterm : ∀ p q : ℕ,
      su3Char 1 0 θ₁ θ₂ * ((M p q : ℂ) * su3Char p q θ₁ θ₂) =
        (M p q : ℂ) * su3Char (p + 1) q θ₁ θ₂ +
          (M p q : ℂ) * (if 0 < p then su3Char (p - 1) (q + 1) θ₁ θ₂ else 0) +
          (M p q : ℂ) * (if 0 < q then su3Char p (q - 1) θ₁ θ₂ else 0) := by
    intro p q
    rw [mul_left_comm, su3Char_pieri_fund p q θ₁ θ₂]
    ring
  simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib]
  have hs1 :
      (∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          (M p q : ℂ) * su3Char (p + 1) q θ₁ θ₂) =
        ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
          ((if 0 < a then M (a - 1) b else 0 : ℕ) : ℂ) * su3Char a b θ₁ θ₂ := by
    symm
    have hpull :
        (∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
            ((if 0 < a then M (a - 1) b else 0 : ℕ) : ℂ) * su3Char a b θ₁ θ₂) =
          ∑ a ∈ Finset.range (N + 2),
            (if 0 < a then ∑ b ∈ Finset.range (N + 2),
              (M (a - 1) b : ℂ) * su3Char a b θ₁ θ₂ else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : 0 < a <;> simp [ha]
    rw [hpull, sum_shift_up_arg (fun a => ∑ b ∈ Finset.range (N + 2),
      (M (a - 1) b : ℂ) * su3Char a b θ₁ θ₂) N]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [add_tsub_cancel_right]
    exact sum_shift_drop_last (fun b => (M p b : ℂ) * su3Char (p + 1) b θ₁ θ₂) N
      (by simp [hM p (N + 1) (by omega)])
  have hs2 :
      (∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          (M p q : ℂ) * (if 0 < p then su3Char (p - 1) (q + 1) θ₁ θ₂ else 0)) =
        ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
          ((if 0 < b then M (a + 1) (b - 1) else 0 : ℕ) : ℂ) * su3Char a b θ₁ θ₂ := by
    symm
    have hinner : ∀ a ∈ Finset.range (N + 2),
        (∑ b ∈ Finset.range (N + 2),
            ((if 0 < b then M (a + 1) (b - 1) else 0 : ℕ) : ℂ) * su3Char a b θ₁ θ₂) =
          ∑ q ∈ Finset.range (N + 1), (M (a + 1) q : ℂ) * su3Char a (q + 1) θ₁ θ₂ := by
      intro a _
      have heq : (∑ b ∈ Finset.range (N + 2),
          ((if 0 < b then M (a + 1) (b - 1) else 0 : ℕ) : ℂ) * su3Char a b θ₁ θ₂) =
          ∑ b ∈ Finset.range (N + 2),
            (if 0 < b then (M (a + 1) (b - 1) : ℂ) * su3Char a b θ₁ θ₂ else 0) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : 0 < b <;> simp [hb]
      rw [heq, sum_shift_up_arg (fun b => (M (a + 1) (b - 1) : ℂ) * su3Char a b θ₁ θ₂) N]
      simp
    rw [Finset.sum_congr rfl hinner]
    rw [sum_shift_drop_last2 (fun a => ∑ q ∈ Finset.range (N + 1),
        (M (a + 1) q : ℂ) * su3Char a (q + 1) θ₁ θ₂) N
      (Finset.sum_eq_zero fun q _ => by simp [hM (N + 1) q (by omega)])
      (Finset.sum_eq_zero fun q _ => by simp [hM (N + 2) q (by omega)])]
    symm
    rw [Finset.sum_range_succ' _ N]
    simp only [lt_self_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp
  have hs3 :
      (∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          (M p q : ℂ) * (if 0 < q then su3Char p (q - 1) θ₁ θ₂ else 0)) =
        ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
          (M a (b + 1) : ℂ) * su3Char a b θ₁ θ₂ := by
    symm
    rw [sum_shift_drop_last (fun a => ∑ b ∈ Finset.range (N + 2),
        (M a (b + 1) : ℂ) * su3Char a b θ₁ θ₂) N
      (Finset.sum_eq_zero fun b _ => by simp [hM (N + 1) (b + 1) (by omega)])]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hlow : (∑ b ∈ Finset.range (N + 2), (M p (b + 1) : ℂ) * su3Char p b θ₁ θ₂) =
        ∑ q ∈ Finset.range (N + 1),
          if 0 < q then (M p q : ℂ) * su3Char p (q - 1) θ₁ θ₂ else 0 :=
      sum_shift_down2_arg (fun q => (M p q : ℂ) * su3Char p (q - 1) θ₁ θ₂) N
        (by simp [hM p (N + 1) (by omega)]) (by simp [hM p (N + 2) (by omega)])
    rw [hlow]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : 0 < q <;> simp [hq]
  rw [hs1, hs2, hs3]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold pieriFundNext
  push_cast
  ring

private theorem sum_pieriAnti (N : ℕ) (M : ℕ → ℕ → ℕ)
    (hM : ∀ p q : ℕ, N < p + q → M p q = 0) (θ₁ θ₂ : ℝ) :
    su3Char 0 1 θ₁ θ₂ *
        ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          (M p q : ℂ) * su3Char p q θ₁ θ₂ =
      ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
        (pieriAntiNext M a b : ℂ) * su3Char a b θ₁ θ₂ := by
  rw [Finset.mul_sum]
  have hterm : ∀ p q : ℕ,
      su3Char 0 1 θ₁ θ₂ * ((M p q : ℂ) * su3Char p q θ₁ θ₂) =
        (M p q : ℂ) * su3Char p (q + 1) θ₁ θ₂ +
          (M p q : ℂ) * (if 0 < q then su3Char (p + 1) (q - 1) θ₁ θ₂ else 0) +
          (M p q : ℂ) * (if 0 < p then su3Char (p - 1) q θ₁ θ₂ else 0) := by
    intro p q
    rw [mul_left_comm, su3Char_pieri_anti p q θ₁ θ₂]
    ring
  simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib]
  have hs1 :
      (∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          (M p q : ℂ) * su3Char p (q + 1) θ₁ θ₂) =
        ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
          ((if 0 < b then M a (b - 1) else 0 : ℕ) : ℂ) * su3Char a b θ₁ θ₂ := by
    symm
    rw [sum_shift_drop_last (fun a => ∑ b ∈ Finset.range (N + 2),
        ((if 0 < b then M a (b - 1) else 0 : ℕ) : ℂ) * su3Char a b θ₁ θ₂) N
      (Finset.sum_eq_zero fun b _ => by
        by_cases hb : 0 < b
        · simp [hb, hM (N + 1) (b - 1) (by omega)]
        · simp [hb])]
    refine Finset.sum_congr rfl fun p _ => ?_
    have heq : (∑ b ∈ Finset.range (N + 2),
        ((if 0 < b then M p (b - 1) else 0 : ℕ) : ℂ) * su3Char p b θ₁ θ₂) =
        ∑ b ∈ Finset.range (N + 2),
          (if 0 < b then (M p (b - 1) : ℂ) * su3Char p b θ₁ θ₂ else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : 0 < b <;> simp [hb]
    rw [heq]
    exact sum_shift_up_arg (fun b => (M p (b - 1) : ℂ) * su3Char p b θ₁ θ₂) N
  have hs2 :
      (∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          (M p q : ℂ) * (if 0 < q then su3Char (p + 1) (q - 1) θ₁ θ₂ else 0)) =
        ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
          ((if 0 < a then M (a - 1) (b + 1) else 0 : ℕ) : ℂ) * su3Char a b θ₁ θ₂ := by
    symm
    have hpull :
        (∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
            ((if 0 < a then M (a - 1) (b + 1) else 0 : ℕ) : ℂ) * su3Char a b θ₁ θ₂) =
          ∑ a ∈ Finset.range (N + 2),
            (if 0 < a then ∑ b ∈ Finset.range (N + 2),
              (M (a - 1) (b + 1) : ℂ) * su3Char a b θ₁ θ₂ else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : 0 < a <;> simp [ha]
    rw [hpull, sum_shift_up_arg (fun a => ∑ b ∈ Finset.range (N + 2),
      (M (a - 1) (b + 1) : ℂ) * su3Char a b θ₁ θ₂) N]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [add_tsub_cancel_right]
    have hlow : (∑ b ∈ Finset.range (N + 2), (M p (b + 1) : ℂ) * su3Char (p + 1) b θ₁ θ₂) =
        ∑ q ∈ Finset.range (N + 1),
          if 0 < q then (M p q : ℂ) * su3Char (p + 1) (q - 1) θ₁ θ₂ else 0 :=
      sum_shift_down2_arg (fun q => (M p q : ℂ) * su3Char (p + 1) (q - 1) θ₁ θ₂) N
        (by simp [hM p (N + 1) (by omega)]) (by simp [hM p (N + 2) (by omega)])
    rw [hlow]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : 0 < q <;> simp [hq]
  have hs3 :
      (∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          (M p q : ℂ) * (if 0 < p then su3Char (p - 1) q θ₁ θ₂ else 0)) =
        ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
          (M (a + 1) b : ℂ) * su3Char a b θ₁ θ₂ := by
    symm
    have hcomm :
        (∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
            (M (a + 1) b : ℂ) * su3Char a b θ₁ θ₂) =
          ∑ b ∈ Finset.range (N + 2), ∑ a ∈ Finset.range (N + 2),
            (M (a + 1) b : ℂ) * su3Char a b θ₁ θ₂ := Finset.sum_comm
    rw [hcomm]
    rw [sum_shift_drop_last (fun q => ∑ a ∈ Finset.range (N + 2),
        (M (a + 1) q : ℂ) * su3Char a q θ₁ θ₂) N
      (Finset.sum_eq_zero fun a _ => by simp [hM (a + 1) (N + 1) (by omega)])]
    have hinner : ∀ q ∈ Finset.range (N + 1),
        (∑ a ∈ Finset.range (N + 2), (M (a + 1) q : ℂ) * su3Char a q θ₁ θ₂) =
          ∑ p ∈ Finset.range (N + 1),
            (M p q : ℂ) * (if 0 < p then su3Char (p - 1) q θ₁ θ₂ else 0) := by
      intro q _
      have hlow := sum_shift_down2_arg (fun p => (M p q : ℂ) * su3Char (p - 1) q θ₁ θ₂) N
        (by simp [hM (N + 1) q (by omega)]) (by simp [hM (N + 2) q (by omega)])
      simp only [add_tsub_cancel_right] at hlow
      rw [hlow]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : 0 < p <;> simp [hp]
    rw [Finset.sum_congr rfl hinner]
    exact Finset.sum_comm
  rw [hs1, hs2, hs3]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold pieriAntiNext
  push_cast
  ring

theorem cosTrace_pow_eq_pieri (n : ℕ) (θ₁ θ₂ : ℝ) :
    (su3Char 1 0 θ₁ θ₂ + su3Char 0 1 θ₁ θ₂) ^ n =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        (pieriCoeff n a b : ℂ) * su3Char a b θ₁ θ₂ := by
  induction n with
  | zero =>
      simp [pieriCoeff, su3Char_zero_zero]
  | succ n ih =>
      rw [pow_succ', ih, add_mul]
      rw [sum_pieriFund n (pieriCoeff n) (pieriCoeff_support n) θ₁ θ₂,
        sum_pieriAnti n (pieriCoeff n) (pieriCoeff_support n) θ₁ θ₂,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold pieriCoeff
      push_cast
      ring

private theorem su3WeylIntegral_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) :
    su3WeylIntegral (fun θ₁ θ₂ => c * f θ₁ θ₂) = c * su3WeylIntegral f := by
  unfold su3WeylIntegral
  simp_rw [mul_left_comm ((su3VandermondeSq _ _ : ℂ)) c, intervalIntegral.integral_const_mul]
  ring

private theorem su3WeylIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (fun p : ℝ × ℝ => f i p.1 p.2)) :
    su3WeylIntegral (fun θ₁ θ₂ => ∑ i ∈ s, f i θ₁ θ₂) =
      ∑ i ∈ s, su3WeylIntegral (f i) := by
  unfold su3WeylIntegral
  have hterm : ∀ i ∈ s, Continuous (fun p : ℝ × ℝ =>
      (su3VandermondeSq p.1 p.2 : ℂ) * f i p.1 p.2) := fun i hi =>
    (Complex.continuous_ofReal.comp continuous_su3VandermondeSq).mul (hf i hi)
  have hinner : ∀ θ₁ : ℝ,
      (∫ θ₂ in (-Real.pi)..Real.pi, (su3VandermondeSq θ₁ θ₂ : ℂ) * ∑ i ∈ s, f i θ₁ θ₂) =
        ∑ i ∈ s, ∫ θ₂ in (-Real.pi)..Real.pi, (su3VandermondeSq θ₁ θ₂ : ℂ) * f i θ₁ θ₂ := by
    intro θ₁
    simp_rw [Finset.mul_sum]
    exact intervalIntegral.integral_finsetSum (f := fun i θ₂ =>
      (su3VandermondeSq θ₁ θ₂ : ℂ) * f i θ₁ θ₂) fun i hi =>
      (continuous_snd_p (f := fun a b => (su3VandermondeSq a b : ℂ) * f i a b)
        (hterm i hi) θ₁).intervalIntegrable _ _
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum (f := fun i θ₁ =>
      ∫ θ₂ in (-Real.pi)..Real.pi, (su3VandermondeSq θ₁ θ₂ : ℂ) * f i θ₁ θ₂) fun i hi =>
    (continuous_intervalIntegral_pi (f := fun a b => (su3VandermondeSq a b : ℂ) * f i a b)
      (hterm i hi)).intervalIntegrable _ _, Finset.mul_sum]

theorem su3WeylIntegral_cosTrace_pow (n p q : ℕ) :
    su3WeylIntegral (fun θ₁ θ₂ =>
        ((su3CosTrace θ₁ θ₂ : ℝ) : ℂ) ^ n * star (su3Char p q θ₁ θ₂)) =
      (((pieriCoeff n p q : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) := by
  have heq :
      (fun θ₁ θ₂ => ((su3CosTrace θ₁ θ₂ : ℝ) : ℂ) ^ n * star (su3Char p q θ₁ θ₂)) =
        fun θ₁ θ₂ => ((1 / 2 : ℂ) ^ n) *
          ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            (pieriCoeff n a b : ℂ) * (star (su3Char p q θ₁ θ₂) * su3Char a b θ₁ θ₂) := by
    ext θ₁ θ₂
    rw [su3CosTrace_eq_sum_chars θ₁ θ₂, mul_pow, cosTrace_pow_eq_pieri, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hg_cont : ∀ a b : ℕ, Continuous (fun x : ℝ × ℝ =>
      (pieriCoeff n a b : ℂ) * (star (su3Char p q x.1 x.2) * su3Char a b x.1 x.2)) :=
    fun a b => continuous_const.mul
      ((Complex.continuous_conj.comp (continuous_su3Char p q)).mul (continuous_su3Char a b))
  rw [heq, su3WeylIntegral_const_mul,
    su3WeylIntegral_finset_sum _ _ fun a _ => continuous_finsetSum _ fun b _ => hg_cont a b]
  have hsum :
      (∑ a ∈ Finset.range (n + 1), su3WeylIntegral (fun θ₁ θ₂ =>
          ∑ b ∈ Finset.range (n + 1),
            (pieriCoeff n a b : ℂ) * (star (su3Char p q θ₁ θ₂) * su3Char a b θ₁ θ₂))) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (pieriCoeff n a b : ℂ) *
            su3WeylIntegral (fun θ₁ θ₂ => star (su3Char p q θ₁ θ₂) * su3Char a b θ₁ θ₂) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [su3WeylIntegral_finset_sum _ _ fun b _ => hg_cont a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact su3WeylIntegral_const_mul _ _
  rw [hsum]
  have horth : ∀ a b : ℕ,
      su3WeylIntegral (fun θ₁ θ₂ => star (su3Char p q θ₁ θ₂) * su3Char a b θ₁ θ₂) =
        if p = a ∧ q = b then 1 else 0 := fun a b => su3Weyl_orthonormal p q a b
  simp_rw [horth]
  have hcollapse :
      (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (pieriCoeff n a b : ℂ) * (if p = a ∧ q = b then (1 : ℂ) else 0)) =
        (pieriCoeff n p q : ℂ) := by
    by_cases hpq : p ∈ Finset.range (n + 1) ∧ q ∈ Finset.range (n + 1)
    · have ha : ∀ a ∈ Finset.range (n + 1),
          (∑ b ∈ Finset.range (n + 1),
              (pieriCoeff n a b : ℂ) * (if p = a ∧ q = b then (1 : ℂ) else 0)) =
            if a = p then (pieriCoeff n p q : ℂ) else 0 := by
        intro a _
        by_cases hpa : a = p
        · subst hpa
          simp only [↓reduceIte, true_and]
          rw [Finset.sum_eq_single q]
          · simp
          · intro b _ hbq
            simp [hbq.symm]
          · intro hq_not
            exact (hq_not hpq.2).elim
        · simp [hpa, Ne.symm hpa]
      rw [Finset.sum_congr rfl ha, Finset.sum_ite_eq']
      simp [hpq.1]
    · have hzero : n < p + q := by
        rw [Finset.mem_range, Finset.mem_range] at hpq
        omega
      rw [pieriCoeff_support n p q hzero, Nat.cast_zero]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      by_cases h : p = a ∧ q = b
      · rcases h with ⟨rfl, rfl⟩
        exact (hpq ⟨ha, hb⟩).elim
      · simp [h]
  rw [hcollapse]
  push_cast
  rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]

/-! ### Taylor-Pieri Series and Strict Positivity -/

private theorem abs_su3VandermondeSq_le (θ₁ θ₂ : ℝ) : su3VandermondeSq θ₁ θ₂ ≤ 64 := by
  unfold su3VandermondeSq
  have h1 := Real.sin_sq_le_one ((θ₁ - θ₂) / 2)
  have h2 := Real.sin_sq_le_one ((2 * θ₂ + θ₁) / 2)
  have h3 := Real.sin_sq_le_one ((2 * θ₁ + θ₂) / 2)
  have h12 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 * Real.sin ((2 * θ₂ + θ₁) / 2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.sin ((θ₁ - θ₂) / 2)), sq_nonneg (Real.sin ((2 * θ₂ + θ₁) / 2))]
  have h123 :
      Real.sin ((θ₁ - θ₂) / 2) ^ 2 * Real.sin ((2 * θ₂ + θ₁) / 2) ^ 2 *
        Real.sin ((2 * θ₁ + θ₂) / 2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.sin ((2 * θ₁ + θ₂) / 2)),
      mul_nonneg (sq_nonneg (Real.sin ((θ₁ - θ₂) / 2)))
        (sq_nonneg (Real.sin ((2 * θ₂ + θ₁) / 2)))]
  linarith

private theorem complex_exp_tsum (z : ℂ) :
    Complex.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  simp only [smul_eq_mul]
  refine tsum_congr fun n => ?_
  ring

private theorem pieriCoeff_div_pow_le (n p q : ℕ) :
    (pieriCoeff n p q : ℝ) / (2 : ℝ) ^ n ≤ (32 / 3 : ℝ) * ((3 : ℝ) ^ n * (irrepDim p q : ℝ)) := by
  have hp := su3WeylIntegral_cosTrace_pow n p q
  have hre := congrArg Complex.re hp
  rw [Complex.ofReal_re] at hre
  rw [← hre]
  refine le_trans (Complex.re_le_norm _) ?_
  unfold su3WeylIntegral
  dsimp only
  rw [Complex.norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 6 * (2 * Real.pi) ^ 2)]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let K : ℝ → ℝ → ℂ := fun θ₁ θ₂ =>
    (su3VandermondeSq θ₁ θ₂ : ℂ) *
      (((su3CosTrace θ₁ θ₂ : ℝ) : ℂ) ^ n * star (su3Char p q θ₁ θ₂))
  have hK_cont : Continuous (fun x : ℝ × ℝ => K x.1 x.2) :=
    (Complex.continuous_ofReal.comp continuous_su3VandermondeSq).mul
      (((Complex.continuous_ofReal.comp continuous_su3CosTrace).pow n).mul
        (Complex.continuous_conj.comp (continuous_su3Char p q)))
  have hK_bd : ∀ θ₁ θ₂ : ℝ, ‖K θ₁ θ₂‖ ≤ 64 * ((3 : ℝ) ^ n * (irrepDim p q : ℝ)) := by
    intro θ₁ θ₂
    have hV : ‖(su3VandermondeSq θ₁ θ₂ : ℂ)‖ ≤ 64 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (su3VandermondeSq_nonneg _ _)]
      exact abs_su3VandermondeSq_le θ₁ θ₂
    have hcos : ‖((su3CosTrace θ₁ θ₂ : ℝ) : ℂ)‖ ≤ 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [su3CosTrace_ge_neg_three_halves θ₁ θ₂], su3CosTrace_le_three θ₁ θ₂⟩
    have hchi : ‖star (su3Char p q θ₁ θ₂)‖ ≤ (irrepDim p q : ℝ) := by
      simpa using norm_su3Char_le p q θ₁ θ₂
    dsimp [K]
    rw [norm_mul, norm_mul, norm_pow]
    exact mul_le_mul hV (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcos n) hchi
      (by positivity) (by positivity)) (by positivity) (by norm_num)
  have hint_nrm :
      ‖∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, K θ₁ θ₂‖ ≤
        (64 * (2 * Real.pi) ^ 2) * ((3 : ℝ) ^ n * (irrepDim p q : ℝ)) := by
    rw [intervalIntegral.integral_of_le hpi]
    have houter_c := continuous_intervalIntegral_pi hK_cont
    calc
      ‖∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, K θ₁ θ₂‖
          ≤ ∫ θ₁ in Set.Ioc (-Real.pi) Real.pi,
              ‖∫ θ₂ in (-Real.pi)..Real.pi, K θ₁ θ₂‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ₁ in Set.Ioc (-Real.pi) Real.pi,
            (2 * Real.pi) * (64 * ((3 : ℝ) ^ n * (irrepDim p q : ℝ))) := by
          refine setIntegral_mono_on houter_c.integrableOn_Ioc.norm
            continuous_const.integrableOn_Ioc measurableSet_Ioc fun θ₁ _ => ?_
          rw [intervalIntegral.integral_of_le hpi]
          calc
            ‖∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, K θ₁ θ₂‖
                ≤ ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, ‖K θ₁ θ₂‖ :=
                  norm_integral_le_integral_norm _
            _ ≤ ∫ _θ₂ in Set.Ioc (-Real.pi) Real.pi,
                  64 * ((3 : ℝ) ^ n * (irrepDim p q : ℝ)) :=
                setIntegral_mono_on (continuous_snd_p hK_cont θ₁).integrableOn_Ioc.norm
                  continuous_const.integrableOn_Ioc measurableSet_Ioc fun θ₂ _ => hK_bd θ₁ θ₂
            _ = (2 * Real.pi) * (64 * ((3 : ℝ) ^ n * (irrepDim p q : ℝ))) := by
                  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
      _ = (64 * (2 * Real.pi) ^ 2) * ((3 : ℝ) ^ n * (irrepDim p q : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
  calc
    (6 * (2 * Real.pi) ^ 2)⁻¹ *
        ‖∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, K θ₁ θ₂‖
        ≤ (6 * (2 * Real.pi) ^ 2)⁻¹ *
            ((64 * (2 * Real.pi) ^ 2) * ((3 : ℝ) ^ n * (irrepDim p q : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_nrm (by positivity)
    _ = (32 / 3 : ℝ) * ((3 : ℝ) ^ n * (irrepDim p q : ℝ)) := by
          have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi_ne]
          ring

theorem su3CharCoeff_eq_tsum_pieri (p q : ℕ) (β : ℝ) :
    su3CharCoeff p q β =
      ∑' n : ℕ, ((β / 3) ^ n / (n.factorial : ℝ)) * ((pieriCoeff n p q : ℝ) / (2 : ℝ) ^ n) := by
  have hc := su3Weyl_boltzmann_eq_barsCreutz p q β
  let T : ℕ → ℝ → ℝ → ℂ := fun n θ₁ θ₂ =>
    (su3VandermondeSq θ₁ θ₂ : ℂ) *
      ((((β / 3 : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
        (((su3CosTrace θ₁ θ₂ : ℝ) : ℂ) ^ n * star (su3Char p q θ₁ θ₂)))
  have hT_cont : ∀ n : ℕ, Continuous (fun x : ℝ × ℝ => T n x.1 x.2) := fun n => by
    dsimp [T]
    exact (Complex.continuous_ofReal.comp continuous_su3VandermondeSq).mul
      (continuous_const.mul
        (((Complex.continuous_ofReal.comp continuous_su3CosTrace).pow n).mul
          (Complex.continuous_conj.comp (continuous_su3Char p q))))
  let C : ℝ := 64 * (irrepDim p q : ℝ)
  have hT_bound : ∀ n : ℕ, ∀ θ₁ θ₂ : ℝ,
      ‖T n θ₁ θ₂‖ ≤ C * (|β| ^ n / (n.factorial : ℝ)) := by
    intro n θ₁ θ₂
    have hV : ‖(su3VandermondeSq θ₁ θ₂ : ℂ)‖ ≤ 64 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (su3VandermondeSq_nonneg _ _)]
      exact abs_su3VandermondeSq_le θ₁ θ₂
    have hcos : ‖((su3CosTrace θ₁ θ₂ : ℝ) : ℂ)‖ ≤ 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [su3CosTrace_ge_neg_three_halves θ₁ θ₂], su3CosTrace_le_three θ₁ θ₂⟩
    have hchi : ‖star (su3Char p q θ₁ θ₂)‖ ≤ (irrepDim p q : ℝ) := by
      simpa using norm_su3Char_le p q θ₁ θ₂
    have hb : ‖((β / 3 : ℝ) : ℂ)‖ = |β| / 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
      norm_num
    dsimp [T]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    calc
      ‖(su3VandermondeSq θ₁ θ₂ : ℂ)‖ *
          (‖((β / 3 : ℝ) : ℂ)‖ ^ n / (n.factorial : ℝ) *
            (‖((su3CosTrace θ₁ θ₂ : ℝ) : ℂ)‖ ^ n * ‖star (su3Char p q θ₁ θ₂)‖))
          ≤ 64 * (((|β| / 3) ^ n / (n.factorial : ℝ)) * (3 ^ n * (irrepDim p q : ℝ))) := by
            rw [hb]
            refine mul_le_mul hV ?_ (by positivity) (by norm_num)
            refine mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
              le_rfl n) (by positivity)) ?_ (by positivity) (by positivity)
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcos n) hchi (by positivity)
              (by positivity)
      _ = C * (|β| ^ n / (n.factorial : ℝ)) := by
            dsimp [C]
            rw [div_pow, show (3 : ℝ) ^ n * (irrepDim p q : ℝ) =
                (irrepDim p q : ℝ) * (3 : ℝ) ^ n by ring]
            have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h3n]
  have hT_pointwise : ∀ θ₁ θ₂ : ℝ,
      (∑' n : ℕ, T n θ₁ θ₂) =
        (su3VandermondeSq θ₁ θ₂ : ℂ) *
          (Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂)) := by
    intro θ₁ θ₂
    have hexp :
        Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) =
          ∑' n : ℕ, (((β / 3 : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
            ((su3CosTrace θ₁ θ₂ : ℝ) : ℂ) ^ n := by
      rw [complex_exp_tsum]
      refine tsum_congr fun n => ?_
      push_cast
      rw [mul_pow]
      ring
    rw [hexp, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp [T]
    ring
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hinner : ∀ θ₁ : ℝ,
      (∫ θ₂ in (-Real.pi)..Real.pi, ∑' n : ℕ, T n θ₁ θ₂) =
        ∑' n : ℕ, ∫ θ₂ in (-Real.pi)..Real.pi, T n θ₁ θ₂ := by
    intro θ₁
    rw [intervalIntegral.integral_of_le hpi]
    have hint_n : ∀ n : ℕ, IntegrableOn (T n θ₁) (Set.Ioc (-Real.pi) Real.pi) := fun n =>
      (continuous_snd_p (hT_cont n) θ₁).integrableOn_Ioc
    have hsum_int : Summable fun n : ℕ =>
        ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, ‖T n θ₁ θ₂‖ := by
      have hM : Summable fun n : ℕ =>
          (2 * Real.pi * C) * (|β| ^ n / (n.factorial : ℝ)) :=
        (Real.summable_pow_div_factorial |β|).mul_left _
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) hM
      calc
        (∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, ‖T n θ₁ θ₂‖)
            ≤ ∫ _θ₂ in Set.Ioc (-Real.pi) Real.pi, C * (|β| ^ n / (n.factorial : ℝ)) :=
              setIntegral_mono_on (hint_n n).norm continuous_const.integrableOn_Ioc
                measurableSet_Ioc fun θ₂ _ => hT_bound n θ₁ θ₂
        _ = (2 * Real.pi * C) * (|β| ^ n / (n.factorial : ℝ)) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
    rw [← integral_tsum_of_summable_integral_norm hint_n hsum_int]
    exact tsum_congr fun n => (intervalIntegral.integral_of_le hpi).symm
  let H : ℕ → ℝ → ℂ := fun n θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, T n θ₁ θ₂
  have hH_cont : ∀ n : ℕ, Continuous (H n) := fun n =>
    continuous_intervalIntegral_pi (hT_cont n)
  have hH_bound : ∀ n : ℕ, ∀ θ₁ : ℝ,
      ‖H n θ₁‖ ≤ (2 * Real.pi * C) * (|β| ^ n / (n.factorial : ℝ)) := by
    intro n θ₁
    dsimp [H]
    rw [intervalIntegral.integral_of_le hpi]
    have hint_n : IntegrableOn (T n θ₁) (Set.Ioc (-Real.pi) Real.pi) :=
      (continuous_snd_p (hT_cont n) θ₁).integrableOn_Ioc
    calc
      ‖∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, T n θ₁ θ₂‖
          ≤ ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, ‖T n θ₁ θ₂‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ₂ in Set.Ioc (-Real.pi) Real.pi, C * (|β| ^ n / (n.factorial : ℝ)) :=
            setIntegral_mono_on hint_n.norm continuous_const.integrableOn_Ioc
              measurableSet_Ioc fun θ₂ _ => hT_bound n θ₁ θ₂
      _ = (2 * Real.pi * C) * (|β| ^ n / (n.factorial : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
  have houter :
      (∫ θ₁ in (-Real.pi)..Real.pi, ∑' n : ℕ, H n θ₁) = ∑' n : ℕ,
        ∫ θ₁ in (-Real.pi)..Real.pi, H n θ₁ := by
    rw [intervalIntegral.integral_of_le hpi]
    have hint_n : ∀ n : ℕ, IntegrableOn (H n) (Set.Ioc (-Real.pi) Real.pi) := fun n =>
      (hH_cont n).integrableOn_Ioc
    have hsum_int : Summable fun n : ℕ =>
        ∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, ‖H n θ₁‖ := by
      have hM : Summable fun n : ℕ =>
          ((2 * Real.pi) ^ 2 * C) * (|β| ^ n / (n.factorial : ℝ)) :=
        (Real.summable_pow_div_factorial |β|).mul_left _
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) hM
      calc
        (∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, ‖H n θ₁‖)
            ≤ ∫ _θ₁ in Set.Ioc (-Real.pi) Real.pi,
                (2 * Real.pi * C) * (|β| ^ n / (n.factorial : ℝ)) :=
              setIntegral_mono_on (hint_n n).norm continuous_const.integrableOn_Ioc
                measurableSet_Ioc fun θ₁ _ => hH_bound n θ₁
        _ = ((2 * Real.pi) ^ 2 * C) * (|β| ^ n / (n.factorial : ℝ)) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
    rw [← integral_tsum_of_summable_integral_norm hint_n hsum_int]
    exact tsum_congr fun n => (intervalIntegral.integral_of_le hpi).symm
  have hWeyl_eq :
      su3WeylIntegral (fun θ₁ θ₂ =>
          Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂)) =
        (((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹) *
          ∑' n : ℕ, ∫ θ₁ in (-Real.pi)..Real.pi, H n θ₁ := by
    unfold su3WeylIntegral
    congr 1
    have hf_eq :
        (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi,
          (su3VandermondeSq θ₁ θ₂ : ℂ) *
            (Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂))) =
          fun θ₁ : ℝ => ∑' n : ℕ, H n θ₁ := by
      ext θ₁
      rw [← hinner θ₁]
      exact intervalIntegral.integral_congr fun θ₂ _ => (hT_pointwise θ₁ θ₂).symm
    rw [hf_eq, houter]
  have hterm_val : ∀ n : ℕ,
      (((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹) * (∫ θ₁ in (-Real.pi)..Real.pi, H n θ₁) =
        ((((β / 3) ^ n / (n.factorial : ℝ)) *
          ((pieriCoeff n p q : ℝ) / (2 : ℝ) ^ n) : ℝ) : ℂ) := by
    intro n
    have hp := su3WeylIntegral_cosTrace_pow n p q
    have hH : H n = fun θ₁ : ℝ =>
        ((((β / 3 : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
          ∫ θ₂ in (-Real.pi)..Real.pi,
            (su3VandermondeSq θ₁ θ₂ : ℂ) *
              (((su3CosTrace θ₁ θ₂ : ℝ) : ℂ) ^ n * star (su3Char p q θ₁ θ₂))) := by
      ext θ₁
      dsimp [H, T]
      simp_rw [mul_left_comm ((su3VandermondeSq _ _ : ℂ))
        ((((β / 3 : ℝ) : ℂ) ^ n / (n.factorial : ℂ)))]
      rw [intervalIntegral.integral_const_mul]
    rw [hH, intervalIntegral.integral_const_mul, mul_left_comm]
    change (((β / 3 : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
        su3WeylIntegral (fun θ₁ θ₂ =>
          ((su3CosTrace θ₁ θ₂ : ℝ) : ℂ) ^ n * star (su3Char p q θ₁ θ₂)) = _
    rw [hp]
    push_cast
    rfl
  rw [hWeyl_eq] at hc
  have hsum_H : Summable fun n : ℕ => ∫ θ₁ in (-Real.pi)..Real.pi, H n θ₁ := by
    have hM : Summable fun n : ℕ =>
        ((2 * Real.pi) ^ 2 * C) * (|β| ^ n / (n.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial |β|).mul_left _
    refine Summable.of_norm_bounded hM fun n => ?_
    rw [intervalIntegral.integral_of_le hpi]
    calc
      ‖∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, H n θ₁‖
          ≤ ∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, ‖H n θ₁‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ₁ in Set.Ioc (-Real.pi) Real.pi,
            (2 * Real.pi * C) * (|β| ^ n / (n.factorial : ℝ)) :=
          setIntegral_mono_on (hH_cont n).integrableOn_Ioc.norm continuous_const.integrableOn_Ioc
            measurableSet_Ioc fun θ₁ _ => hH_bound n θ₁
      _ = ((2 * Real.pi) ^ 2 * C) * (|β| ^ n / (n.factorial : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
  rw [← hsum_H.tsum_mul_left] at hc
  simp_rw [hterm_val, ← Complex.ofReal_tsum] at hc
  exact Complex.ofReal_inj.mp hc.symm

theorem su3CharCoeff_pos {p q : ℕ} {β : ℝ} (hβ : 0 < β) : 0 < su3CharCoeff p q β := by
  rw [su3CharCoeff_eq_tsum_pieri]
  let f : ℕ → ℝ := fun n => ((β / 3) ^ n / (n.factorial : ℝ)) * ((pieriCoeff n p q : ℝ) / 2 ^ n)
  have hnn : ∀ n : ℕ, 0 ≤ f n := fun n => by dsimp [f]; positivity
  have hterm : 0 < f (p + q) := by
    have hpR : (1 : ℝ) ≤ (pieriCoeff (p + q) p q : ℝ) := by exact_mod_cast pieriCoeff_pos_at p q
    dsimp [f]
    positivity
  have hsum_real : Summable f := by
    have hM : Summable fun n : ℕ =>
        ((32 / 3 : ℝ) * (irrepDim p q : ℝ)) * (β ^ n / (n.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial β).mul_left _
    refine Summable.of_nonneg_of_le hnn (fun n => ?_) hM
    dsimp [f]
    have hle := pieriCoeff_div_pow_le n p q
    calc
      ((β / 3) ^ n / (n.factorial : ℝ)) * ((pieriCoeff n p q : ℝ) / 2 ^ n)
          ≤ ((β / 3) ^ n / (n.factorial : ℝ)) *
              ((32 / 3 : ℝ) * ((3 : ℝ) ^ n * (irrepDim p q : ℝ))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((32 / 3 : ℝ) * (irrepDim p q : ℝ)) * (β ^ n / (n.factorial : ℝ)) := by
            rw [div_pow]
            have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h3n]
  exact lt_of_lt_of_le hterm (hsum_real.le_tsum (p + q) fun n _ => hnn n)

theorem su3CharRatio_pos {p q : ℕ} {β : ℝ} (hβ : 0 < β) : 0 < su3CharRatio p q β := by
  unfold su3CharRatio
  have hnum := su3CharCoeff_pos (p := p) (q := q) hβ
  have hz := su3PlaqZ_pos β
  have hd : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  exact div_pos hnum (mul_pos hd hz)

theorem su3StringTension_pos {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) {β : ℝ} (hβ : 0 < β) :
    0 < su3StringTension p q β := by
  unfold su3StringTension
  have hu0 := su3CharRatio_pos (p := p) (q := q) hβ
  have hu1 := su3CharRatio_lt_one hpq β
  exact neg_pos.mpr (Real.log_neg hu0 hu1)

/-! ### Exact Partition-Function Derivative `z₁'(β) = c_{1,0}(β) / 3` -/

private theorem su3CosTrace_abs_le_three (θ₁ θ₂ : ℝ) : |su3CosTrace θ₁ θ₂| ≤ 3 :=
  abs_le.mpr ⟨by linarith [su3CosTrace_ge_neg_three_halves θ₁ θ₂], su3CosTrace_le_three θ₁ θ₂⟩

private theorem exp_slope_bound (β h θ₁ θ₂ : ℝ) (hh : h ≠ 0) (hh1 : |h| ≤ 1) :
    |(Real.exp (((β + h) / 3) * su3CosTrace θ₁ θ₂) -
        Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) / h| ≤
      Real.exp (|β| + 1) := by
  let c : ℝ := su3CosTrace θ₁ θ₂ / 3
  have hc_abs : |c| ≤ 1 := by
    have h3 := su3CosTrace_abs_le_three θ₁ θ₂
    dsimp [c]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => Real.exp (x * c)) (c * Real.exp (t * c)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => x * c) (1 * c) t := (hasDerivAt_id t).mul_const c
    have h2 := HasDerivAt.comp t (Real.hasDerivAt_exp (t * c)) h1
    exact h2.congr_deriv (by ring)
  let φ : ℝ → ℝ := fun t => Real.exp (t * c)
  have hφ_eq : Real.exp (((β + h) / 3) * su3CosTrace θ₁ θ₂) = φ (β + h) ∧
      Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) = φ β := by
    constructor <;> simp [φ, c] <;> ring_nf
  rw [hφ_eq.1, hφ_eq.2]
  have hmvt : ∃ ξ : ℝ, ξ ∈ Set.Icc (min β (β + h)) (max β (β + h)) ∧
      (φ (β + h) - φ β) / h = c * Real.exp (ξ * c) := by
    by_cases hpos : 0 < h
    · have hlt : β < β + h := by linarith
      rcases exists_hasDerivAt_eq_slope φ (fun t => c * Real.exp (t * c)) hlt
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => hderiv t) with ⟨ξ, hξ, hslope⟩
      refine ⟨ξ, ⟨min_le_of_left_le hξ.1.le, le_max_of_le_right hξ.2.le⟩, ?_⟩
      rw [show β + h - β = h by ring] at hslope
      exact hslope.symm
    · have hh_neg : h < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hh
      have hlt : β + h < β := by linarith
      rcases exists_hasDerivAt_eq_slope φ (fun t => c * Real.exp (t * c)) hlt
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => hderiv t) with ⟨ξ, hξ, hslope⟩
      refine ⟨ξ, ⟨min_le_of_right_le hξ.1.le, le_max_of_le_left hξ.2.le⟩, ?_⟩
      have heq : (φ (β + h) - φ β) / h = (φ β - φ (β + h)) / (β - (β + h)) := by
        field_simp [hh]
        ring
      rw [heq]
      exact hslope.symm
  rcases hmvt with ⟨ξ, hξ, hslope⟩
  rw [hslope, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hξ_abs : |ξ| ≤ |β| + 1 := by
    have hbh : |β + h| ≤ |β| + 1 := (abs_add_le β h).trans (by linarith)
    rw [abs_le] at hbh ⊢
    rcases abs_le.mp (le_rfl : |β| ≤ |β|) with ⟨hb1, hb2⟩
    have hmin : -(|β| + 1) ≤ min β (β + h) := le_min (by linarith) hbh.1
    have hmax : max β (β + h) ≤ |β| + 1 := max_le (by linarith) hbh.2
    exact ⟨hmin.trans hξ.1, hξ.2.trans hmax⟩
  have hxc : ξ * c ≤ |β| + 1 := calc
    ξ * c ≤ |ξ * c| := le_abs_self _
    _ = |ξ| * |c| := abs_mul ξ c
    _ ≤ (|β| + 1) * 1 := mul_le_mul hξ_abs hc_abs (abs_nonneg c) (by positivity)
    _ = |β| + 1 := mul_one _
  calc
    |c| * Real.exp (ξ * c) ≤ 1 * Real.exp (ξ * c) :=
        mul_le_mul_of_nonneg_right hc_abs (Real.exp_nonneg _)
    _ = Real.exp (ξ * c) := one_mul _
    _ ≤ Real.exp (|β| + 1) := Real.exp_le_exp.mpr hxc

private theorem su3PlaqZ_eq_real_weyl (β : ℝ) :
    su3PlaqZ β = (6 * (2 * Real.pi) ^ 2)⁻¹ *
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) := by
  unfold su3PlaqZ
  rw [su3CharCoeff_eq_real_weyl 0 0 β]
  simp [su3Char_zero_zero]

private theorem su3CharCoeff_one_zero_div_three (β : ℝ) :
    su3CharCoeff 1 0 β / 3 = (6 * (2 * Real.pi) ^ 2)⁻¹ *
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        su3VandermondeSq θ₁ θ₂ *
          ((su3CosTrace θ₁ θ₂ / 3) * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) := by
  have hsum_c : su3CharCoeff 1 0 β + su3CharCoeff 0 1 β = 2 * su3CharCoeff 1 0 β := by
    rw [su3CharCoeff_conj 0 1 β, two_mul]
  have hcos_re : ∀ θ₁ θ₂ : ℝ,
      (su3Char 1 0 θ₁ θ₂).re + (su3Char 0 1 θ₁ θ₂).re = 2 * su3CosTrace θ₁ θ₂ := by
    intro θ₁ θ₂
    have hre := congrArg Complex.re (su3CosTrace_eq_sum_chars θ₁ θ₂)
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, Complex.add_re] at hre
    linarith
  let f₀ : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
    su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)
  have hf₀_cont : Continuous (fun x : ℝ × ℝ => f₀ x.1 x.2) :=
    continuous_su3VandermondeSq.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_su3CosTrace))
  have hf1_cont : Continuous (fun x : ℝ × ℝ => f₀ x.1 x.2 * (su3Char 1 0 x.1 x.2).re) :=
    hf₀_cont.mul (Complex.continuous_re.comp (continuous_su3Char 1 0))
  have hf2_cont : Continuous (fun x : ℝ × ℝ => f₀ x.1 x.2 * (su3Char 0 1 x.1 x.2).re) :=
    hf₀_cont.mul (Complex.continuous_re.comp (continuous_su3Char 0 1))
  have hf1_in : ∀ θ₁ : ℝ, Continuous (fun θ₂ : ℝ => f₀ θ₁ θ₂ * (su3Char 1 0 θ₁ θ₂).re) :=
    fun θ₁ => continuous_snd_p (f := fun a b => f₀ a b * (su3Char 1 0 a b).re) hf1_cont θ₁
  have hf2_in : ∀ θ₁ : ℝ, Continuous (fun θ₂ : ℝ => f₀ θ₁ θ₂ * (su3Char 0 1 θ₁ θ₂).re) :=
    fun θ₁ => continuous_snd_p (f := fun a b => f₀ a b * (su3Char 0 1 a b).re) hf2_cont θ₁
  have hint_sum :
      su3CharCoeff 1 0 β + su3CharCoeff 0 1 β = (6 * (2 * Real.pi) ^ 2)⁻¹ *
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          f₀ θ₁ θ₂ * (2 * su3CosTrace θ₁ θ₂) := by
    rw [su3CharCoeff_eq_real_weyl 1 0 β, su3CharCoeff_eq_real_weyl 0 1 β, ← mul_add]
    congr 1
    rw [← intervalIntegral.integral_add
      ((continuous_intervalIntegral_pi
        (f := fun a b => f₀ a b * (su3Char 1 0 a b).re) hf1_cont).intervalIntegrable _ _)
      ((continuous_intervalIntegral_pi
        (f := fun a b => f₀ a b * (su3Char 0 1 a b).re) hf2_cont).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ₁ _ => ?_
    rw [← intervalIntegral.integral_add
      ((hf1_in θ₁).intervalIntegrable _ _) ((hf2_in θ₁).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ₂ _ => ?_
    rw [← mul_add, hcos_re θ₁ θ₂]
  have h1 : su3CharCoeff 1 0 β / 3 = (1 / 6 : ℝ) * (su3CharCoeff 1 0 β + su3CharCoeff 0 1 β) := by
    rw [hsum_c]; ring
  rw [h1, hint_sum]
  have hpull :
      (1 / 6 : ℝ) * ((6 * (2 * Real.pi) ^ 2)⁻¹ *
          ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
            f₀ θ₁ θ₂ * (2 * su3CosTrace θ₁ θ₂)) =
        (6 * (2 * Real.pi) ^ 2)⁻¹ *
          ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
            (1 / 6 : ℝ) * (f₀ θ₁ θ₂ * (2 * su3CosTrace θ₁ θ₂)) := by
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ₁ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
  rw [hpull]
  congr 1
  refine intervalIntegral.integral_congr fun θ₁ _ => ?_
  refine intervalIntegral.integral_congr fun θ₂ _ => ?_
  dsimp [f₀]
  ring

/-- Exact partition-function derivative `z₁'(β) = c_{1,0}(β) / 3 = z₁(β) u₃(β)`. -/
theorem hasDerivAt_su3PlaqZ (β : ℝ) : HasDerivAt su3PlaqZ (su3CharCoeff 1 0 β / 3) β := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Filter.tendsto_iff_seq_tendsto]
  intro u hu
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) :=
    hu.mono_right nhdsWithin_le_nhds
  have hu_ne : ∀ᶠ n in Filter.atTop, u n ≠ 0 := by
    have hpr : Filter.Tendsto u Filter.atTop (Filter.principal ({0} : Set ℝ)ᶜ) :=
      hu.mono_right inf_le_right
    simpa [Filter.tendsto_principal] using hpr
  rcases Filter.eventually_atTop.mp hu_ne with ⟨N1, hN1⟩
  rcases (Metric.tendsto_atTop.mp hu_lim) 1 zero_lt_one with ⟨N2, hN2⟩
  let N : ℕ := max N1 N2
  have hN : ∀ n ≥ N, u n ≠ 0 ∧ |u n| ≤ 1 := fun n hn => by
    refine ⟨hN1 n (le_trans (le_max_left _ _) hn), ?_⟩
    have hd := hN2 n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero] at hd
    exact hd.le
  rw [← Filter.tendsto_add_atTop_iff_nat N]
  let v : ℕ → ℝ := fun n => u (n + N)
  have hv_ne : ∀ n : ℕ, v n ≠ 0 := fun n => (hN (n + N) (by omega)).1
  have hv_le1 : ∀ n : ℕ, |v n| ≤ 1 := fun n => (hN (n + N) (by omega)).2
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds 0) :=
    hu_lim.comp (Filter.tendsto_add_atTop_nat N)
  let g : ℕ → ℝ → ℝ → ℝ := fun n θ₁ θ₂ =>
    su3VandermondeSq θ₁ θ₂ *
      ((Real.exp (((β + v n) / 3) * su3CosTrace θ₁ θ₂) -
          Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) / v n)
  let gLim : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
    su3VandermondeSq θ₁ θ₂ * ((su3CosTrace θ₁ θ₂ / 3) * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))
  have hg_cont : ∀ n : ℕ, Continuous (fun x : ℝ × ℝ => g n x.1 x.2) := fun n => by
    dsimp [g]
    exact continuous_su3VandermondeSq.mul
      (((Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace))).div_const _)
  have hgLim_cont : Continuous (fun x : ℝ × ℝ => gLim x.1 x.2) := by
    dsimp [gLim]
    exact continuous_su3VandermondeSq.mul
      ((continuous_su3CosTrace.div_const 3).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace)))
  have hg_ptwise : ∀ θ₁ θ₂ : ℝ,
      Filter.Tendsto (fun n : ℕ => g n θ₁ θ₂) Filter.atTop (nhds (gLim θ₁ θ₂)) := by
    intro θ₁ θ₂
    let φ : ℝ → ℝ := fun t => Real.exp ((t / 3) * su3CosTrace θ₁ θ₂)
    have h1 : HasDerivAt (fun t : ℝ => (t / 3) * su3CosTrace θ₁ θ₂)
        (1 / 3 * su3CosTrace θ₁ θ₂) β :=
      ((hasDerivAt_id β).div_const 3).mul_const (su3CosTrace θ₁ θ₂)
    have h2 := HasDerivAt.comp β (Real.hasDerivAt_exp (β / 3 * su3CosTrace θ₁ θ₂)) h1
    have hderiv : HasDerivAt (fun t : ℝ => Real.exp ((t / 3) * su3CosTrace θ₁ θ₂))
        ((su3CosTrace θ₁ θ₂ / 3) * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) β :=
      h2.congr_deriv (by ring)
    let φ : ℝ → ℝ := fun t => Real.exp ((t / 3) * su3CosTrace θ₁ θ₂)
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    have hvn : Filter.Tendsto v Filter.atTop (nhdsWithin 0 ({0} : Set ℝ)ᶜ) :=
      Filter.tendsto_inf.mpr
        ⟨hv_lim, Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hv_ne)⟩
    have hseq := hslope.comp hvn
    have hfn : (fun n : ℕ => g n θ₁ θ₂) =
        fun n : ℕ => su3VandermondeSq θ₁ θ₂ * ((v n)⁻¹ • (φ (β + v n) - φ β)) := by
      ext n
      dsimp [g, φ]
      simp only [div_eq_inv_mul]
    rw [hfn]
    exact tendsto_const_nhds.mul hseq
  let B : ℝ := 64 * Real.exp (|β| + 1)
  have hg_bound : ∀ n : ℕ, ∀ θ₁ θ₂ : ℝ, ‖g n θ₁ θ₂‖ ≤ B := by
    intro n θ₁ θ₂
    dsimp [g, B]
    simp only [abs_mul, abs_of_nonneg (su3VandermondeSq_nonneg _ _)]
    exact mul_le_mul (abs_su3VandermondeSq_le θ₁ θ₂)
      (exp_slope_bound β (v n) θ₁ θ₂ (hv_ne n) (hv_le1 n))
      (abs_nonneg _) (by norm_num)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let G : ℕ → ℝ → ℝ := fun n θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, g n θ₁ θ₂
  let GLim : ℝ → ℝ := fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, gLim θ₁ θ₂
  have hG_ptwise : ∀ θ₁ : ℝ, Filter.Tendsto (fun n : ℕ => G n θ₁) Filter.atTop (nhds (GLim θ₁)) :=
    fun θ₁ => by
      dsimp [G, GLim]
      simp_rw [intervalIntegral.integral_of_le hpi]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun n => (continuous_snd_p (hg_cont n) θ₁).aestronglyMeasurable.restrict)
        continuous_const.integrableOn_Ioc
        (fun n => Filter.Eventually.of_forall fun θ₂ => hg_bound n θ₁ θ₂)
        (Filter.Eventually.of_forall fun θ₂ => hg_ptwise θ₁ θ₂)
  have hG_bound : ∀ n : ℕ, ∀ θ₁ : ℝ, ‖G n θ₁‖ ≤ (2 * Real.pi) * B := by
    intro n θ₁
    dsimp [G]
    rw [intervalIntegral.integral_of_le hpi]
    calc
      ‖∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, g n θ₁ θ₂‖
          ≤ ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, ‖g n θ₁ θ₂‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ₂ in Set.Ioc (-Real.pi) Real.pi, B :=
          setIntegral_mono_on (continuous_snd_p (hg_cont n) θ₁).integrableOn_Ioc.norm
            continuous_const.integrableOn_Ioc measurableSet_Ioc fun θ₂ _ => hg_bound n θ₁ θ₂
      _ = (2 * Real.pi) * B := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
  have hG_cont : ∀ n : ℕ, Continuous (G n) := fun n =>
    continuous_intervalIntegral_pi (hg_cont n)
  have houter :
      Filter.Tendsto (fun n : ℕ => ∫ θ₁ in (-Real.pi)..Real.pi, G n θ₁) Filter.atTop
        (nhds (∫ θ₁ in (-Real.pi)..Real.pi, GLim θ₁)) := by
    simp_rw [intervalIntegral.integral_of_le hpi]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (2 * Real.pi) * B)
      (fun n => (hG_cont n).aestronglyMeasurable.restrict)
      continuous_const.integrableOn_Ioc
      (fun n => Filter.Eventually.of_forall fun θ₁ => hG_bound n θ₁)
      (Filter.Eventually.of_forall fun θ₁ => hG_ptwise θ₁)
  have hlhs : (fun n : ℕ => (u (n + N))⁻¹ • (su3PlaqZ (β + u (n + N)) - su3PlaqZ β)) =
      fun n : ℕ => (6 * (2 * Real.pi) ^ 2)⁻¹ * ∫ θ₁ in (-Real.pi)..Real.pi, G n θ₁ := by
    ext n
    change (v n)⁻¹ * (su3PlaqZ (β + v n) - su3PlaqZ β) = _
    rw [su3PlaqZ_eq_real_weyl (β + v n), su3PlaqZ_eq_real_weyl β, ← mul_sub, ← mul_assoc,
      mul_comm (v n)⁻¹, mul_assoc]
    congr 1
    let f₁ : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
      su3VandermondeSq θ₁ θ₂ * Real.exp (((β + v n) / 3) * su3CosTrace θ₁ θ₂)
    let f₂ : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
      su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)
    have hf1_cont : Continuous (fun x : ℝ × ℝ => f₁ x.1 x.2) :=
      continuous_su3VandermondeSq.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace))
    have hf2_cont : Continuous (fun x : ℝ × ℝ => f₂ x.1 x.2) :=
      continuous_su3VandermondeSq.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace))
    rw [← intervalIntegral.integral_sub
        ((continuous_intervalIntegral_pi hf1_cont).intervalIntegrable _ _)
        ((continuous_intervalIntegral_pi hf2_cont).intervalIntegrable _ _)]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₁ _ => ?_
    rw [← intervalIntegral.integral_sub
        ((continuous_snd_p hf1_cont θ₁).intervalIntegrable _ _)
        ((continuous_snd_p hf2_cont θ₁).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₂ _ => ?_
    dsimp [G, g, f₁, f₂]
    rw [div_eq_inv_mul]
    ring
  change Filter.Tendsto (fun n : ℕ => (u (n + N))⁻¹ • (su3PlaqZ (β + u (n + N)) - su3PlaqZ β))
    Filter.atTop (nhds (su3CharCoeff 1 0 β / 3))
  rw [hlhs, su3CharCoeff_one_zero_div_three β]
  exact tendsto_const_nhds.mul houter

/-! ### Multi-Plaquette Planar Lattice Product Factorization -/

/-- Recursive `N`-plaquette `SU(3)` Weyl integral over `(Fin N → ℝ × ℝ)`. -/
noncomputable def su3WeylProdIntegral : (N : ℕ) → ((Fin N → ℝ × ℝ) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | n + 1, F =>
      su3WeylIntegral (fun θ₁ θ₂ =>
        su3WeylProdIntegral n (fun g => F (Fin.cons (θ₁, θ₂) g)))

theorem su3WeylProdIntegral_prod_fn (N : ℕ) (f : Fin N → ℝ → ℝ → ℂ)
    (hf : ∀ i : Fin N, Continuous (fun p : ℝ × ℝ => f i p.1 p.2)) :
    su3WeylProdIntegral N (fun θ => ∏ i : Fin N, f i (θ i).1 (θ i).2) =
      ∏ i : Fin N, su3WeylIntegral (f i) := by
  induction N with
  | zero =>
      simp [su3WeylProdIntegral]
  | succ n ih =>
      unfold su3WeylProdIntegral
      have ih' := ih (fun i => f i.succ) (fun i => hf i.succ)
      have heq :
          (fun θ₁ θ₂ : ℝ =>
              su3WeylProdIntegral n (fun g : Fin n → ℝ × ℝ => ∏ i : Fin (n + 1),
                f i (Fin.cons (α := fun _ => ℝ × ℝ) (θ₁, θ₂) g i).1
                    (Fin.cons (α := fun _ => ℝ × ℝ) (θ₁, θ₂) g i).2)) =
            fun θ₁ θ₂ : ℝ => f 0 θ₁ θ₂ * ∏ i : Fin n, su3WeylIntegral (f i.succ) := by
        ext θ₁ θ₂
        have hcons :
            (fun g : Fin n → ℝ × ℝ => ∏ i : Fin (n + 1),
                f i (Fin.cons (α := fun _ => ℝ × ℝ) (θ₁, θ₂) g i).1
                    (Fin.cons (α := fun _ => ℝ × ℝ) (θ₁, θ₂) g i).2) =
              fun g : Fin n → ℝ × ℝ => f 0 θ₁ θ₂ * ∏ i : Fin n, f i.succ (g i).1 (g i).2 := by
          ext g
          rw [Fin.prod_univ_succ]
          rfl
        have hconst : ∀ (m : ℕ) (c : ℂ) (G : (Fin m → ℝ × ℝ) → ℂ),
            su3WeylProdIntegral m (fun g => c * G g) = c * su3WeylProdIntegral m G := by
          intro m
          induction m with
          | zero =>
              intro c G
              simp [su3WeylProdIntegral]
          | succ m ihm =>
              intro c G
              unfold su3WeylProdIntegral
              have hfun :
                  (fun θ₁' θ₂' : ℝ =>
                      su3WeylProdIntegral m (fun g =>
                        c * G (Fin.cons (α := fun _ => ℝ × ℝ) (θ₁', θ₂') g))) =
                    fun θ₁' θ₂' : ℝ =>
                      c * su3WeylProdIntegral m (fun g =>
                        G (Fin.cons (α := fun _ => ℝ × ℝ) (θ₁', θ₂') g)) := by
                ext θ₁' θ₂'
                exact ihm c (fun g => G (Fin.cons (α := fun _ => ℝ × ℝ) (θ₁', θ₂') g))
              rw [hfun, su3WeylIntegral_const_mul]
        rw [hcons, hconst n (f 0 θ₁ θ₂) (fun g => ∏ i : Fin n, f i.succ (g i).1 (g i).2), ih']
      rw [heq]
      have hpull :
          su3WeylIntegral (fun θ₁ θ₂ => f 0 θ₁ θ₂ * ∏ i : Fin n, su3WeylIntegral (f i.succ)) =
            su3WeylIntegral (f 0) * ∏ i : Fin n, su3WeylIntegral (f i.succ) := by
        rw [show (fun θ₁ θ₂ : ℝ => f 0 θ₁ θ₂ * ∏ i : Fin n, su3WeylIntegral (f i.succ)) =
            fun θ₁ θ₂ : ℝ => (∏ i : Fin n, su3WeylIntegral (f i.succ)) * f 0 θ₁ θ₂ from by
              ext θ₁ θ₂; ring,
          su3WeylIntegral_const_mul, mul_comm]
      rw [hpull, Fin.prod_univ_succ]

theorem su3WeylProdIntegral_prod (N : ℕ) (f : ℝ → ℝ → ℂ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    su3WeylProdIntegral N (fun θ => ∏ i : Fin N, f (θ i).1 (θ i).2) =
      (su3WeylIntegral f) ^ N := by
  rw [su3WeylProdIntegral_prod_fn N (fun _ => f) (fun _ => hf)]
  simp

/-- Planar `R × T` rectangle Boltzmann partition function in axial-plaquette coordinates. -/
noncomputable def su3RectPartition (R T : ℕ) (β : ℝ) : ℝ :=
  (su3WeylProdIntegral (R * T) (fun θ =>
    ∏ i : Fin (R * T), Complex.exp ((β / 3 * su3CosTrace (θ i).1 (θ i).2 : ℝ) : ℂ))).re

/-- Planar Wilson loop expectation ratio over `A_loop` enclosed plaquettes inside `A_tot`. -/
noncomputable def su3PlanarLoopRatio (A_loop A_tot p q : ℕ) (β : ℝ) : ℝ :=
  (su3WeylProdIntegral A_tot (fun θ =>
    ∏ i : Fin A_tot,
      Complex.exp ((β / 3 * su3CosTrace (θ i).1 (θ i).2 : ℝ) : ℂ) *
        if i.1 < A_loop then star (su3Char p q (θ i).1 (θ i).2) / (irrepDim p q : ℂ)
        else 1)).re /
    su3PlaqZ β ^ A_tot

theorem su3RectPartition_eq_pow (R T : ℕ) (β : ℝ) :
    su3RectPartition R T β = su3PlaqZ β ^ (R * T) := by
  unfold su3RectPartition
  have hcont : Continuous (fun x : ℝ × ℝ =>
      Complex.exp ((β / 3 * su3CosTrace x.1 x.2 : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_su3CosTrace))
  rw [su3WeylProdIntegral_prod (R * T)
    (fun θ₁ θ₂ => Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)) hcont]
  have hw := su3Weyl_boltzmann_eq_barsCreutz 0 0 β
  simp only [su3Char_zero_zero, star_one, mul_one] at hw
  rw [hw, ← Complex.ofReal_pow, Complex.ofReal_re]
  rfl

theorem su3PlanarLoopRatio_eq_area_law {A_loop A_tot : ℕ} (hle : A_loop ≤ A_tot)
    (p q : ℕ) {β : ℝ} (hβ : 0 < β) :
    su3PlanarLoopRatio A_loop A_tot p q β = su3CharRatio p q β ^ A_loop ∧
      su3CharRatio p q β ^ A_loop =
        Real.exp (-su3StringTension p q β * (A_loop : ℝ)) := by
  let f : Fin A_tot → ℝ → ℝ → ℂ := fun i θ₁ θ₂ =>
    Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
      if i.1 < A_loop then star (su3Char p q θ₁ θ₂) / (irrepDim p q : ℂ) else 1
  have hcont : ∀ i : Fin A_tot, Continuous (fun x : ℝ × ℝ => f i x.1 x.2) := fun i => by
    dsimp [f]
    refine (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_su3CosTrace))).mul ?_
    by_cases hi : i.1 < A_loop
    · simp only [hi, ↓reduceIte]
      exact (Complex.continuous_conj.comp (continuous_su3Char p q)).div_const _
    · simp only [hi, ↓reduceIte]
      exact continuous_const
  have hfn : ∀ i : Fin A_tot,
      su3WeylIntegral (f i) =
        if i.1 < A_loop then ((su3CharCoeff p q β / (irrepDim p q : ℝ) : ℝ) : ℂ)
        else (su3PlaqZ β : ℂ) := by
    intro i
    dsimp [f]
    by_cases hi : i.1 < A_loop
    · simp only [hi, ↓reduceIte]
      have hp :
          su3WeylIntegral (fun θ₁ θ₂ =>
              Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
                ((starRingEnd ℂ) (su3Char p q θ₁ θ₂) / (irrepDim p q : ℂ))) =
            su3WeylIntegral (fun θ₁ θ₂ => ((irrepDim p q : ℂ))⁻¹ *
              (Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
                star (su3Char p q θ₁ θ₂))) := by
        congr 1
        ext θ₁ θ₂
        simp only [← Complex.star_def]
        ring
      rw [hp, su3WeylIntegral_const_mul, su3Weyl_boltzmann_eq_barsCreutz p q β]
      push_cast
      ring
    · simp only [hi, ↓reduceIte, mul_one]
      have hw := su3Weyl_boltzmann_eq_barsCreutz 0 0 β
      simp only [su3Char_zero_zero, star_one, mul_one] at hw
      exact hw
  have hprod_c :
      su3WeylProdIntegral A_tot (fun θ => ∏ i : Fin A_tot, f i (θ i).1 (θ i).2) =
        (((su3CharCoeff p q β / (irrepDim p q : ℝ)) ^ A_loop *
          su3PlaqZ β ^ (A_tot - A_loop) : ℝ) : ℂ) := by
    rw [su3WeylProdIntegral_prod_fn A_tot f hcont]
    have hprod_rewrite :
        (∏ i : Fin A_tot, su3WeylIntegral (f i)) =
          ∏ i : Fin A_tot,
            if i.1 < A_loop then ((su3CharCoeff p q β / (irrepDim p q : ℝ) : ℝ) : ℂ)
            else (su3PlaqZ β : ℂ) :=
      Finset.prod_congr rfl fun i _ => hfn i
    rw [hprod_rewrite, Finset.prod_ite]
    have hc1 : (Finset.univ.filter (fun i : Fin A_tot => i.1 < A_loop)).card = A_loop := by
      have hmap :
          (Finset.univ.filter (fun i : Fin A_tot => i.1 < A_loop)) =
            (Finset.range A_loop).attach.map
              ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hle⟩,
                fun a b hab => Subtype.ext (Fin.mk.inj hab)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi
          exact ⟨i.1, hi, Fin.eta i i.2⟩
        · rintro ⟨a, ha, rfl⟩
          exact ha
      rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hc2 : (Finset.univ.filter (fun i : Fin A_tot => ¬(i.1 < A_loop))).card =
        A_tot - A_loop := by
      have hpart := (Finset.univ : Finset (Fin A_tot)).card_filter_add_card_filter_not
        (fun i => i.1 < A_loop)
      rw [Finset.card_univ, Fintype.card_fin, hc1] at hpart
      omega
    rw [Finset.prod_const, hc1, Finset.prod_const, hc2]
    push_cast
    rfl
  have hz : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
  have hratio : su3PlanarLoopRatio A_loop A_tot p q β = su3CharRatio p q β ^ A_loop := by
    unfold su3PlanarLoopRatio
    change (su3WeylProdIntegral A_tot (fun θ => ∏ i : Fin A_tot, f i (θ i).1 (θ i).2)).re /
        su3PlaqZ β ^ A_tot = _
    rw [hprod_c, Complex.ofReal_re]
    have hsplit : su3PlaqZ β ^ A_tot = su3PlaqZ β ^ A_loop * su3PlaqZ β ^ (A_tot - A_loop) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hsplit]
    have hp2 : su3PlaqZ β ^ (A_tot - A_loop) ≠ 0 := pow_ne_zero _ hz
    unfold su3CharRatio
    rw [div_pow, div_pow, mul_pow]
    field_simp [hp2, (by exact_mod_cast (irrepDim_pos p q).ne' : (irrepDim p q : ℝ) ≠ 0),
      pow_ne_zero A_loop hz]
  refine ⟨hratio, ?_⟩
  unfold su3StringTension
  have hu : 0 < su3CharRatio p q β := su3CharRatio_pos (p := p) (q := q) hβ
  rw [neg_neg, show Real.log (su3CharRatio p q β) * (A_loop : ℝ) =
      (A_loop : ℝ) * Real.log (su3CharRatio p q β) by ring,
    ← Real.log_rpow hu, Real.exp_log (Real.rpow_pos_of_pos hu _), Real.rpow_natCast]

/-! ### Bundled Paper Theorem (`thm:su3-weyl-bessel`) -/

/-- Bundled `thm:su3-weyl-bessel` theorem. -/
theorem thm_su3_weyl_bessel {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) {β : ℝ} (hβ : 0 < β)
    (R T : ℕ) :
    su3WeylIntegral (fun θ₁ θ₂ =>
        Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂)) =
        (su3CharCoeff p q β : ℂ) ∧
      su3CharCoeff p q β = su3CharCoeff q p β ∧
      su3PlaqZ 0 = 1 ∧
      0 < su3CharCoeff p q β ∧
      0 < su3CharRatio p q β ∧
      su3CharRatio p q β < 1 ∧
      0 < su3StringTension p q β ∧
      HasDerivAt su3PlaqZ (su3CharCoeff 1 0 β / 3) β ∧
      su3RectPartition R T β = su3PlaqZ β ^ (R * T) :=
  ⟨su3Weyl_boltzmann_eq_barsCreutz p q β, su3CharCoeff_conj p q β, su3PlaqZ_zero,
    su3CharCoeff_pos hβ, su3CharRatio_pos hβ, su3CharRatio_lt_one hpq β,
    su3StringTension_pos hpq hβ, hasDerivAt_su3PlaqZ β, su3RectPartition_eq_pow R T β⟩

end

end BotgeAnalysisLean
