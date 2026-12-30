/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Cotlar–Stein Almost-Orthogonality Lemma and Lattice Summability

Establishes the finite and strong-limit forms of the Cotlar–Stein almost-orthogonality lemma
for bounded operators on a complex Hilbert space `H`, together with polynomial-decay summability
over the phase-space integer lattice `(Fin n → ℤ) × (Fin n → ℤ)`:

* `cotlar_stein_finset`: for any finite family `{T_i}_{i ∈ F}` of bounded operators on `H`
  with uniform Schur-type bounds `∑_{j ∈ F} √‖T_i^* T_j‖ ≤ M` and
  `∑_{j ∈ F} √‖T_i T_j^*‖ ≤ M`, we have `‖∑_{i ∈ F} T_i‖ ≤ M`.
* `cotlar_stein_strong`: uniform-bound strong limit of a sequence of bounded operators on a
  complex Hilbert space from strong convergence on a dense submodule.
* `boxNorm` and `summable_inv_one_add_boxNorm`: summability of
  `k ↦ (1 + boxNorm k) ^ (-(2 * n + 1))` on `(Fin n → ℤ) × (Fin n → ℤ)`.
-/

@[expose] public section

noncomputable section

open scoped Topology BigOperators
open Filter ContinuousLinearMap

namespace BotgeQuantum2Lean.Semiclassical

section CotlarStein

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Ordered (noncommutative) product of `f 0 * f 1 * ... * f (k - 1)` in any monoid. -/
private def finProd {R : Type*} [Monoid R] : ∀ {k : ℕ}, (Fin k → R) → R
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun r => f r.succ)

private lemma finProd_snoc {R : Type*} [Monoid R] :
    ∀ {k : ℕ} (f : Fin k → R) (x : R),
      finProd (Fin.snoc (α := fun _ => R) f x) = finProd f * x
  | 0, _, x => by
      change Fin.snoc (α := fun _ => R) _ x (Fin.last 0) * 1 = 1 * x
      rw [Fin.snoc_last, mul_one, one_mul]
  | k + 1, f, x => by
      change (Fin.snoc (α := fun _ => R) f x) 0 *
          finProd (fun r => Fin.snoc (α := fun _ => R) f x r.succ) =
        (f 0 * finProd (fun r => f r.succ)) * x
      have h0 : (Fin.snoc (α := fun _ => R) f x) (0 : Fin (k + 2)) = f 0 := by
        simp
      have ht : (fun r : Fin (k + 1) => Fin.snoc (α := fun _ => R) f x r.succ) =
          Fin.snoc (α := fun _ => R) (fun r : Fin k => f r.succ) x := by
        funext r
        refine Fin.lastCases ?_ ?_ r
        · simp [Fin.snoc_last]
        · intro r'
          rw [show (r'.castSucc : Fin (k + 1)).succ = (r'.succ).castSucc from rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [h0, ht, finProd_snoc (fun r => f r.succ) x, mul_assoc]

private lemma norm_finProd_le_succ {R : Type*} [NormedRing R] :
    ∀ (d : ℕ) (f : Fin (d + 1) → R), ‖finProd f‖ ≤ ∏ r : Fin (d + 1), ‖f r‖
  | 0, f => by simp [finProd]
  | d + 1, f => by
      rw [finProd, Fin.prod_univ_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_finProd_le_succ d fun r => f r.succ) (norm_nonneg _))

/-- C*-algebra power identity for bounded Hilbert-space operators:
`‖S‖ ^ (2 * 2^k) = ‖(S.adjoint ∘L S) ^ (2^k)‖`. -/
private lemma norm_pow_two_pow_eq_adjoint_comp (S : H →L[ℂ] H) :
    ∀ k : ℕ, ‖S‖ ^ (2 * 2 ^ k) = ‖(S.adjoint ∘L S) ^ (2 ^ k)‖
  | 0 => by
      simp only [pow_zero, mul_one, pow_one]
      have h := CStarRing.norm_star_mul_self (x := S)
      have hmul : star S * S = S.adjoint ∘L S := rfl
      rw [hmul] at h
      simpa [sq] using h.symm
  | k + 1 => by
      have ih := norm_pow_two_pow_eq_adjoint_comp S k
      set A : H →L[ℂ] H := (S.adjoint ∘L S) ^ (2 ^ k)
      have hA_sa : IsSelfAdjoint A := by
        have hbase : IsSelfAdjoint (S.adjoint ∘L S) := by
          change (S.adjoint ∘L S).adjoint = S.adjoint ∘L S
          rw [adjoint_comp, adjoint_adjoint]
        exact hbase.pow (2 ^ k)
      have hsq : ‖A‖ ^ 2 = ‖A * A‖ := by
        have h := CStarRing.norm_star_mul_self (x := A)
        rw [show star A = A from hA_sa] at h
        simpa [sq] using h.symm
      have hpow : A * A = (S.adjoint ∘L S) ^ (2 ^ (k + 1)) := by
        dsimp only [A]; rw [← pow_add, pow_succ, mul_two]
      calc ‖S‖ ^ (2 * 2 ^ (k + 1))
          = (‖S‖ ^ (2 * 2 ^ k)) ^ 2 := by rw [← pow_mul]; congr 1; ring
        _ = ‖A‖ ^ 2 := by rw [ih]
        _ = ‖A * A‖ := hsq
        _ = ‖(S.adjoint ∘L S) ^ (2 ^ (k + 1))‖ := by rw [hpow]

/-- Expansion of `(∑ i ∈ F, A i) ^ m` as a sum of ordered products over `Fin m → ι`. -/
private lemma finset_sum_pow_eq_sum_pi {R ι : Type*} [Ring R]
    (F : Finset ι) (A : ι → R) :
    ∀ m : ℕ, (∑ i ∈ F, A i) ^ m =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin m => F), finProd (fun r => A (f r))
  | 0 => by simp [finProd]
  | m + 1 => by
      rw [pow_succ, finset_sum_pow_eq_sum_pi F A m, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine (Finset.sum_bij (s := Fintype.piFinset (fun _ : Fin m => F) ×ˢ F)
          (t := Fintype.piFinset (fun _ : Fin (m + 1) => F))
          (f := fun p : (Fin m → ι) × ι => finProd (fun r => A (p.1 r)) * A p.2)
          (g := fun g : Fin (m + 1) → ι => finProd (fun r => A (g r)))
          (fun (p : (Fin m → ι) × ι) _ => Fin.snoc (α := fun _ => ι) p.1 p.2)
          ?_ ?_ ?_ ?_)
      · intro p hp
        simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
        intro r
        refine Fin.lastCases ?_ ?_ r
        · simpa using hp.2
        · intro r'; simpa using hp.1 r'
      · intro p₁ _ p₂ _ h
        refine Prod.ext ?_ (by simpa using congrFun h (Fin.last m))
        funext r; simpa using congrFun h r.castSucc
      · intro g hg
        refine ⟨(fun r => g r.castSucc, g (Fin.last m)), ?_, ?_⟩
        · simp only [Finset.mem_product, Fintype.mem_piFinset] at hg ⊢
          exact ⟨fun r => hg r.castSucc, hg (Fin.last m)⟩
        · funext r; refine Fin.lastCases ?_ ?_ r <;> simp
      · intro p _
        have hcomp : (fun r : Fin (m + 1) => A (Fin.snoc (α := fun _ => ι) p.1 p.2 r)) =
            Fin.snoc (α := fun _ => R) (fun r : Fin m => A (p.1 r)) (A p.2) := by
          funext r; refine Fin.lastCases (by simp) (fun r' => by simp) r
        rw [hcomp, finProd_snoc]

/-- Reassociation of `finProd (fun r => a r * b r)` for `k = d + 1`. -/
private lemma finProd_mul_shift {R : Type*} [Monoid R] :
    ∀ (d : ℕ) (a b : Fin (d + 1) → R),
      finProd (fun r => a r * b r) =
        a 0 * finProd (fun r : Fin d => b r.castSucc * a r.succ) * b (Fin.last d)
  | 0, a, b => by simp [finProd]
  | d + 1, a, b => by
      have ih := finProd_mul_shift d (fun r => a r.succ) (fun r => b r.succ)
      change (a 0 * b 0) * finProd (fun r : Fin (d + 1) => a r.succ * b r.succ) =
        a 0 * ((b 0 * a 1) * finProd (fun r : Fin d =>
          b r.succ.castSucc * a r.succ.succ)) * b (Fin.last (d + 1))
      rw [ih]
      simp only [Fin.succ_zero_eq_one, Fin.succ_last, mul_assoc]; rfl

/-- Alternating product bound for Cotlar–Stein. -/
private lemma alternating_prod_norm_le {ι : Type*} (T : ι → (H →L[ℂ] H))
    {d : ℕ} (p q : Fin (d + 1) → ι) (M : ℝ) (hM : 0 ≤ M)
    (hdiag : ∀ i, ‖T i‖ ≤ M) :
    ‖finProd (fun r : Fin (d + 1) => (T (p r)).adjoint ∘L T (q r))‖ ≤
      (∏ r : Fin (d + 1), Real.sqrt ‖(T (p r)).adjoint ∘L T (q r)‖) *
      (M * ∏ r : Fin d, Real.sqrt ‖T (q r.castSucc) ∘L (T (p r.succ)).adjoint‖) := by
  have h1 : ‖finProd (fun r : Fin (d + 1) => (T (p r)).adjoint ∘L T (q r))‖ ≤
      ∏ r : Fin (d + 1), ‖(T (p r)).adjoint ∘L T (q r)‖ := norm_finProd_le_succ d _
  have h2 : ‖finProd (fun r : Fin (d + 1) => (T (p r)).adjoint ∘L T (q r))‖ ≤
      M ^ 2 * ∏ r : Fin d, ‖T (q r.castSucc) ∘L (T (p r.succ)).adjoint‖ := by
    cases d with
    | zero =>
        simp only [finProd, Finset.univ_eq_empty, Finset.prod_empty, mul_one, mul_one]
        calc ‖(T (p 0)).adjoint * T (q 0)‖
            ≤ ‖(T (p 0)).adjoint‖ * ‖T (q 0)‖ := norm_mul_le _ _
          _ ≤ M * M := by
              rw [adjoint.norm_map]; exact mul_le_mul (hdiag _) (hdiag _) (norm_nonneg _) hM
          _ = M ^ 2 := (sq M).symm
    | succ d' =>
        have hre := finProd_mul_shift (d' + 1) (fun r => (T (p r)).adjoint) (fun r => T (q r))
        change ‖finProd (fun r => (T (p r)).adjoint * T (q r))‖ ≤ _
        rw [hre]
        calc ‖(T (p 0)).adjoint *
                finProd (fun r : Fin (d' + 1) => T (q r.castSucc) * (T (p r.succ)).adjoint) *
                T (q (Fin.last (d' + 1)))‖
            ≤ ‖(T (p 0)).adjoint‖ *
                ‖finProd (fun r : Fin (d' + 1) => T (q r.castSucc) * (T (p r.succ)).adjoint)‖ *
                ‖T (q (Fin.last (d' + 1)))‖ :=
              (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ M * (∏ r : Fin (d' + 1), ‖T (q r.castSucc) * (T (p r.succ)).adjoint‖) * M := by
              refine mul_le_mul (mul_le_mul ?_ (norm_finProd_le_succ d' _) (norm_nonneg _) hM)
                (hdiag _) (norm_nonneg _)
                (mul_nonneg hM (Finset.prod_nonneg fun _ _ => norm_nonneg _))
              rw [adjoint.norm_map]; exact hdiag _
          _ = M ^ 2 * ∏ r : Fin (d' + 1), ‖T (q r.castSucc) ∘L (T (p r.succ)).adjoint‖ := by
              change M * (∏ r : Fin (d' + 1), ‖T (q r.castSucc) ∘L (T (p r.succ)).adjoint‖) * M = _
              ring
  have hsq : ‖finProd (fun r : Fin (d + 1) => (T (p r)).adjoint ∘L T (q r))‖ ^ 2 ≤
      ((∏ r : Fin (d + 1), Real.sqrt ‖(T (p r)).adjoint ∘L T (q r)‖) *
       (M * ∏ r : Fin d, Real.sqrt ‖T (q r.castSucc) ∘L (T (p r.succ)).adjoint‖)) ^ 2 := by
    have hrhs : ((∏ r : Fin (d + 1), Real.sqrt ‖(T (p r)).adjoint ∘L T (q r)‖) *
        (M * ∏ r : Fin d, Real.sqrt ‖T (q r.castSucc) ∘L (T (p r.succ)).adjoint‖)) ^ 2 =
        (∏ r : Fin (d + 1), ‖(T (p r)).adjoint ∘L T (q r)‖) *
        (M ^ 2 * ∏ r : Fin d, ‖T (q r.castSucc) ∘L (T (p r.succ)).adjoint‖) := by
      rw [mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
      congr 1
      · exact Finset.prod_congr rfl fun _ _ => Real.sq_sqrt (norm_nonneg _)
      · congr 1
        exact Finset.prod_congr rfl fun _ _ => Real.sq_sqrt (norm_nonneg _)
    rw [hrhs, sq]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hnn : 0 ≤ (∏ r : Fin (d + 1), Real.sqrt ‖(T (p r)).adjoint ∘L T (q r)‖) *
      (M * ∏ r : Fin d, Real.sqrt ‖T (q r.castSucc) ∘L (T (p r.succ)).adjoint‖) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
      (mul_nonneg hM (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
  nlinarith [norm_nonneg (finProd (fun r : Fin (d + 1) => (T (p r)).adjoint ∘L T (q r)))]

/-- **Finite Cotlar–Stein almost-orthogonality lemma**:
if a finite family `{T_i}_{i ∈ F}` of bounded operators on a complex Hilbert space `H`
satisfies `∑_{j ∈ F} √‖T_i^* T_j‖ ≤ M` and `∑_{j ∈ F} √‖T_i T_j^*‖ ≤ M` for all `i ∈ F`,
then `‖∑_{i ∈ F} T_i‖ ≤ M`. -/
theorem cotlar_stein_finset {ι : Type*} (T : ι → (H →L[ℂ] H)) (F : Finset ι) {M : ℝ}
    (hM : 0 ≤ M)
    (h1 : ∀ i ∈ F, ∑ j ∈ F, Real.sqrt ‖(T i).adjoint ∘L T j‖ ≤ M)
    (h2 : ∀ i ∈ F, ∑ j ∈ F, Real.sqrt ‖T i ∘L (T j).adjoint‖ ≤ M) :
    ‖∑ i ∈ F, T i‖ ≤ M := by
  classical
  by_cases hF : F = ∅
  · subst hF; simpa using hM
  set S : H →L[ℂ] H := ∑ i ∈ F, T i
  have hdiag : ∀ i ∈ F, ‖T i‖ ≤ M := fun i hi => by
    have hsingle : Real.sqrt ‖(T i).adjoint ∘L T i‖ ≤ M :=
      (Finset.single_le_sum (f := fun j => Real.sqrt ‖(T i).adjoint ∘L T j‖)
        (fun j _ => Real.sqrt_nonneg _) hi).trans (h1 i hi)
    have hcs : Real.sqrt ‖(T i).adjoint ∘L T i‖ = ‖T i‖ := by
      have h := CStarRing.norm_star_mul_self (x := T i)
      have hmul : star (T i) * T i = (T i).adjoint ∘L T i := rfl
      rw [hmul] at h
      rw [h, ← sq, Real.sqrt_sq (norm_nonneg _)]
    linarith
  let K : Bool → ι → ι → ℝ
    | false, i, j => Real.sqrt ‖(T i).adjoint ∘L T j‖
    | true, i, j => Real.sqrt ‖T i ∘L (T j).adjoint‖
  have hK_nn : ∀ b i j, 0 ≤ K b i j := fun b i j => by cases b <;> exact Real.sqrt_nonneg _
  have hK_sum : ∀ b i, i ∈ F → ∑ j ∈ F, K b i j ≤ M := fun b i hi => by
    cases b
    · exact h1 i hi
    · exact h2 i hi
  have hchain_le : ∀ (d : ℕ) (i₀ : ι), i₀ ∈ F →
      ∑ w ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
        (if (w 0).1 = i₀ then
          (∏ r : Fin (d + 1), K false (w r).1 (w r).2) *
          (∏ r : Fin d, K true (w r.castSucc).2 (w r.succ).1)
        else 0) ≤ M ^ (2 * (d + 1) - 1) := by
    intro d
    induction d with
    | zero =>
        intro i₀ hi₀
        have hprod1 : ∀ w : Fin 1 → ι × ι,
            ∏ r : Fin 1, K false (w r).1 (w r).2 = K false (w 0).1 (w 0).2 := fun w =>
          Fin.prod_univ_one _
        simp_rw [hprod1]
        simp only [Nat.zero_add, mul_one, show 2 - 1 = 1 by rfl, pow_one,
          Finset.univ_eq_empty, Finset.prod_empty]
        calc ∑ w ∈ Fintype.piFinset (fun _ : Fin 1 => F ×ˢ F),
              (if (w 0).1 = i₀ then K false (w 0).1 (w 0).2 else 0)
            = ∑ p ∈ F ×ˢ F, (if p.1 = i₀ then K false p.1 p.2 else 0) := by
              refine Finset.sum_bij (fun w _ => w 0) ?_ ?_ ?_ ?_
              · intro w hw; exact Fintype.mem_piFinset.mp hw 0
              · intro w₁ _ w₂ _ h; funext r; fin_cases r; exact h
              · intro p hp; exact ⟨fun _ => p, Fintype.mem_piFinset.mpr fun _ => hp, rfl⟩
              · intro _ _; rfl
          _ = ∑ j ∈ F, K false i₀ j := by
              rw [Finset.sum_product]
              simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
              rw [Finset.sum_eq_single i₀ (fun i _ hne => by simp [hne])
                (fun h => absurd hi₀ h)]
              simp
          _ ≤ M := hK_sum false i₀ hi₀
    | succ d ih =>
        intro i₀ hi₀
        have hcons : ∀ (p : ι × ι) (w' : Fin (d + 1) → ι × ι),
            (if (Fin.cons (α := fun _ => ι × ι) p w' 0).1 = i₀ then
              (∏ r : Fin (d + 2), K false (Fin.cons (α := fun _ => ι × ι) p w' r).1
                (Fin.cons (α := fun _ => ι × ι) p w' r).2) *
              (∏ r : Fin (d + 1),
                K true (Fin.cons (α := fun _ => ι × ι) p w' r.castSucc).2
                  (Fin.cons (α := fun _ => ι × ι) p w' r.succ).1)
            else 0) =
            (if p.1 = i₀ then K false p.1 p.2 * (K true p.2 (w' 0).1 *
              ((∏ r : Fin (d + 1), K false (w' r).1 (w' r).2) *
               (∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1)))
            else 0) := by
          intro p w'
          simp only [Fin.cons_zero]
          split_ifs
          · have hp1 := Fin.prod_univ_succ (fun r : Fin (d + 2) =>
                K false (Fin.cons (α := fun _ => ι × ι) p w' r).1
                  (Fin.cons (α := fun _ => ι × ι) p w' r).2)
            have hp2 := Fin.prod_univ_succ (fun r : Fin (d + 1) =>
                K true (Fin.cons (α := fun _ => ι × ι) p w' r.castSucc).2
                  (Fin.cons (α := fun _ => ι × ι) p w' r.succ).1)
            rw [hp1, hp2]
            simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
            rw [show (1 : Fin (d + 2)) = Fin.succ 0 from rfl, Fin.cons_succ]
            have htail : (∏ r : Fin d,
                K true (Fin.cons (α := fun _ => ι × ι) p w' r.succ.castSucc).2
                  (w' r.succ).1) =
                ∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1 :=
              Finset.prod_congr rfl fun r _ => by
                rw [show r.succ.castSucc = r.castSucc.succ from rfl, Fin.cons_succ]
            rw [htail]; ring
          · rfl
        have hbij : ∑ w ∈ Fintype.piFinset (fun _ : Fin (d + 2) => F ×ˢ F),
            (if (w 0).1 = i₀ then
              (∏ r : Fin (d + 2), K false (w r).1 (w r).2) *
              (∏ r : Fin (d + 1), K true (w r.castSucc).2 (w r.succ).1)
            else 0) =
          ∑ p ∈ F ×ˢ F, ∑ w' ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
            (if p.1 = i₀ then K false p.1 p.2 * (K true p.2 (w' 0).1 *
              ((∏ r : Fin (d + 1), K false (w' r).1 (w' r).2) *
               (∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1)))
            else 0) := by
          rw [← Finset.sum_product']
          refine (Finset.sum_bij (fun (pw : (ι × ι) × (Fin (d + 1) → ι × ι)) _ =>
              Fin.cons pw.1 pw.2) ?_ ?_ ?_ ?_).symm
          · intro pw hpw
            simp only [Finset.mem_product, Fintype.mem_piFinset] at hpw ⊢
            intro r; refine Fin.cases hpw.1 (fun r' => hpw.2 r') r
          · intro pw₁ _ pw₂ _ h
            refine Prod.ext (by simpa using congrFun h 0) ?_
            funext r; simpa using congrFun h r.succ
          · intro w hw
            refine ⟨(w 0, fun r => w r.succ), ?_, ?_⟩
            · simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
              exact ⟨hw 0, fun r => hw r.succ⟩
            · funext r; refine Fin.cases (by simp) (fun r' => by simp) r
          · intro pw _; exact (hcons pw.1 pw.2).symm
        rw [hbij, Finset.sum_product]
        have heq_i₀ : ∑ i ∈ F, ∑ j ∈ F,
            ∑ w' ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
              (if i = i₀ then K false i j * (K true j (w' 0).1 *
                ((∏ r : Fin (d + 1), K false (w' r).1 (w' r).2) *
                 (∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1)))
              else 0) =
            ∑ j ∈ F, K false i₀ j *
              ∑ w' ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
                K true j (w' 0).1 *
                  ((∏ r : Fin (d + 1), K false (w' r).1 (w' r).2) *
                   (∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1)) := by
          rw [Finset.sum_eq_single i₀ (fun i _ hne => by simp [hne]) (fun h => absurd hi₀ h)]
          refine Finset.sum_congr rfl fun j _ => by simp only [↓reduceIte, ← Finset.mul_sum]
        rw [heq_i₀]
        have hinner_le : ∀ j ∈ F,
            ∑ w' ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
              K true j (w' 0).1 *
                ((∏ r : Fin (d + 1), K false (w' r).1 (w' r).2) *
                 (∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1)) ≤
            M ^ (2 * (d + 1)) := fun j hj => by
          have hfiber : ∀ w' ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
              K true j (w' 0).1 *
                ((∏ r : Fin (d + 1), K false (w' r).1 (w' r).2) *
                 (∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1)) =
              ∑ i₁ ∈ F, (if (w' 0).1 = i₁ then
                K true j i₁ *
                  ((∏ r : Fin (d + 1), K false (w' r).1 (w' r).2) *
                   (∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1))
                else 0) := fun w' hw' => by
            have h0m : (w' 0).1 ∈ F := (Finset.mem_product.mp (Fintype.mem_piFinset.mp hw' 0)).1
            rw [Finset.sum_eq_single (w' 0).1 (fun i₁ _ hne => by simp [hne.symm])
              (fun h => absurd h0m h)]
            simp
          rw [Finset.sum_congr rfl hfiber, Finset.sum_comm]
          calc ∑ i₁ ∈ F, ∑ w' ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
                (if (w' 0).1 = i₁ then K true j i₁ *
                  ((∏ r : Fin (d + 1), K false (w' r).1 (w' r).2) *
                   (∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1))
                else 0)
              = ∑ i₁ ∈ F, K true j i₁ *
                  ∑ w' ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
                    (if (w' 0).1 = i₁ then
                      (∏ r : Fin (d + 1), K false (w' r).1 (w' r).2) *
                      (∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1)
                    else 0) := Finset.sum_congr rfl fun i₁ _ => by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun w' _ => by split_ifs <;> ring
            _ ≤ ∑ i₁ ∈ F, K true j i₁ * M ^ (2 * (d + 1) - 1) :=
                Finset.sum_le_sum fun i₁ hi₁ =>
                  mul_le_mul_of_nonneg_left (ih i₁ hi₁) (hK_nn true j i₁)
            _ = (∑ i₁ ∈ F, K true j i₁) * M ^ (2 * (d + 1) - 1) := (Finset.sum_mul _ _ _).symm
            _ ≤ M * M ^ (2 * (d + 1) - 1) :=
                mul_le_mul_of_nonneg_right (hK_sum true j hj) (pow_nonneg hM _)
            _ = M ^ (2 * (d + 1)) := by
                conv_rhs => rw [show 2 * (d + 1) = (2 * (d + 1) - 1) + 1 by omega, pow_succ']
        calc ∑ j ∈ F, K false i₀ j *
              ∑ w' ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
                K true j (w' 0).1 *
                  ((∏ r : Fin (d + 1), K false (w' r).1 (w' r).2) *
                   (∏ r : Fin d, K true (w' r.castSucc).2 (w' r.succ).1))
            ≤ ∑ j ∈ F, K false i₀ j * M ^ (2 * (d + 1)) :=
              Finset.sum_le_sum fun j hj =>
                mul_le_mul_of_nonneg_left (hinner_le j hj) (hK_nn false i₀ j)
          _ = (∑ j ∈ F, K false i₀ j) * M ^ (2 * (d + 1)) := (Finset.sum_mul _ _ _).symm
          _ ≤ M * M ^ (2 * (d + 1)) :=
              mul_le_mul_of_nonneg_right (hK_sum false i₀ hi₀) (pow_nonneg hM _)
          _ = M ^ (2 * (d + 2) - 1) := by
              rw [show 2 * (d + 2) - 1 = 2 * (d + 1) + 1 by omega, pow_succ']
  have hpow_le : ∀ k : ℕ, ‖S‖ ^ (2 * 2 ^ k) ≤ (F.card : ℝ) * M ^ (2 * 2 ^ k) := fun k => by
    have hm_pos : 0 < 2 ^ k := pow_pos (by norm_num) k
    have haux_pow : ∀ (d : ℕ) (hdm : 2 ^ k = d + 1),
        ‖(S.adjoint ∘L S) ^ (d + 1)‖ ≤ (F.card : ℝ) * M ^ (2 * (d + 1)) := fun d _ => by
      have hSS : S.adjoint ∘L S = ∑ p ∈ F ×ˢ F, (T p.1).adjoint ∘L T p.2 := by
        dsimp only [S]
        have hsum_adj : (∑ i ∈ F, T i).adjoint = ∑ i ∈ F, (T i).adjoint :=
          map_sum (adjoint (𝕜 := ℂ) (E := H) (F := H)) T F
        rw [hsum_adj]
        change (∑ i ∈ F, (T i).adjoint) * (∑ j ∈ F, T j) = _
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_product F F (fun p => (T p.1).adjoint ∘L T p.2)).symm
      rw [hSS, finset_sum_pow_eq_sum_pi (F ×ˢ F) (fun p => (T p.1).adjoint ∘L T p.2) (d + 1)]
      have hbound1 : ‖∑ w ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
            finProd (fun r => (T (w r).1).adjoint ∘L T (w r).2)‖ ≤
          M * ∑ w ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
            (∏ r : Fin (d + 1), K false (w r).1 (w r).2) *
            (∏ r : Fin d, K true (w r.castSucc).2 (w r.succ).1) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w hw => ?_
        have halt := alternating_prod_norm_le
          (fun i => if i ∈ F then T i else 0) (fun r => (w r).1) (fun r => (w r).2) M hM
          (fun i => by by_cases hi : i ∈ F <;> simp [hi, hdiag, hM])
        have hL : finProd (fun r : Fin (d + 1) =>
            (if (w r).1 ∈ F then T (w r).1 else 0).adjoint ∘L
            (if (w r).2 ∈ F then T (w r).2 else 0)) =
            finProd (fun r : Fin (d + 1) => (T (w r).1).adjoint ∘L T (w r).2) := by
          congr 1; funext r
          have hmem := Finset.mem_product.mp (Fintype.mem_piFinset.mp hw r)
          simp [hmem.1, hmem.2]
        have hR1 : (∏ r : Fin (d + 1), Real.sqrt ‖(if (w r).1 ∈ F then T (w r).1 else 0).adjoint ∘L
            (if (w r).2 ∈ F then T (w r).2 else 0)‖) =
            ∏ r : Fin (d + 1), K false (w r).1 (w r).2 :=
          Finset.prod_congr rfl fun r _ => by
            have hmem := Finset.mem_product.mp (Fintype.mem_piFinset.mp hw r)
            simp [K, hmem.1, hmem.2]
        have hR2 : (∏ r : Fin d,
            Real.sqrt ‖(if (w r.castSucc).2 ∈ F then T (w r.castSucc).2 else 0) ∘L
              (if (w r.succ).1 ∈ F then T (w r.succ).1 else 0).adjoint‖) =
            ∏ r : Fin d, K true (w r.castSucc).2 (w r.succ).1 :=
          Finset.prod_congr rfl fun r _ => by
            have hm1 := Finset.mem_product.mp (Fintype.mem_piFinset.mp hw r.castSucc)
            have hm2 := Finset.mem_product.mp (Fintype.mem_piFinset.mp hw r.succ)
            simp [K, hm1.2, hm2.1]
        rw [hL, hR1, hR2] at halt
        linarith [halt]
      have hsum_le : ∑ w ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
          (∏ r : Fin (d + 1), K false (w r).1 (w r).2) *
          (∏ r : Fin d, K true (w r.castSucc).2 (w r.succ).1) ≤
          (F.card : ℝ) * M ^ (2 * (d + 1) - 1) := by
        have hpart : ∀ w ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
            (∏ r : Fin (d + 1), K false (w r).1 (w r).2) *
            (∏ r : Fin d, K true (w r.castSucc).2 (w r.succ).1) =
            ∑ i₀ ∈ F, (if (w 0).1 = i₀ then
              (∏ r : Fin (d + 1), K false (w r).1 (w r).2) *
              (∏ r : Fin d, K true (w r.castSucc).2 (w r.succ).1)
            else 0) := fun w hw => by
          have h0m : (w 0).1 ∈ F := (Finset.mem_product.mp (Fintype.mem_piFinset.mp hw 0)).1
          rw [Finset.sum_eq_single (w 0).1 (fun i₀ _ hne => by simp [hne.symm])
            (fun h => absurd h0m h)]
          simp
        rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
        calc ∑ i₀ ∈ F, ∑ w ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
              (if (w 0).1 = i₀ then
                (∏ r : Fin (d + 1), K false (w r).1 (w r).2) *
                (∏ r : Fin d, K true (w r.castSucc).2 (w r.succ).1)
              else 0)
            ≤ ∑ _i₀ ∈ F, M ^ (2 * (d + 1) - 1) :=
              Finset.sum_le_sum fun i₀ hi₀ => hchain_le d i₀ hi₀
          _ = (F.card : ℝ) * M ^ (2 * (d + 1) - 1) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc ‖∑ w ∈ Fintype.piFinset (fun _ : Fin (d + 1) => F ×ˢ F),
            finProd (fun r => (T (w r).1).adjoint ∘L T (w r).2)‖
          ≤ M * ((F.card : ℝ) * M ^ (2 * (d + 1) - 1)) :=
            hbound1.trans (mul_le_mul_of_nonneg_left hsum_le hM)
        _ = (F.card : ℝ) * M ^ (2 * (d + 1)) := by
            have hMpow : M * M ^ (2 * (d + 1) - 1) = M ^ (2 * (d + 1)) := by
              conv_rhs => rw [show 2 * (d + 1) = (2 * (d + 1) - 1) + 1 by omega, pow_succ']
            rw [show M * ((F.card : ℝ) * M ^ (2 * (d + 1) - 1)) =
              (F.card : ℝ) * (M * M ^ (2 * (d + 1) - 1)) by ring, hMpow]
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    rw [norm_pow_two_pow_eq_adjoint_comp S k, hd]
    exact haux_pow d hd
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF))
  have hroot : ∀ k : ℕ, ‖S‖ ≤ ((F.card : ℝ) ^ (1 / (2 * 2 ^ k : ℝ))) * M := fun k => by
    have he : (0 : ℝ) < (2 * 2 ^ k : ℝ) := by positivity
    have hpow' : ‖S‖ ^ (2 * 2 ^ k : ℝ) ≤ (F.card : ℝ) * M ^ (2 * 2 ^ k : ℝ) := by
      have h := hpow_le k
      have he_eq : ((2 * 2 ^ k : ℕ) : ℝ) = (2 * (2 : ℝ) ^ k) := by push_cast; rfl
      rw [← he_eq, Real.rpow_natCast, Real.rpow_natCast]
      exact h
    calc ‖S‖ = (‖S‖ ^ (2 * 2 ^ k : ℝ)) ^ (1 / (2 * 2 ^ k : ℝ)) := by
          rw [← Real.rpow_mul (norm_nonneg S), mul_one_div_cancel he.ne', Real.rpow_one]
      _ ≤ ((F.card : ℝ) * M ^ (2 * 2 ^ k : ℝ)) ^ (1 / (2 * 2 ^ k : ℝ)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg S) _) hpow' (by positivity)
      _ = (F.card : ℝ) ^ (1 / (2 * 2 ^ k : ℝ)) * M := by
          rw [Real.mul_rpow hcard_pos.le (Real.rpow_nonneg hM _),
            ← Real.rpow_mul hM, mul_one_div_cancel he.ne', Real.rpow_one]
  have hlim : Tendsto (fun k : ℕ => ((F.card : ℝ) ^ (1 / (2 * 2 ^ k : ℝ))) * M) atTop (𝓝 M) := by
    have hexp0 : Tendsto (fun k : ℕ => 1 / (2 * (2 : ℝ) ^ k)) atTop (𝓝 0) := by
      have ht : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k) * (1 / 2)) atTop (𝓝 (0 * (1 / 2))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
      rw [zero_mul] at ht
      exact ht.congr fun k => by simp [one_div, inv_pow, mul_comm]
    have h1 : Tendsto (fun k : ℕ => (F.card : ℝ) ^ (1 / (2 * (2 : ℝ) ^ k))) atTop (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ => (F.card : ℝ) ^ t) 0 :=
        continuousAt_const.rpow continuousAt_id (Or.inl hcard_pos.ne')
      have hcomp := hc.tendsto.comp hexp0
      rw [Real.rpow_zero] at hcomp
      exact hcomp
    have hmul : Tendsto (fun k : ℕ => (F.card : ℝ) ^ (1 / (2 * (2 : ℝ) ^ k)) * M) atTop (𝓝 M) := by
      simpa using h1.mul_const M
    exact hmul
  exact ge_of_tendsto hlim (Eventually.of_forall hroot)

/-- Strong limit of a uniformly bounded sequence of bounded linear operators converging
strongly on a dense submodule of a complete normed space. -/
theorem cotlar_stein_strong (S : ℕ → (H →L[ℂ] H)) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ R : ℕ, ‖S R‖ ≤ M)
    (D : Submodule ℂ H) (hD : D.topologicalClosure = ⊤)
    (hconv : ∀ ψ ∈ D, ∃ y : H, Tendsto (fun R : ℕ => S R ψ) atTop (𝓝 y)) :
    ∃ L : H →L[ℂ] H, ‖L‖ ≤ M ∧
      ∀ ψ : H, Tendsto (fun R : ℕ => S R ψ) atTop (𝓝 (L ψ)) := by
  have hcauchy : ∀ ψ : H, CauchySeq (fun R : ℕ => S R ψ) := fun ψ => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hden : 0 < 3 * (M + 1) := by positivity
    have hmem : ψ ∈ D.topologicalClosure := by rw [hD]; trivial
    obtain ⟨φ, hφD, hφdist⟩ := Metric.mem_closure_iff.mp hmem (ε / (3 * (M + 1))) (div_pos hε hden)
    obtain ⟨y, hy⟩ := hconv φ hφD
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm k hk => ?_⟩
    have h1 : ‖S m (ψ - φ)‖ ≤ M * ‖ψ - φ‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hbd m) (norm_nonneg _))
    have h2 : ‖S k (ψ - φ)‖ ≤ M * ‖ψ - φ‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hbd k) (norm_nonneg _))
    have h3 : ‖S m φ - S k φ‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN m hm k hk
    have hMφ : M * ‖ψ - φ‖ < ε / 3 := by
      rw [dist_eq_norm] at hφdist
      calc M * ‖ψ - φ‖ ≤ (M + 1) * ‖ψ - φ‖ := by nlinarith [norm_nonneg (ψ - φ)]
        _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hφdist (by positivity)
        _ = ε / 3 := by field_simp
    rw [dist_eq_norm, show S m ψ - S k ψ =
        S m (ψ - φ) + (S m φ - S k φ) - S k (ψ - φ) by simp [map_sub]]
    calc ‖S m (ψ - φ) + (S m φ - S k φ) - S k (ψ - φ)‖
        ≤ ‖S m (ψ - φ) + (S m φ - S k φ)‖ + ‖S k (ψ - φ)‖ := norm_sub_le _ _
      _ ≤ (‖S m (ψ - φ)‖ + ‖S m φ - S k φ‖) + ‖S k (ψ - φ)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  let Lfun : H → H := fun ψ => (cauchySeq_tendsto_of_complete (hcauchy ψ)).choose
  have hL_tend : ∀ ψ : H, Tendsto (fun R : ℕ => S R ψ) atTop (𝓝 (Lfun ψ)) := fun ψ =>
    (cauchySeq_tendsto_of_complete (hcauchy ψ)).choose_spec
  let Llin : H →ₗ[ℂ] H :=
    { toFun := Lfun
      map_add' := fun x y => tendsto_nhds_unique (hL_tend (x + y))
        (by simpa [map_add] using (hL_tend x).add (hL_tend y))
      map_smul' := fun c x => tendsto_nhds_unique (hL_tend (c • x))
        (by simpa [map_smul] using (hL_tend x).const_smul c) }
  have hL_bd : ∀ ψ : H, ‖Llin ψ‖ ≤ M * ‖ψ‖ := fun ψ =>
    le_of_tendsto ((hL_tend ψ).norm)
      (Eventually.of_forall fun R =>
        (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hbd R) (norm_nonneg _)))
  refine ⟨Llin.mkContinuous M hL_bd,
    LinearMap.mkContinuous_norm_le Llin hM hL_bd, hL_tend⟩

end CotlarStein

/-! ### Phase-space integer lattice `ℤ^{2n}` box norm and summability -/

section LatticeSummability

/-- `ℓ^∞` box norm on the phase-space integer lattice `(Fin n → ℤ) × (Fin n → ℤ)`. -/
def boxNorm {n : ℕ} (k : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
  (((Finset.univ : Finset (Fin n ⊕ Fin n)).sup fun l =>
    (Sum.elim k.1 k.2 l).natAbs : ℕ) : ℝ)

theorem boxNorm_nonneg {n : ℕ} (k : (Fin n → ℤ) × (Fin n → ℤ)) : 0 ≤ boxNorm k := by
  unfold boxNorm; exact Nat.cast_nonneg _

theorem natAbs_le_boxNorm {n : ℕ} (k : (Fin n → ℤ) × (Fin n → ℤ)) (l : Fin n ⊕ Fin n) :
    ((Sum.elim k.1 k.2 l).natAbs : ℝ) ≤ boxNorm k := by
  unfold boxNorm
  exact Nat.cast_le.mpr (Finset.le_sup (f := fun l => (Sum.elim k.1 k.2 l).natAbs)
    (Finset.mem_univ l))

theorem boxNorm_neg {n : ℕ} (k : (Fin n → ℤ) × (Fin n → ℤ)) : boxNorm (-k) = boxNorm k := by
  unfold boxNorm
  exact congrArg (fun m : ℕ => (m : ℝ)) (Finset.sup_congr rfl fun l _ => by cases l <;> simp)

/-- Summability of `k ↦ (1 + boxNorm k) ^ (-(2 * n + 1 : ℝ))` over `ℤ^n × ℤ^n`. -/
theorem summable_inv_one_add_boxNorm (n : ℕ) :
    Summable (fun k : (Fin n → ℤ) × (Fin n → ℤ) =>
      (1 + boxNorm k) ^ (-(2 * n + 1 : ℝ))) := by
  by_cases hn : n = 0
  · subst hn; exact Summable.of_finite
  set s : ℝ := 1 + 1 / (2 * n : ℝ)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs1 : 1 < s := by
    dsimp only [s]; linarith [show (0 : ℝ) < 1 / (2 * n : ℝ) by positivity]
  let g : ℤ → ℝ := fun m => (1 + (m.natAbs : ℝ)) ^ (-s)
  have hg_nn : ∀ m, 0 ≤ g m := fun m => Real.rpow_nonneg (by positivity) _
  have h1D : Summable g := by
    have hnat : Summable (fun m : ℕ => (1 + (m : ℝ)) ^ (-s)) := by
      have hp : Summable (fun m : ℕ => ((m : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs1
      refine Summable.of_nonneg_of_le (fun m => Real.rpow_nonneg (by positivity) _) (fun m => ?_)
        ((summable_nat_add_iff 1).mpr hp)
      rw [Real.rpow_neg (by positivity)]; push_cast; simp [add_comm]
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · simpa [g] using hnat
    · simpa [g, Int.natAbs_neg] using hnat
  have hprod : Summable (fun v : Fin n ⊕ Fin n → ℤ => ∏ l : Fin n ⊕ Fin n, g (v l)) := by
    have hsum_eq : ∀ (F : Finset (Fin n ⊕ Fin n → ℤ)),
        ∑ v ∈ F, ∏ l, g (v l) ≤ (∑' m : ℤ, g m) ^ (Fintype.card (Fin n ⊕ Fin n)) := fun F => by
      let B : Finset ℤ := F.biUnion fun v => Finset.univ.image v
      have hsub : F ⊆ Fintype.piFinset (fun _ : Fin n ⊕ Fin n => B) := fun v hv =>
        Fintype.mem_piFinset.mpr fun l => Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem v
          (Finset.mem_univ l)⟩
      calc ∑ v ∈ F, ∏ l, g (v l)
          ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin n ⊕ Fin n => B), ∏ l, g (v l) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => hg_nn _
        _ = ∏ _l : Fin n ⊕ Fin n, ∑ m ∈ B, g m := by
            rw [Finset.prod_sum]
            refine Finset.sum_bij (fun v _ l _ => v l) ?_ ?_ ?_ ?_
            · intro v hv
              exact Finset.mem_pi.mpr fun l _ => (Fintype.mem_piFinset.mp hv) l
            · intro v₁ _ v₂ _ h
              funext l; exact congrFun (congrFun h l) (Finset.mem_univ l)
            · intro p hp
              refine ⟨fun l => p l (Finset.mem_univ l),
                Fintype.mem_piFinset.mpr fun l => Finset.mem_pi.mp hp l (Finset.mem_univ l), ?_⟩
              funext l _; rfl
            · intro v _
              rw [← Finset.prod_attach (Finset.univ : Finset (Fin n ⊕ Fin n)) (fun l => g (v l))]
        _ = (∑ m ∈ B, g m) ^ (Fintype.card (Fin n ⊕ Fin n)) := by simp
        _ ≤ (∑' m : ℤ, g m) ^ (Fintype.card (Fin n ⊕ Fin n)) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hg_nn _)
              (h1D.sum_le_tsum B fun _ _ => hg_nn _) _
    exact summable_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => hg_nn _) hsum_eq
  let e : (Fin n → ℤ) × (Fin n → ℤ) ≃ (Fin n ⊕ Fin n → ℤ) :=
    { toFun := fun k => Sum.elim k.1 k.2
      invFun := fun v => (fun j => v (Sum.inl j), fun j => v (Sum.inr j))
      left_inv := fun k => by ext j <;> rfl
      right_inv := fun v => by funext l; cases l <;> rfl }
  refine Summable.of_nonneg_of_le
    (fun k => Real.rpow_nonneg (by linarith [boxNorm_nonneg k]) _)
    (fun k => ?_) (hprod.comp_injective e.injective)
  dsimp only [Function.comp_apply, e]
  have hle_each : ∀ l : Fin n ⊕ Fin n,
      (1 + boxNorm k) ^ (-s) ≤ g (Sum.elim k.1 k.2 l) := fun l =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [natAbs_le_boxNorm k l]) (by linarith)
  calc (1 + boxNorm k) ^ (-(2 * n + 1 : ℝ))
      = ∏ _l : Fin n ⊕ Fin n, (1 + boxNorm k) ^ (-s) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [boxNorm_nonneg k])]
        congr 1; dsimp only [s]; push_cast
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        field_simp [hn_ne]; ring
    _ ≤ ∏ l : Fin n ⊕ Fin n, g (Sum.elim k.1 k.2 l) := by
        refine Finset.induction_on (Finset.univ : Finset (Fin n ⊕ Fin n)) (by simp) ?_
        intro a s ha ih
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle_each a) ih
          (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by linarith [boxNorm_nonneg k]) _)
          (Real.rpow_nonneg (by positivity) _)

end LatticeSummability

end BotgeQuantum2Lean.Semiclassical
