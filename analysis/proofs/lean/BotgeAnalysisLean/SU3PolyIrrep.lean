/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Convolution
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Cofactor Polynomial Extension of `SU(3)` Irreps to `Mat₃(ℂ)`

Extends every explicit unitary irrep `(p, q)` (`irrepSpace p q` from `SU3TensorIrrep`) to a
multiplicative polynomial representation `polyIrrepMat p q : Mat₃(ℂ) → Mat_{d_{p,q}}(ℂ)` valid on
all 3×3 complex matrices (including singular matrices), using the covariant transpose of the
adjugate matrix:

1. `polyTensorMat p q M`, `polyTensorAction p q M`, and `contractMap_comm_polyTensorAction`.
2. Invariance of `irrepSpace p q`, yielding `polyIrrepMat p q M` agreeing with `su3IrrepMat p q U`
   on `SU(3)`.
3. Exact diagonal character `Tr(polyIrrepMat p q (diagonal x)) = gtChar p q (x 0) (x 1) (x 2)`
   and Hermitian spectral corollary `polyIrrepMat_trace_of_isHermitian`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter Matrix Topology
open scoped Matrix

/-! ### Part 1: Cofactor Polynomial Extension on `TensorSpace` and `irrepSpace` -/

/-- Polynomial matrix extension of `tensorActionMat p q` to all `M : Matrix (Fin 3) (Fin 3) ℂ`
via the covariant transpose of the adjugate matrix. -/
def polyTensorMat (p q : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) (x y : TensorIdx p q) : ℂ :=
  (∏ a : Fin p, M (x.1 a) (y.1 a)) * (∏ b : Fin q, M.adjugate (y.2 b) (x.2 b))

private theorem su3_adjugate_eq_conjTranspose (U : SU3) : U.mat.adjugate = U.matᴴ := by
  have h1 : U.mat.adjugate * U.mat = 1 := by
    rw [Matrix.adjugate_mul, U.det_eq_one, one_smul]
  have hmul : U.mat * U.matᴴ = 1 :=
    (mul_eq_one_comm (a := U.matᴴ) (b := U.mat)).mp U.conjTranspose_mul_self
  calc U.mat.adjugate = U.mat.adjugate * (U.mat * U.matᴴ) := by rw [hmul, mul_one]
    _ = (U.mat.adjugate * U.mat) * U.matᴴ := by rw [Matrix.mul_assoc]
    _ = U.matᴴ := by rw [h1, one_mul]

private theorem polyTensorMat_su3 (p q : ℕ) (U : SU3) (x y : TensorIdx p q) :
    polyTensorMat p q U.mat x y = tensorActionMat p q U x y := by
  unfold polyTensorMat tensorActionMat
  rw [su3_adjugate_eq_conjTranspose U]
  rfl

private theorem polyTensorMat_one (p q : ℕ) (x y : TensorIdx p q) :
    polyTensorMat p q 1 x y = if x = y then 1 else 0 := by
  have h := polyTensorMat_su3 p q 1 x y
  have hm : ∀ (n : ℕ) (a b : Fin n → Fin 3),
      (∏ i : Fin n, (1 : SU3).mat (a i) (b i)) = if a = b then 1 else 0 := fun n a b => by
    by_cases hab : a = b
    · simp [hab, SU3.mat_one]
    · simp only [hab, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i : Fin n, a i ≠ b i := by
        by_contra hn; apply hab; funext i; by_contra hne; exact hn ⟨i, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [SU3.mat_one, hi])
  have h1 : tensorActionMat p q 1 x y = if x = y then 1 else 0 := by
    unfold tensorActionMat
    rw [hm p x.1 y.1]
    have hq : (∏ b : Fin q, star ((1 : SU3).mat (x.2 b) (y.2 b))) =
        if x.2 = y.2 then 1 else 0 := by
      have hst : (∏ b : Fin q, star ((1 : SU3).mat (x.2 b) (y.2 b))) =
          star (∏ b : Fin q, (1 : SU3).mat (x.2 b) (y.2 b)) :=
        (map_prod (starRingEnd ℂ) (fun b : Fin q => (1 : SU3).mat (x.2 b) (y.2 b))
          Finset.univ).symm
      rw [hst, hm q x.2 y.2]; split_ifs <;> simp
    rw [hq]
    by_cases h1' : x.1 = y.1 <;> by_cases h2' : x.2 = y.2 <;>
      simp [h1', h2', Prod.ext_iff]
  simpa [SU3.mat_one] using h.trans h1

private theorem polyTensorMat_mul (p q : ℕ) (M N : Matrix (Fin 3) (Fin 3) ℂ) (x z : TensorIdx p q) :
    polyTensorMat p q (M * N) x z =
      ∑ y : TensorIdx p q, polyTensorMat p q M x y * polyTensorMat p q N y z := by
  unfold polyTensorMat
  have hp : (∏ a : Fin p, (M * N) (x.1 a) (z.1 a)) =
      ∑ σ' : Fin p → Fin 3,
        (∏ a : Fin p, M (x.1 a) (σ' a)) * (∏ a : Fin p, N (σ' a) (z.1 a)) := by
    simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  have hq : (∏ b : Fin q, (M * N).adjugate (z.2 b) (x.2 b)) =
      ∑ τ' : Fin q → Fin 3,
        (∏ b : Fin q, M.adjugate (τ' b) (x.2 b)) * (∏ b : Fin q, N.adjugate (z.2 b) (τ' b)) := by
    have hadj : ∀ b : Fin q, (M * N).adjugate (z.2 b) (x.2 b) =
        ∑ k : Fin 3, M.adjugate k (x.2 b) * N.adjugate (z.2 b) k := fun b => by
      rw [Matrix.adjugate_mul_distrib, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp_rw [hadj, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [hp, hq, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => by ring

/-- Polynomial linear action of `M : Matrix (Fin 3) (Fin 3) ℂ` on `TensorSpace p q`. -/
def polyTensorAction (p q : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    TensorSpace p q →ₗ[ℂ] TensorSpace p q where
  toFun T := WithLp.toLp 2 fun x => ∑ y : TensorIdx p q, polyTensorMat p q M x y * T.ofLp y
  map_add' T₁ T₂ := by ext x; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    ext x; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring

theorem polyTensorAction_apply (p q : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (T : TensorSpace p q) (x : TensorIdx p q) :
    (polyTensorAction p q M T).ofLp x =
      ∑ y : TensorIdx p q, polyTensorMat p q M x y * T.ofLp y := rfl

theorem polyTensorAction_su3 (p q : ℕ) (U : SU3) :
    polyTensorAction p q U.mat = tensorAction p q U := by
  ext T x; simp only [polyTensorAction_apply, tensorAction_apply, polyTensorMat_su3]

theorem polyTensorAction_one (p q : ℕ) : polyTensorAction p q 1 = LinearMap.id := by
  ext T x
  simp only [polyTensorAction_apply, polyTensorMat_one, LinearMap.id_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

theorem polyTensorAction_mul (p q : ℕ) (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    polyTensorAction p q (M * N) = (polyTensorAction p q M).comp (polyTensorAction p q N) := by
  ext T x
  simp only [LinearMap.comp_apply, polyTensorAction_apply, polyTensorMat_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

theorem polyTensorAction_mem_symTensor {p q : ℕ} (M : Matrix (Fin 3) (Fin 3) ℂ)
    {T : TensorSpace p q} (hT : T ∈ SymTensor p q) :
    polyTensorAction p q M T ∈ SymTensor p q := by
  intro π ρ σ τ
  simp only [polyTensorAction_apply]
  let e : TensorIdx p q ≃ TensorIdx p q :=
    ⟨fun y => (y.1 ∘ π, y.2 ∘ ρ), fun y => (y.1 ∘ π.symm, y.2 ∘ ρ.symm),
      fun y => by ext a <;> simp, fun y => by ext b <;> simp⟩
  refine (Equiv.sum_comp e fun y => polyTensorMat p q M (σ ∘ π, τ ∘ ρ) y * T.ofLp y).symm.trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  have hmat : polyTensorMat p q M (σ ∘ π, τ ∘ ρ) (e y) = polyTensorMat p q M (σ, τ) y := by
    unfold polyTensorMat; dsimp [e]
    congr 1
    · exact Fintype.prod_equiv π (fun a => M (σ (π a)) (y.1 (π a)))
        (fun a => M (σ a) (y.1 a)) fun _ => rfl
    · exact Fintype.prod_equiv ρ (fun b => M.adjugate (y.2 (ρ b)) (τ (ρ b)))
        (fun b => M.adjugate (y.2 b) (τ b)) fun _ => rfl
  dsimp [e] at hmat ⊢
  rw [hmat, hT π ρ y.1 y.2]

/-- Polynomial action restricted to `SymTensor p q`. -/
def polySymAction (p q : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    SymTensor p q →ₗ[ℂ] SymTensor p q where
  toFun T := ⟨polyTensorAction p q M T.1, polyTensorAction_mem_symTensor M T.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem contractMap_comm_polyTensorAction (p q : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (T : TensorSpace (p + 1) (q + 1)) :
    contractMap p q (polyTensorAction (p + 1) (q + 1) M T) =
      M.det • polyTensorAction p q M (contractMap p q T) := by
  ext ⟨σ, τ⟩
  simp only [contractMap_apply, polyTensorAction_apply, PiLp.smul_apply, smul_eq_mul]
  have hsplit : ∀ k : Fin 3,
      (∑ y : TensorIdx (p + 1) (q + 1),
        polyTensorMat (p + 1) (q + 1) M (Fin.cons k σ, Fin.cons k τ) y * T.ofLp y) =
      ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, ∑ y : TensorIdx p q,
        (M k k₁ * M.adjugate k₂ k) *
          (polyTensorMat p q M (σ, τ) y * T.ofLp (Fin.cons k₁ y.1, Fin.cons k₂ y.2)) := by
    intro k
    let e : (Fin 3 × Fin 3) × TensorIdx p q ≃ TensorIdx (p + 1) (q + 1) :=
      ⟨fun z => (Fin.cons z.1.1 z.2.1, Fin.cons z.1.2 z.2.2),
       fun y => ((y.1 0, y.2 0), (fun a => y.1 a.succ, fun b => y.2 b.succ)),
       fun ⟨⟨k₁, k₂⟩, ⟨σ', τ'⟩⟩ => by ext <;> simp,
       fun ⟨σ', τ'⟩ => by ext i <;> exact Fin.cases rfl (fun _ => rfl) i⟩
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
      Finset.sum_congr rfl fun y _ => ?_
    unfold polyTensorMat; dsimp [e]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have hcomm2 : (∑ k₁ : Fin 3, ∑ k : Fin 3, ∑ k₂ : Fin 3, ∑ y : TensorIdx p q,
      (M k k₁ * M.adjugate k₂ k) *
        (polyTensorMat p q M (σ, τ) y * T.ofLp (Fin.cons k₁ y.1, Fin.cons k₂ y.2))) =
      ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, ∑ y : TensorIdx p q,
        (∑ k : Fin 3, M.adjugate k₂ k * M k k₁) *
          (polyTensorMat p q M (σ, τ) y * T.ofLp (Fin.cons k₁ y.1, Fin.cons k₂ y.2)) := by
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hcomm2]
  have hadj : ∀ k₁ k₂ : Fin 3,
      (∑ k : Fin 3, M.adjugate k₂ k * M k k₁) = if k₁ = k₂ then M.det else 0 := fun k₁ k₂ => by
    have h := congrFun (congrFun (Matrix.adjugate_mul M) k₂) k₁
    simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using h
  simp_rw [hadj]
  have hdiag : (∑ k₁ : Fin 3, ∑ k₂ : Fin 3, ∑ y : TensorIdx p q,
      (if k₁ = k₂ then M.det else 0) *
        (polyTensorMat p q M (σ, τ) y * T.ofLp (Fin.cons k₁ y.1, Fin.cons k₂ y.2))) =
      M.det * ∑ k₁ : Fin 3, ∑ y : TensorIdx p q,
        polyTensorMat p q M (σ, τ) y * T.ofLp (Fin.cons k₁ y.1, Fin.cons k₁ y.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_eq_single k₁]
    · simp [Finset.mul_sum]
    · intro k₂ _ hk; simp [hk.symm]
    · intro hk; exact absurd (Finset.mem_univ k₁) hk
  rw [hdiag, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]

theorem symContract_comm_poly (p q : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (T : SymTensor (p + 1) (q + 1)) :
    symContract p q (polySymAction (p + 1) (q + 1) M T) =
      M.det • polySymAction p q M (symContract p q T) :=
  Subtype.ext (contractMap_comm_polyTensorAction p q M T.1)

theorem polyTensorAction_mem_irrepSpace {p q : ℕ} (M : Matrix (Fin 3) (Fin 3) ℂ)
    {T : TensorSpace p q} (hT : T ∈ irrepSpace p q) :
    polyTensorAction p q M T ∈ irrepSpace p q := by
  cases p with
  | zero => exact polyTensorAction_mem_symTensor M hT
  | succ p' =>
    cases q with
    | zero => exact polyTensorAction_mem_symTensor M hT
    | succ q' =>
      rcases Submodule.mem_map.mp hT with ⟨S, hS, rfl⟩
      refine Submodule.mem_map.mpr ⟨polySymAction (p' + 1) (q' + 1) M S, ?_, rfl⟩
      rw [LinearMap.mem_ker, symContract_comm_poly, LinearMap.mem_ker.mp hS, map_zero, smul_zero]

/-- Polynomial action on `irrepSpace p q` for any `M : Matrix (Fin 3) (Fin 3) ℂ`. -/
def polyIrrepAction (p q : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    irrepSpace p q →ₗ[ℂ] irrepSpace p q where
  toFun T := ⟨polyTensorAction p q M T.1, polyTensorAction_mem_irrepSpace M T.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Matrix realization of `polyIrrepAction p q M` in the orthonormal basis `irrepONB p q`. -/
noncomputable def polyIrrepMat (p q : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ :=
  LinearMap.toMatrix (irrepONB p q).toBasis (irrepONB p q).toBasis (polyIrrepAction p q M)

theorem polyIrrepMat_one (p q : ℕ) : polyIrrepMat p q 1 = 1 := by
  have hid : polyIrrepAction p q 1 = LinearMap.id := by
    ext T x; simp [polyIrrepAction, polyTensorAction_one]
  rw [polyIrrepMat, hid]
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.id_apply, (irrepONB p q).toBasis.repr_self]
  simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]

theorem polyIrrepMat_mul (p q : ℕ) (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    polyIrrepMat p q (M * N) = polyIrrepMat p q M * polyIrrepMat p q N := by
  rw [polyIrrepMat, polyIrrepMat, polyIrrepMat, ← LinearMap.toMatrix_comp]
  congr 1; ext T x
  simp [polyIrrepAction, polyTensorAction_mul]

theorem polyIrrepMat_su3 (p q : ℕ) (U : SU3) :
    polyIrrepMat p q U.mat = su3IrrepMat p q U := by
  rw [polyIrrepMat, su3IrrepMat]
  congr 1; ext T x
  simp [polyIrrepAction, irrepAction_coe, polyTensorAction_su3]

/-! ### Part 2: Trace of `polyIrrepMat p q (diagonal x)` Equals `gtChar p q` -/

private theorem eventually_sub_ne_zero (w : ℂ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, w - ((c / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
  by_cases hw : w = 0
  · refine Filter.Eventually.of_forall fun n => ?_
    rw [hw, zero_sub, neg_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hlim : Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with n hn heq
    have hweq : w = ((c / ((n : ℝ) + 1) : ℝ) : ℂ) := sub_eq_zero.mp heq
    have hnorm : ‖w‖ = c / ((n : ℝ) + 1) := by
      rw [hweq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

private theorem gtChar_succ_recurrence (p q : ℕ) (z₁ z₂ z₃ : ℂ) :
    gtChar (p + 1) 0 z₁ z₂ z₃ * gtChar 0 (q + 1) z₁ z₂ z₃ -
        z₁ * z₂ * z₃ * gtChar p 0 z₁ z₂ z₃ * gtChar 0 q z₁ z₂ z₃ =
      gtChar (p + 1) (q + 1) z₁ z₂ z₃ := by
  have hne : ∀ x y z : ℂ, altPolyRing 2 1 0 x y z ≠ 0 →
      gtChar (p + 1) 0 x y z * gtChar 0 (q + 1) x y z -
          x * y * z * gtChar p 0 x y z * gtChar 0 q x y z =
        gtChar (p + 1) (q + 1) x y z := by
    intro x y z hD
    have hmul : (gtChar (p + 1) 0 x y z * gtChar 0 (q + 1) x y z -
          x * y * z * gtChar p 0 x y z * gtChar 0 q x y z) * altPolyRing 2 1 0 x y z ^ 2 =
        gtChar (p + 1) (q + 1) x y z * altPolyRing 2 1 0 x y z ^ 2 := by
      have h1 := gtChar_mul_altPolyRing (p + 1) 0 x y z
      have h2 := gtChar_mul_altPolyRing 0 (q + 1) x y z
      have h3 := gtChar_mul_altPolyRing p 0 x y z
      have h4 := gtChar_mul_altPolyRing 0 q x y z
      have h5 := gtChar_mul_altPolyRing (p + 1) (q + 1) x y z
      have hstep : (gtChar (p + 1) 0 x y z * gtChar 0 (q + 1) x y z -
            x * y * z * gtChar p 0 x y z * gtChar 0 q x y z) * altPolyRing 2 1 0 x y z ^ 2 =
          altPolyRing (p + 3) 1 0 x y z * altPolyRing (q + 3) (q + 2) 0 x y z -
            x * y * z * (altPolyRing (p + 2) 1 0 x y z * altPolyRing (q + 2) (q + 1) 0 x y z) := by
        calc _ = (gtChar (p + 1) 0 x y z * altPolyRing 2 1 0 x y z) *
                (gtChar 0 (q + 1) x y z * altPolyRing 2 1 0 x y z) -
              x * y * z * ((gtChar p 0 x y z * altPolyRing 2 1 0 x y z) *
                (gtChar 0 q x y z * altPolyRing 2 1 0 x y z)) := by ring
          _ = _ := by
            rw [h1, h2, h3, h4]
            simp only [Nat.add_zero, Nat.zero_add, show p + 1 + 2 = p + 3 by omega,
              show q + 1 + 2 = q + 3 by omega, show q + 1 + 1 = q + 2 by omega]
      rw [hstep]
      have hrh : gtChar (p + 1) (q + 1) x y z * altPolyRing 2 1 0 x y z ^ 2 =
          altPolyRing (p + q + 4) (q + 2) 0 x y z * altPolyRing 2 1 0 x y z := by
        calc _ = (gtChar (p + 1) (q + 1) x y z * altPolyRing 2 1 0 x y z) *
              altPolyRing 2 1 0 x y z := by ring
          _ = _ := by
            rw [h5, show p + 1 + (q + 1) + 2 = p + q + 4 by omega,
              show q + 1 + 1 = q + 2 by omega]
      rw [hrh]
      unfold altPolyRing
      simp only [pow_zero, mul_one,
        show p + 3 = (p + 2) + 1 by omega, show q + 3 = (q + 1) + 2 by omega,
        show q + 2 = (q + 1) + 1 by omega,
        show p + q + 4 = (p + 2) + (q + 1) + 1 by omega, pow_add, pow_succ]
      ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hD) hmul
  have hcont_gt : ∀ a b : ℕ, Continuous (fun z : ℂ × ℂ × ℂ => gtChar a b z.1 z.2.1 z.2.2) := by
    intro a b; unfold gtChar
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_fst.pow k).mul ((continuous_fst.comp continuous_snd).pow (i + j - k))).mul
      ((continuous_snd.comp continuous_snd).pow (a + 2 * b - i - j))
  let L : ℂ × ℂ × ℂ → ℂ := fun z =>
    gtChar (p + 1) 0 z.1 z.2.1 z.2.2 * gtChar 0 (q + 1) z.1 z.2.1 z.2.2 -
      z.1 * z.2.1 * z.2.2 * gtChar p 0 z.1 z.2.1 z.2.2 * gtChar 0 q z.1 z.2.1 z.2.2
  let R : ℂ × ℂ × ℂ → ℂ := fun z => gtChar (p + 1) (q + 1) z.1 z.2.1 z.2.2
  have hcontL : Continuous L :=
    ((hcont_gt (p + 1) 0).mul (hcont_gt 0 (q + 1))).sub
      ((((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
        (continuous_snd.comp continuous_snd)).mul (hcont_gt p 0)).mul (hcont_gt 0 q))
  have hcontR : Continuous R := hcont_gt (p + 1) (q + 1)
  let seq : ℕ → ℂ × ℂ × ℂ := fun n =>
    let ε : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    (z₁ + ε, z₂ + 2 * ε, z₃ + 3 * ε)
  have hε_lim : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hseq_lim : Tendsto seq atTop (nhds (z₁, z₂, z₃)) := by
    refine Tendsto.prodMk_nhds (by simpa using hε_lim.const_add z₁)
      (Tendsto.prodMk_nhds (by simpa using (hε_lim.const_mul 2).const_add z₂)
        (by simpa using (hε_lim.const_mul 3).const_add z₃))
  have hev : ∀ᶠ n : ℕ in atTop, L (seq n) = R (seq n) := by
    filter_upwards [eventually_sub_ne_zero (z₁ - z₂) 1 one_pos,
      eventually_sub_ne_zero (z₁ - z₃) 2 (by norm_num),
      eventually_sub_ne_zero (z₂ - z₃) 1 one_pos] with n h12 h13 h23
    refine hne _ _ _ ?_
    have hD : altPolyRing 2 1 0 (seq n).1 (seq n).2.1 (seq n).2.2 =
        ((z₁ - z₂) - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) *
          ((z₁ - z₃) - ((2 / ((n : ℝ) + 1) : ℝ) : ℂ)) *
          ((z₂ - z₃) - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by
      dsimp [seq]; unfold altPolyRing; push_cast; ring
    rw [hD]
    exact mul_ne_zero (mul_ne_zero h12 h13) h23
  have hLlim : Tendsto (fun n => L (seq n)) atTop (nhds (L (z₁, z₂, z₃))) :=
    (hcontL.tendsto _).comp hseq_lim
  have hRlim : Tendsto (fun n => R (seq n)) atTop (nhds (R (z₁, z₂, z₃))) :=
    (hcontR.tendsto _).comp hseq_lim
  exact tendsto_nhds_unique hLlim (hRlim.congr' (hev.mono fun _ h => h.symm))

private theorem gtChar_poly_eq_sum_comp3_left (p : ℕ) (x : Fin 3 → ℂ) :
    ∑ c : Comp3 p, x 0 ^ (c.1 0) * x 1 ^ (c.1 1) * x 2 ^ (c.1 2) =
      gtChar p 0 (x 0) (x 1) (x 2) := by
  unfold gtChar
  simp only [Nat.add_zero, Nat.mul_zero, Finset.Icc_self, Finset.sum_singleton]
  rw [Fintype.sum_equiv (comp3EquivSigma p) _
    (fun s => x 0 ^ s.1.1 * x 1 ^ s.2.1 * x 2 ^ (p - s.1.1 - s.2.1))
    (fun c => by dsimp [comp3EquivSigma]; have := c.2; congr 2; omega), Fintype.sum_sigma]
  have hswap : (∑ a ∈ Finset.Icc 0 p, ∑ c ∈ Finset.Icc 0 a,
      x 0 ^ c * x 1 ^ (a - c) * x 2 ^ (p - a)) =
      ∑ c ∈ Finset.Icc 0 p, ∑ a ∈ Finset.Icc c p,
        x 0 ^ c * x 1 ^ (a - c) * x 2 ^ (p - a) := by
    rw [Finset.sum_comm']
    intro a c; simp only [Finset.mem_Icc]; omega
  simp only [Nat.sub_zero]
  rw [hswap]
  refine Finset.sum_bij (fun (a : Fin (p + 1)) _ => a.1)
    (fun a _ => Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp a.2⟩)
    (fun _ _ _ _ h => Fin.ext h)
    (fun c hc => ⟨⟨c, Nat.lt_succ_of_le (Finset.mem_Icc.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
    (fun c _ => ?_)
  refine Finset.sum_bij (fun (b : Fin (p + 1 - c.1)) _ => c.1 + b.1)
    (fun b _ => Finset.mem_Icc.mpr ⟨by omega, by have := b.2; omega⟩)
    (fun _ _ _ _ h => Fin.ext (by omega))
    (fun a ha => ⟨⟨a - c.1, by have := (Finset.mem_Icc.mp ha).2; have := c.2; omega⟩,
      Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp ha).1; omega⟩)
    (fun b _ => by rw [Nat.add_sub_cancel_left, Nat.sub_sub])

private theorem gtChar_poly_eq_sum_comp3_right (q : ℕ) (x : Fin 3 → ℂ) :
    ∑ d : Comp3 q, (x 1 * x 2) ^ (d.1 0) * (x 0 * x 2) ^ (d.1 1) * (x 0 * x 1) ^ (d.1 2) =
      gtChar 0 q (x 0) (x 1) (x 2) := by
  unfold gtChar
  simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]
  have hrew : ∀ d : Comp3 q,
      (x 1 * x 2) ^ (d.1 0) * (x 0 * x 2) ^ (d.1 1) * (x 0 * x 1) ^ (d.1 2) =
        x 0 ^ (q - d.1 0) * x 1 ^ (q + d.1 2 - (q - d.1 0)) * x 2 ^ (q - d.1 2) := fun d => by
    have hd := d.2
    have h0 : d.1 1 + d.1 2 = q - d.1 0 := by omega
    have h1 : d.1 0 + d.1 2 = q + d.1 2 - (q - d.1 0) := by omega
    have h2 : d.1 0 + d.1 1 = q - d.1 2 := by omega
    rw [mul_pow, mul_pow, mul_pow, ← h0, ← h2]
    have h1' : d.1 0 + d.1 2 = q + d.1 2 - (d.1 1 + d.1 2) := by omega
    rw [← h1', pow_add, pow_add, pow_add]
    ring
  simp_rw [hrew]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun (d : Comp3 q) _ => (⟨d.1 2, q - d.1 0⟩ : Σ _ : ℕ, ℕ))
    (fun d _ => by
      have hd := d.2
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨Nat.zero_le _, by omega⟩, ⟨by omega, by omega⟩⟩)
    (fun d₁ _ d₂ _ h => by
      have h2 : d₁.1 2 = d₂.1 2 := congrArg Sigma.fst h
      have h0 : q - d₁.1 0 = q - d₂.1 0 := congrArg Sigma.snd h
      have hd1 := d₁.2; have hd2 := d₂.2
      apply Subtype.ext; funext k
      fin_cases k
      · dsimp; omega
      · dsimp; omega
      · exact h2)
    (fun ⟨b, c⟩ hbc => by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hbc
      refine ⟨⟨![q - c, c - b, b], by simp; omega⟩, Finset.mem_univ _, ?_⟩
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (by dsimp; omega))
    (fun d _ => by dsimp; congr 2; omega)

private theorem adjugate_diagonal_fin3 (x : Fin 3 → ℂ) :
    (Matrix.diagonal x).adjugate =
      Matrix.diagonal ![x 1 * x 2, x 0 * x 2, x 0 * x 1] := by
  ext i j
  rw [Matrix.adjugate_apply, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply]

private theorem polySymAction_diagonal_on_basis (p q : ℕ) (x : Fin 3 → ℂ)
    (cd : Comp3 p × Comp3 q) :
    let y : Fin 3 → ℂ := ![x 1 * x 2, x 0 * x 2, x 0 * x 1]
    polySymAction p q (Matrix.diagonal x) (symBasis p q cd) =
      ((x 0 ^ cd.1.1 0 * x 1 ^ cd.1.1 1 * x 2 ^ cd.1.1 2) *
        (y 0 ^ cd.2.1 0 * y 1 ^ cd.2.1 1 * y 2 ^ cd.2.1 2)) • symBasis p q cd := by
  intro y
  rw [symBasis_apply]
  apply Subtype.ext; ext idx
  change (polyTensorAction p q (Matrix.diagonal x) (symBasisVec cd.1 cd.2).1).ofLp idx = _
  simp only [polyTensorAction_apply, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul]
  have hmat : ∀ idy : TensorIdx p q,
      polyTensorMat p q (Matrix.diagonal x) idx idy =
        if idx = idy then (∏ a : Fin p, x (idx.1 a)) * (∏ b : Fin q, y (idx.2 b)) else 0 := by
    intro idy; unfold polyTensorMat
    rw [adjugate_diagonal_fin3 x]
    by_cases hxy : idx = idy
    · simp only [hxy, ↓reduceIte, Matrix.diagonal_apply_eq, y]
    · simp only [hxy, ↓reduceIte]
      have hne : idx.1 ≠ idy.1 ∨ idx.2 ≠ idy.2 := by
        by_contra hb; rw [not_or, not_not, not_not] at hb; exact hxy (Prod.ext hb.1 hb.2)
      rcases hne with h1 | h2
      · obtain ⟨a, ha⟩ : ∃ a : Fin p, idx.1 a ≠ idy.1 a := by
          by_contra hn; apply h1; funext a; by_contra hne'; exact hn ⟨a, hne'⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha]), zero_mul]
      · obtain ⟨b, hb⟩ : ∃ b : Fin q, idx.2 b ≠ idy.2 b := by
          by_contra hn; apply h2; funext b; by_contra hne'; exact hn ⟨b, hne'⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb.symm]), mul_zero]
  simp_rw [hmat]
  rw [Finset.sum_eq_single idx]
  · simp only [↓reduceIte, symBasisVec]
    split_ifs with hcd
    · rcases hcd with ⟨h1, h2⟩
      have hprod_grp : ∀ (n : ℕ) (w : Fin 3 → ℂ) (σ : Fin n → Fin 3),
          ∏ a : Fin n, w (σ a) = w 0 ^ (count3 σ).1 0 * w 1 ^ (count3 σ).1 1 *
            w 2 ^ (count3 σ).1 2 := fun n w σ => by
        have hpart : (∏ a : Fin n, w (σ a)) = ∏ k : Fin 3, w k ^ (count3 σ).1 k := by
          have hfin : (Finset.univ : Finset (Fin n)) =
              Finset.biUnion (Finset.univ : Finset (Fin 3))
                (fun k => Finset.univ.filter fun a => σ a = k) := by ext a; simp
          conv_lhs => rw [hfin]
          rw [Finset.prod_biUnion (fun k₁ _ k₂ _ hk =>
            Finset.disjoint_filter.mpr fun a _ ha1 ha2 => hk (ha1.symm.trans ha2))]
          refine Finset.prod_congr rfl fun k _ => ?_
          have hcon : (∏ a ∈ Finset.univ.filter (fun a => σ a = k), w (σ a)) =
              ∏ _a ∈ Finset.univ.filter (fun a => σ a = k), w k :=
            Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
          rw [hcon, Finset.prod_const]; rfl
        rw [hpart, Fin.prod_univ_three]
      rw [hprod_grp p x idx.1, hprod_grp q y idx.2, h1, h2]
    · simp
  · intro idy _ hy; simp [hy.symm]
  · intro hx; exact absurd (Finset.mem_univ idx) hx

theorem polySymAction_diagonal_trace (p q : ℕ) (x : Fin 3 → ℂ) :
    LinearMap.trace ℂ (SymTensor p q) (polySymAction p q (Matrix.diagonal x)) =
      gtChar p 0 (x 0) (x 1) (x 2) * gtChar 0 q (x 0) (x 1) (x 2) := by
  let y : Fin 3 → ℂ := ![x 1 * x 2, x 0 * x 2, x 0 * x 1]
  rw [LinearMap.trace_eq_matrix_trace ℂ (symBasis p q), Matrix.trace]
  have hdiag : ∀ cd : Comp3 p × Comp3 q,
      LinearMap.toMatrix (symBasis p q) (symBasis p q)
        (polySymAction p q (Matrix.diagonal x)) cd cd =
      (x 0 ^ cd.1.1 0 * x 1 ^ cd.1.1 1 * x 2 ^ cd.1.1 2) *
        (y 0 ^ cd.2.1 0 * y 1 ^ cd.2.1 1 * y 2 ^ cd.2.1 2) := fun cd => by
    rw [LinearMap.toMatrix_apply]
    change ((symBasis p q).repr (polySymAction p q (Matrix.diagonal x) (symBasis p q cd))) cd = _
    rw [polySymAction_diagonal_on_basis p q x cd, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
  simp_rw [Matrix.diag, hdiag]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [gtChar_poly_eq_sum_comp3_left p x]
  dsimp only [y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [gtChar_poly_eq_sum_comp3_right q x]

private theorem trace_block_upper_tri {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [Module.Finite ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [Module.Finite ℂ V₂]
    (f : (V₁ × V₂) →ₗ[ℂ] (V₁ × V₂)) (f₁ : V₁ →ₗ[ℂ] V₁) (f₂ : V₂ →ₗ[ℂ] V₂)
    (h1 : ∀ x : V₁, f (x, 0) = (f₁ x, 0))
    (h2 : ∀ y : V₂, (f (0, y)).2 = f₂ y) :
    LinearMap.trace ℂ (V₁ × V₂) f = LinearMap.trace ℂ V₁ f₁ + LinearMap.trace ℂ V₂ f₂ := by
  let b₁ := Module.finBasis ℂ V₁
  let b₂ := Module.finBasis ℂ V₂
  let b := b₁.prod b₂
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b₁,
    LinearMap.trace_eq_matrix_trace ℂ b₂]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp [b, Module.Basis.prod_apply, h1]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp [b, Module.Basis.prod_apply, h2]

theorem polyIrrepMat_diagonal_trace (p q : ℕ) (x : Fin 3 → ℂ) :
    (polyIrrepMat p q (Matrix.diagonal x)).trace = gtChar p q (x 0) (x 1) (x 2) := by
  rw [polyIrrepMat, ← LinearMap.trace_eq_matrix_trace ℂ (irrepONB p q).toBasis]
  cases p with
  | zero =>
    have h := polySymAction_diagonal_trace 0 q x
    have hgt : gtChar 0 0 (x 0) (x 1) (x 2) = 1 := by simp [gtChar]
    rw [hgt, one_mul] at h
    exact h
  | succ p' =>
    cases q with
    | zero =>
      have h := polySymAction_diagonal_trace (p' + 1) 0 x
      have hgt : gtChar 0 0 (x 0) (x 1) (x 2) = 1 := by simp [gtChar]
      rw [hgt, mul_one] at h
      exact h
    | succ q' =>
      let E := SymTensor (p' + 1) (q' + 1)
      let W : Submodule ℂ E := LinearMap.ker (symContract p' q')
      obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
      let M := Matrix.diagonal x
      let f : E →ₗ[ℂ] E := polySymAction (p' + 1) (q' + 1) M
      have hW_inv : ∀ v ∈ W, f v ∈ W := fun v hv => by
        rw [LinearMap.mem_ker, symContract_comm_poly, LinearMap.mem_ker.mp hv, map_zero, smul_zero]
      let fW : W →ₗ[ℂ] W := f.restrict hW_inv
      let e := Submodule.prodEquivOfIsCompl W W' hcomp
      let g : W' →ₗ[ℂ] SymTensor p' q' := (symContract p' q').comp W'.subtype
      have hg_inj : Function.Injective g := by
        rw [injective_iff_map_eq_zero]; intro y hy
        exact Subtype.ext (Submodule.disjoint_def.mp hcomp.disjoint y.1 hy y.2)
      have hg_surj : Function.Surjective g := by
        intro z; obtain ⟨v, hv⟩ := symContract_surjective p' q' z
        let uv := e.symm v
        refine ⟨uv.2, ?_⟩
        have hsum : uv.1.1 + uv.2.1 = v := e.apply_symm_apply v
        change symContract p' q' uv.2.1 = z
        rw [← hv, ← hsum, map_add, LinearMap.mem_ker.mp uv.1.2, zero_add]
      let eW' : W' ≃ₗ[ℂ] SymTensor p' q' := LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩
      let f₂ : W' →ₗ[ℂ] W' :=
        eW'.symm.conj (M.det • polySymAction p' q' M)
      have hsplit : LinearMap.trace ℂ E f =
          LinearMap.trace ℂ W fW + LinearMap.trace ℂ W' f₂ := by
        rw [← LinearMap.trace_conj' f e.symm]
        refine trace_block_upper_tri (e.symm.conj f) fW f₂ ?_ ?_
        · intro w
          apply e.injective
          dsimp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [e.apply_symm_apply]; simp [e, fW]
        · intro y
          apply eW'.injective
          have hpair := e.apply_symm_apply (f y.1)
          have hsym := congrArg (symContract p' q') hpair
          have hadd : symContract p' q' (e.symm (f y.1)).1.1 +
              symContract p' q' (e.symm (f y.1)).2.1 = symContract p' q' (f y.1) := by
            rw [← map_add]; exact hsym
          rw [LinearMap.mem_ker.mp (e.symm (f y.1)).1.2, zero_add] at hadd
          have he0 : e (0, y) = y.1 := by simp [e]
          change symContract p' q' (e.symm (f (e (0, y)))).2.1 = eW' (f₂ y)
          rw [he0, hadd, symContract_comm_poly]
          dsimp only [f₂, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [eW'.apply_symm_apply]; rfl
      have htr_W : LinearMap.trace ℂ W fW =
          LinearMap.trace ℂ (irrepSpace (p' + 1) (q' + 1))
            (polyIrrepAction (p' + 1) (q' + 1) M) := by
        let eW : W ≃ₗ[ℂ] irrepSpace (p' + 1) (q' + 1) :=
          Submodule.equivMapOfInjective (SymTensor (p' + 1) (q' + 1)).subtype
            (Submodule.subtype_injective _) W
        rw [← LinearMap.trace_conj' fW eW]; congr 1
        apply LinearMap.ext; intro T; obtain ⟨w, rfl⟩ := eW.surjective T
        apply Subtype.ext
        dsimp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [eW.symm_apply_apply]; rfl
      have htr_W' : LinearMap.trace ℂ W' f₂ =
          M.det * LinearMap.trace ℂ (SymTensor p' q') (polySymAction p' q' M) := by
        dsimp only [f₂]
        rw [LinearMap.trace_conj', map_smul, smul_eq_mul]
      have hdet : M.det = x 0 * x 1 * x 2 := by
        simp [M, Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc]
      rw [polySymAction_diagonal_trace (p' + 1) (q' + 1) x, htr_W, htr_W', hdet,
        polySymAction_diagonal_trace p' q' x] at hsplit
      have hrec := gtChar_succ_recurrence p' q' (x 0) (x 1) (x 2)
      linear_combination hrec - hsplit

theorem polyIrrepMat_trace_of_isHermitian (p q : ℕ) {H : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : H.IsHermitian) :
    (polyIrrepMat p q H).trace =
      gtChar p q ((hH.eigenvalues 0 : ℝ) : ℂ) ((hH.eigenvalues 1 : ℝ) : ℂ)
        ((hH.eigenvalues 2 : ℝ) : ℂ) := by
  let Q : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  let μ : Fin 3 → ℝ := hH.eigenvalues
  have hspec : H = Q * Matrix.diagonal (fun i => (μ i : ℂ)) * Qᴴ := by
    simpa [Q, μ, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have hQQ : Qᴴ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have htr : (polyIrrepMat p q H).trace =
      (polyIrrepMat p q (Q * Matrix.diagonal (fun i => (μ i : ℂ)) * Qᴴ)).trace := by
    rw [← hspec]
  rw [htr, polyIrrepMat_mul, polyIrrepMat_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← polyIrrepMat_mul, hQQ, polyIrrepMat_one, Matrix.one_mul, polyIrrepMat_diagonal_trace]

end

end BotgeAnalysisLean
