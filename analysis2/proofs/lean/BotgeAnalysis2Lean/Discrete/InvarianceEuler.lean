/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Discrete.WeightedComplex

/-!
# Cochain-homotopy invariance, metric invariance, and Euler–Poincaré (Theorem 1.2)

For finite-dimensional real cochain complexes `K L : FiniteCochainComplex n`:

* `CochainMap`, `CochainHomotopy`, `CochainHomotopyEquiv`: functorial maps and homotopies
  inducing cohomology isomorphisms (`CochainHomotopyEquiv.cohomologyEquiv`) and harmonic
  isomorphisms (`CochainHomotopyEquiv.harmonicEquiv`) via `Core`'s Hodge isomorphism.
* `reweightHomotopyEquiv`: metric-weight invariance across all `PosWeight` families
  (`finrank_harmonic_reweight`).
* `euler_poincare`: alternating-sum telescoping identity
  `∑ (-1)^k dim C^k = ∑ (-1)^k dim H^k`.
* `thm_discrete_invariance_and_euler_poincare` (Theorem 1.2).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace
open Submodule

namespace BotgeAnalysis2Lean.Discrete

open BotgeAnalysis2Lean.Core

section Invariance

variable {n : ℕ}

/-- Cohomology quotient `H^k(K) := ker d_k / im d_{k-1}`. -/
abbrev FiniteCochainComplex.cohomology (K : FiniteCochainComplex n) (k : Fin (n + 1)) : Type :=
  (K.segment k).ker₁ ⧸ (Submodule.comap (K.segment k).ker₁.subtype (K.segment k).im₀)

/-- Helper: membership in `(K.segment k).ker₁` equals `K.dOut k x = 0`. -/
theorem mem_segment_ker₁_iff (K : FiniteCochainComplex n) (k : Fin (n + 1)) (x : K.C k) :
    x ∈ (K.segment k).ker₁ ↔ K.dOut k x = 0 := by
  rw [HilbertComplexAt.ker₁, mem_kerSub_iff]
  constructor
  · rintro ⟨_, hx⟩; exact hx
  · intro hx; exact ⟨Submodule.mem_top, hx⟩

/-- Helper: membership in `(K.segment k).im₀` equals `∃ y, K.dIn k y = x`. -/
theorem mem_segment_im₀_iff (K : FiniteCochainComplex n) (k : Fin (n + 1)) (x : K.C k) :
    x ∈ (K.segment k).im₀ ↔ ∃ y : K.degPred k, K.dIn k y = x := by
  rw [HilbertComplexAt.im₀, mem_rangeSub_iff]
  constructor
  · rintro ⟨⟨y, _⟩, hy⟩; exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩; exact ⟨⟨y, Submodule.mem_top⟩, hy⟩

/-- Canonical Hodge linear equivalence `(K.segment k).harmonic ≃ₗ[ℝ] K.cohomology k`. -/
def FiniteCochainComplex.harmonicEquivCohomology (K : FiniteCochainComplex n) (k : Fin (n + 1)) :
    (K.segment k).harmonic ≃ₗ[ℝ] K.cohomology k :=
  let h0 := ((K.segment k).isClosed_ranges_of_compact (K.segment_compact k)).1
  let h1 := ((K.segment k).isClosed_ranges_of_compact (K.segment_compact k)).2
  Classical.choice ((K.segment k).thm_closed_range_hodge h0 h1).2.2.2.1

/-- A morphism of finite cochain complexes commuting with `d`. -/
structure CochainMap (K L : FiniteCochainComplex n) where
  /-- Degreewise linear map `f_k : K.C k →ₗ[ℝ] L.C k`. -/
  f : ∀ k : Fin (n + 1), K.C k →ₗ[ℝ] L.C k
  /-- Commutation with coboundaries `f_{k+1} ∘ d_k = d_k ∘ f_k`. -/
  comm : ∀ (k : Fin n) (x : K.C k.castSucc), f k.succ (K.d k x) = L.d k (f k.castSucc x)

namespace CochainMap

/-- Identity cochain map. -/
def id (K : FiniteCochainComplex n) : CochainMap K K where
  f _ := LinearMap.id
  comm _ _ := rfl

/-- Composition of cochain maps. -/
def comp {K L M : FiniteCochainComplex n} (ψ : CochainMap L M) (φ : CochainMap K L) :
    CochainMap K M where
  f k := (ψ.f k).comp (φ.f k)
  comm k x := by
    change ψ.f k.succ (φ.f k.succ (K.d k x)) = M.d k (ψ.f k.castSucc (φ.f k.castSucc x))
    rw [φ.comm k x, ψ.comm k (φ.f k.castSucc x)]

/-- Action of `φ` on optional spaces `K.optSpace o →ₗ[ℝ] L.optSpace o`. -/
def mapOpt {K L : FiniteCochainComplex n} (φ : CochainMap K L) :
    ∀ o : Option (Fin (n + 1)), K.optSpace o →ₗ[ℝ] L.optSpace o
  | none => LinearMap.id
  | some k => φ.f k

/-- Action of `φ` on predecessor spaces `K.degPred k →ₗ[ℝ] L.degPred k`. -/
def mapPred {K L : FiniteCochainComplex n} (φ : CochainMap K L) (k : Fin (n + 1)) :
    K.degPred k →ₗ[ℝ] L.degPred k :=
  φ.mapOpt (FiniteCochainComplex.predIdx k)

/-- Action of `φ` on successor spaces `K.degSucc k →ₗ[ℝ] L.degSucc k`. -/
def mapSucc {K L : FiniteCochainComplex n} (φ : CochainMap K L) (k : Fin (n + 1)) :
    K.degSucc k →ₗ[ℝ] L.degSucc k :=
  φ.mapOpt (FiniteCochainComplex.succIdx k)

theorem comm_dIn {K L : FiniteCochainComplex n} (φ : CochainMap K L) (k : Fin (n + 1))
    (x : K.degPred k) :
    φ.f k (K.dIn k x) = L.dIn k (φ.mapPred k x) := by
  rcases k with ⟨m, hm⟩
  cases m with
  | zero =>
    have hx : K.dIn ⟨0, hm⟩ x = 0 := rfl
    have hy : L.dIn ⟨0, hm⟩ (φ.mapPred ⟨0, hm⟩ x) = 0 := rfl
    rw [hx, hy, map_zero]
  | succ i =>
    exact φ.comm ⟨i, by omega⟩ x

theorem comm_dOut {K L : FiniteCochainComplex n} (φ : CochainMap K L) (k : Fin (n + 1))
    (x : K.C k) :
    φ.mapSucc k (K.dOut k x) = L.dOut k (φ.f k x) := by
  have hgo : ∀ (o : Option (Fin (n + 1))) (ho : FiniteCochainComplex.succIdx k = o),
      φ.mapOpt o (K.dOutOpt k o ho x) = L.dOutOpt k o ho (φ.f k x) := by
    rintro (_ | j) ho
    · rfl
    · have hkn : k.1 < n := by
        unfold FiniteCochainComplex.succIdx at ho; split_ifs at ho with h; exact h
      have hjk : j = ⟨k.1 + 1, by omega⟩ := by
        unfold FiniteCochainComplex.succIdx at ho; rw [dite_eq_left hkn] at ho
        exact (Option.some.inj ho).symm
      subst hjk
      exact φ.comm ⟨k.1, hkn⟩ x
  exact hgo (FiniteCochainComplex.succIdx k) rfl

/-- Induced map on cohomology `K.cohomology k →ₗ[ℝ] L.cohomology k`. -/
def mapCohomology {K L : FiniteCochainComplex n} (φ : CochainMap K L) (k : Fin (n + 1)) :
    K.cohomology k →ₗ[ℝ] L.cohomology k :=
  Submodule.mapQ
    (Submodule.comap (K.segment k).ker₁.subtype (K.segment k).im₀)
    (Submodule.comap (L.segment k).ker₁.subtype (L.segment k).im₀)
    { toFun := fun x => ⟨φ.f k x.1, by
        rw [mem_segment_ker₁_iff, ← φ.comm_dOut k x.1,
          (mem_segment_ker₁_iff K k x.1).mp x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (φ.f k) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (φ.f k) r x.1) }
    (fun x hx => by
      rcases (mem_segment_im₀_iff K k x.1).mp hx with ⟨y, hy⟩
      refine (mem_segment_im₀_iff L k (φ.f k x.1)).mpr ⟨φ.mapPred k y, ?_⟩
      rw [← φ.comm_dIn k y, hy])

@[simp]
theorem mapCohomology_mk {K L : FiniteCochainComplex n} (φ : CochainMap K L) (k : Fin (n + 1))
    (x : (K.segment k).ker₁) :
    φ.mapCohomology k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨φ.f k x.1, by
        rw [mem_segment_ker₁_iff, ← φ.comm_dOut k x.1,
          (mem_segment_ker₁_iff K k x.1).mp x.2, map_zero]⟩ := rfl

@[simp]
theorem mapCohomology_id (K : FiniteCochainComplex n) (k : Fin (n + 1)) :
    (CochainMap.id K).mapCohomology k = LinearMap.id := by
  ext ⟨x, hx⟩
  simp [CochainMap.id]

theorem mapCohomology_comp {K L M : FiniteCochainComplex n}
    (ψ : CochainMap L M) (φ : CochainMap K L) (k : Fin (n + 1)) :
    (ψ.comp φ).mapCohomology k = (ψ.mapCohomology k).comp (φ.mapCohomology k) := by
  ext ⟨x, hx⟩
  simp [CochainMap.comp]

end CochainMap

/-- Lowering operator `h_{k-1} : K.C k →ₗ[ℝ] L.degPred k` (`0` at `k = 0`). -/
def homotopyIn {K L : FiniteCochainComplex n} (h : ∀ i : Fin n, K.C i.succ →ₗ[ℝ] L.C i.castSucc)
    (k : Fin (n + 1)) : K.C k →ₗ[ℝ] L.degPred k :=
  match k with
  | ⟨0, _⟩ => (0 : K.C 0 →ₗ[ℝ] ZeroSpace)
  | ⟨i + 1, hlt⟩ => h ⟨i, by omega⟩

/-- Helper defining `homotopyOut` by matching on an optional source index `o`. -/
def homotopyOutOpt {K L : FiniteCochainComplex n}
    (h : ∀ i : Fin n, K.C i.succ →ₗ[ℝ] L.C i.castSucc)
    (k : Fin (n + 1)) : (o : Option (Fin (n + 1))) → FiniteCochainComplex.succIdx k = o →
    K.optSpace o →ₗ[ℝ] L.C k
  | none, _ => (0 : ZeroSpace →ₗ[ℝ] L.C k)
  | some j, ho =>
    have hkn : k.1 < n := by
      unfold FiniteCochainComplex.succIdx at ho; split_ifs at ho with hk; exact hk
    have hjk : j = ⟨k.1 + 1, by omega⟩ := by
      unfold FiniteCochainComplex.succIdx at ho; rw [dite_eq_left hkn] at ho
      exact (Option.some.inj ho).symm
    hjk ▸ h ⟨k.1, hkn⟩

/-- Lowering operator `h_k : K.degSucc k →ₗ[ℝ] L.C k` (`0` at `k = n`). -/
def homotopyOut {K L : FiniteCochainComplex n} (h : ∀ i : Fin n, K.C i.succ →ₗ[ℝ] L.C i.castSucc)
    (k : Fin (n + 1)) : K.degSucc k →ₗ[ℝ] L.C k :=
  homotopyOutOpt h k (FiniteCochainComplex.succIdx k) rfl

/-- A cochain homotopy `h` between `φ` and `ψ`: `φ - ψ = d ∘ h + h ∘ d`. -/
structure CochainHomotopy {K L : FiniteCochainComplex n} (φ ψ : CochainMap K L) where
  /-- Degree-lowering maps `h_i : K.C (i + 1) →ₗ[ℝ] L.C i`. -/
  h : ∀ i : Fin n, K.C i.succ →ₗ[ℝ] L.C i.castSucc
  /-- Homotopy identity at every degree `k : Fin (n + 1)`. -/
  homotopy_eq : ∀ (k : Fin (n + 1)) (x : K.C k),
    φ.f k x - ψ.f k x =
      L.dIn k (homotopyIn h k x) + homotopyOut h k (K.dOut k x)

namespace CochainHomotopy

/-- The zero homotopy from `φ` to `φ`. -/
def refl {K L : FiniteCochainComplex n} (φ : CochainMap K L) : CochainHomotopy φ φ where
  h _ := 0
  homotopy_eq k x := by
    have h1 : homotopyIn (K := K) (L := L) (fun _ => 0) k x = 0 := by
      rcases k with ⟨m, hm⟩
      cases m with
      | zero => rfl
      | succ i => rfl
    have h2 : homotopyOut (K := K) (L := L) (fun _ => 0) k (K.dOut k x) = 0 := by
      unfold homotopyOut
      have hgo : ∀ (o : Option (Fin (n + 1))) (ho : FiniteCochainComplex.succIdx k = o)
          (y : K.optSpace o),
          homotopyOutOpt (K := K) (L := L) (fun _ => 0) k o ho y = 0 := by
        rintro (_ | j) ho y
        · rfl
        · have hkn : k.1 < n := by
            unfold FiniteCochainComplex.succIdx at ho; split_ifs at ho with hk; exact hk
          have hjk : j = ⟨k.1 + 1, by omega⟩ := by
            unfold FiniteCochainComplex.succIdx at ho; rw [dite_eq_left hkn] at ho
            exact (Option.some.inj ho).symm
          subst hjk
          simp only [homotopyOutOpt]
          exact LinearMap.zero_apply y
      exact hgo (FiniteCochainComplex.succIdx k) rfl (K.dOut k x)
    rw [sub_self, h1, h2, map_zero, add_zero]

/-- Homotopic cochain maps induce the exact same map on cohomology. -/
theorem mapCohomology_eq {K L : FiniteCochainComplex n} {φ ψ : CochainMap K L}
    (H : CochainHomotopy φ ψ) (k : Fin (n + 1)) :
    φ.mapCohomology k = ψ.mapCohomology k := by
  ext ⟨x, hx⟩
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, CochainMap.mapCohomology_mk]
  rw [Submodule.Quotient.eq]
  change φ.f k x - ψ.f k x ∈ (L.segment k).im₀
  rw [H.homotopy_eq k x, (mem_segment_ker₁_iff K k x).mp hx, map_zero, add_zero]
  exact (mem_segment_im₀_iff L k _).mpr ⟨_, rfl⟩

end CochainHomotopy

/-- A cochain homotopy equivalence between finite complexes `K` and `L`. -/
structure CochainHomotopyEquiv (K L : FiniteCochainComplex n) where
  /-- Forward cochain map `K → L`. -/
  toMap : CochainMap K L
  /-- Inverse cochain map `L → K`. -/
  invMap : CochainMap L K
  /-- Homotopy `invMap ∘ toMap ≃ id_K`. -/
  leftHomotopy : CochainHomotopy (invMap.comp toMap) (CochainMap.id K)
  /-- Homotopy `toMap ∘ invMap ≃ id_L`. -/
  rightHomotopy : CochainHomotopy (toMap.comp invMap) (CochainMap.id L)

namespace CochainHomotopyEquiv

/-- Induced cohomology isomorphism `K.cohomology k ≃ₗ[ℝ] L.cohomology k`. -/
def cohomologyEquiv {K L : FiniteCochainComplex n} (e : CochainHomotopyEquiv K L)
    (k : Fin (n + 1)) : K.cohomology k ≃ₗ[ℝ] L.cohomology k :=
  LinearEquiv.ofLinearMap (e.toMap.mapCohomology k) (e.invMap.mapCohomology k)
    (by
      rw [← CochainMap.mapCohomology_comp, e.rightHomotopy.mapCohomology_eq,
        CochainMap.mapCohomology_id])
    (by
      rw [← CochainMap.mapCohomology_comp, e.leftHomotopy.mapCohomology_eq,
        CochainMap.mapCohomology_id])

/-- Induced harmonic isomorphism `(K.segment k).harmonic ≃ₗ[ℝ] (L.segment k).harmonic`. -/
def harmonicEquiv {K L : FiniteCochainComplex n} (e : CochainHomotopyEquiv K L)
    (k : Fin (n + 1)) : (K.segment k).harmonic ≃ₗ[ℝ] (L.segment k).harmonic :=
  (K.harmonicEquivCohomology k).trans
    ((e.cohomologyEquiv k).trans (L.harmonicEquivCohomology k).symm)

theorem finrank_harmonic_eq {K L : FiniteCochainComplex n} (e : CochainHomotopyEquiv K L)
    (k : Fin (n + 1)) :
    Module.finrank ℝ (K.segment k).harmonic = Module.finrank ℝ (L.segment k).harmonic :=
  (e.harmonicEquiv k).finrank_eq

end CochainHomotopyEquiv

/-- Reweighting `K` by any positive metric weight family `W` is a cochain homotopy
equivalence (in fact a strict cochain isomorphism with zero homotopy). -/
def reweightHomotopyEquiv (K : FiniteCochainComplex n) (W : ∀ k, PosWeight (K.C k)) :
    CochainHomotopyEquiv K (K.reweight W) where
  toMap :=
    { f := fun _ => WeightedVec.equiv.symm.toLinearMap
      comm := fun _ _ => rfl }
  invMap :=
    { f := fun _ => WeightedVec.equiv.toLinearMap
      comm := fun _ _ => rfl }
  leftHomotopy := CochainHomotopy.refl (CochainMap.id K)
  rightHomotopy := CochainHomotopy.refl (CochainMap.id (K.reweight W))

/-- Metric-weight invariance of Betti numbers `dim H^k(K, W) = dim H^k(K)`. -/
theorem finrank_harmonic_reweight (K : FiniteCochainComplex n) (W : ∀ k, PosWeight (K.C k))
    (k : Fin (n + 1)) :
    Module.finrank ℝ ((K.reweight W).segment k).harmonic =
      Module.finrank ℝ (K.segment k).harmonic :=
  ((reweightHomotopyEquiv K W).finrank_harmonic_eq k).symm

/-! ### Euler–Poincaré identity -/

/-- Degreewise rank-nullity + Hodge dimension identity:
`dim C^k = dim H^k + rank d_{k-1} + rank d_k`. -/
theorem finrank_eq_harmonic_add_im (K : FiniteCochainComplex n) (k : Fin (n + 1)) :
    Module.finrank ℝ (K.C k) =
      Module.finrank ℝ (K.segment k).harmonic +
      Module.finrank ℝ (LinearMap.range (K.dIn k).toLinearMap) +
      Module.finrank ℝ (LinearMap.range (K.dOut k).toLinearMap) := by
  have h1 : Module.finrank ℝ (LinearMap.range (K.dOut k).toLinearMap) +
      Module.finrank ℝ (LinearMap.ker (K.dOut k).toLinearMap) = Module.finrank ℝ (K.C k) :=
    LinearMap.finrank_range_add_finrank_ker (K.dOut k).toLinearMap
  have hker_eq : LinearMap.ker (K.dOut k).toLinearMap = (K.segment k).ker₁ := by
    ext x; exact (mem_segment_ker₁_iff K k x).symm
  have him_eq : LinearMap.range (K.dIn k).toLinearMap = (K.segment k).im₀ := by
    ext x; exact (mem_segment_im₀_iff K k x).symm
  have h2 : Module.finrank ℝ (K.cohomology k) +
      Module.finrank ℝ (Submodule.comap (K.segment k).ker₁.subtype (K.segment k).im₀) =
      Module.finrank ℝ (K.segment k).ker₁ :=
    Submodule.finrank_quotient_add_finrank _
  have hsub_equiv : (Submodule.comap (K.segment k).ker₁.subtype (K.segment k).im₀) ≃ₗ[ℝ]
      (K.segment k).im₀ :=
    Submodule.equivMapOfInjective (K.segment k).ker₁.subtype Subtype.val_injective _ |>.trans
      (LinearEquiv.ofEq _ _ (by
        ext x
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        constructor
        · rintro ⟨⟨_, _⟩, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, (K.segment k).im₀_le_ker₁ hx⟩, hx, rfl⟩))
  have h3 : Module.finrank ℝ (K.segment k).harmonic = Module.finrank ℝ (K.cohomology k) :=
    (K.harmonicEquivCohomology k).finrank_eq
  have h4 : Module.finrank ℝ (Submodule.comap (K.segment k).ker₁.subtype (K.segment k).im₀) =
      Module.finrank ℝ (K.segment k).im₀ := hsub_equiv.finrank_eq
  rw [hker_eq] at h1
  rw [him_eq]
  omega

/-- **Euler–Poincaré identity**: for every finite-dimensional real cochain complex `K`,
`∑ (-1)^k dim C^k = ∑ (-1)^k dim H^k`. -/
theorem euler_poincare (K : FiniteCochainComplex n) :
    ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (K.C k) : ℤ) =
    ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (K.segment k).harmonic : ℤ) := by
  let rIn : Fin (n + 1) → ℤ :=
    fun k => (Module.finrank ℝ (LinearMap.range (K.dIn k).toLinearMap) : ℤ)
  let rOut : Fin (n + 1) → ℤ :=
    fun k => (Module.finrank ℝ (LinearMap.range (K.dOut k).toLinearMap) : ℤ)
  have hsum : ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (K.C k) : ℤ) =
      (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (K.segment k).harmonic : ℤ)) +
      (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * (rIn k + rOut k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := finrank_eq_harmonic_add_im K k
    rw [hk]; dsimp only [rIn, rOut]; push_cast; ring
  have hrIn0 : rIn 0 = 0 := by
    have h0 : LinearMap.range (K.dIn 0).toLinearMap = ⊥ := by
      rw [K.dIn_zero]; exact LinearMap.range_zero
    dsimp only [rIn]; rw [h0, finrank_bot]; rfl
  have hrOutL : rOut (Fin.last n) = 0 := by
    have hL : LinearMap.range (K.dOut (Fin.last n)).toLinearMap = ⊥ := by
      ext y; simp [K.dOut_last_apply, eq_comm]
    dsimp only [rOut]; rw [hL, finrank_bot]; rfl
  have hshift : ∀ i : Fin n, rIn i.succ = rOut i.castSucc := fun i => by
    have h1 : LinearMap.range (K.dIn i.succ).toLinearMap =
        LinearMap.range (K.d i).toLinearMap := rfl
    have h2 : Module.finrank ℝ (LinearMap.range (K.dOut i.castSucc).toLinearMap) =
        Module.finrank ℝ (LinearMap.range (K.d i).toLinearMap) := by
      let hcast_aux : ∀ (o : Option (Fin (n + 1)))
          (ho : FiniteCochainComplex.succIdx i.castSucc = o)
          (hjo : o = some i.succ),
          Module.finrank ℝ (LinearMap.range (K.dOutOpt i.castSucc o ho).toLinearMap) =
          Module.finrank ℝ (LinearMap.range (K.d i).toLinearMap) := by
        rintro o ho hjo; subst hjo
        have heq : K.dOutOpt i.castSucc (some i.succ) ho = K.d i := by
          simp only [FiniteCochainComplex.dOutOpt]
          have hfi : (⟨i.1, i.2⟩ : Fin n) = i := Fin.ext rfl
          cases hfi; rfl
        rw [heq]; rfl
      exact hcast_aux (FiniteCochainComplex.succIdx i.castSucc) rfl
        (FiniteCochainComplex.succIdx_castSucc i)
    dsimp only [rIn, rOut]
    rw [h1, h2]
  have htele : ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * (rIn k + rOut k) = 0 := by
    have hsplit : ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * (rIn k + rOut k) =
        (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * rIn k) +
        (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * rOut k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, Fin.sum_univ_succ (fun k : Fin (n + 1) => (-1 : ℤ) ^ (k : ℕ) * rIn k),
      Fin.sum_univ_castSucc (fun k : Fin (n + 1) => (-1 : ℤ) ^ (k : ℕ) * rOut k)]
    rw [hrIn0, hrOutL, mul_zero, mul_zero, zero_add, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hshift i]
    change (-1 : ℤ) ^ (i.1 + 1) * rOut i.castSucc + (-1 : ℤ) ^ i.1 * rOut i.castSucc = 0
    rw [pow_succ]; ring
  rw [hsum, htele, add_zero]

/-- **Theorem 1.2** (Cochain-homotopy invariance, metric-weight invariance, and Euler–Poincaré):
bundles all three topological invariants for finite-dimensional real cochain complexes. -/
theorem thm_discrete_invariance_and_euler_poincare (K L : FiniteCochainComplex n)
    (e : CochainHomotopyEquiv K L) (W : ∀ k, PosWeight (K.C k)) :
    (∀ k : Fin (n + 1),
      Nonempty ((K.segment k).harmonic ≃ₗ[ℝ] (L.segment k).harmonic) ∧
      Module.finrank ℝ (K.segment k).harmonic = Module.finrank ℝ (L.segment k).harmonic) ∧
    (∀ k : Fin (n + 1),
      Module.finrank ℝ ((K.reweight W).segment k).harmonic =
        Module.finrank ℝ (K.segment k).harmonic) ∧
    (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (K.C k) : ℤ) =
      ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (K.segment k).harmonic : ℤ)) :=
  ⟨fun k => ⟨⟨e.harmonicEquiv k⟩, e.finrank_harmonic_eq k⟩,
    fun k => finrank_harmonic_reweight K W k,
    euler_poincare K⟩

end Invariance

end BotgeAnalysis2Lean.Discrete
