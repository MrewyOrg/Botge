/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.RAGE

/-!
# Møller wave operators, intertwining, chain rule, and orthogonality

Abstract Hilbert-space theory of generalized Møller wave operators
`Ω_±(U, U₀; J) ψ = lim_{t → ±∞} U(-t) J U₀(t) ψ` built atop `BotgeQuantum2Lean.Core`:

* `waveOpFamily U U₀ J t`: the bounded operator `U(-t) ∘L J ∘L U₀(t)`.
* `HasWaveLimitPos` / `HasWaveLimitNeg`: strong existence predicates as `t → +∞` / `t → -∞`.
* `waveDomainPos` / `waveDomainNeg`: closed linear subspaces of scattering vectors.
* `waveLimitPos` / `waveLimitNeg` and bounded extensions `waveOpPosCLM` / `waveOpNegCLM`.
* Norm & inner-product isometry (for `J = 1`), `U₀`-invariance, exact unitary intertwining,
  Laplace resolvent intertwining, generator intertwining, chain rule, adjoint completeness
  identity `Ω_±(U₀, U) (Ω_±(U, U₀) ψ) = ψ`, and orthogonality
  `Ran(Ω_±) ⊆ continuousSubspace H` for `ψ ∈ continuousSubspace H₀` via `wiener_cesaro_zero`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum3Lean.Scattering

open BotgeQuantum2Lean.Core

section AbstractWave

variable {H H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Time-dependent wave operator family `W(t) = U(-t) ∘L J ∘L U₀(t)`. -/
def waveOpFamily (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H) (t : ℝ) :
    H₀ →L[ℂ] H :=
  U (-t) ∘L J ∘L U₀ t

@[simp]
theorem waveOpFamily_apply (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H)
    (t : ℝ) (ψ : H₀) : waveOpFamily U U₀ J t ψ = U (-t) (J (U₀ t ψ)) := rfl

@[simp]
theorem waveOpFamily_zero (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H) :
    waveOpFamily U U₀ J 0 = J := by
  ext ψ; simp [waveOpFamily]

theorem norm_waveOpFamily_apply_le (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H)
    (t : ℝ) (ψ : H₀) : ‖waveOpFamily U U₀ J t ψ‖ ≤ ‖J‖ * ‖ψ‖ := by
  rw [waveOpFamily_apply, U.norm_map]
  calc ‖J (U₀ t ψ)‖ ≤ ‖J‖ * ‖U₀ t ψ‖ := ContinuousLinearMap.le_opNorm J _
    _ = ‖J‖ * ‖ψ‖ := by rw [U₀.norm_map]

theorem norm_waveOpFamily_le (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H)
    (t : ℝ) : ‖waveOpFamily U U₀ J t‖ ≤ ‖J‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg J) fun ψ =>
    norm_waveOpFamily_apply_le U U₀ J t ψ

theorem norm_waveOpFamily_id (U U₀ : UnitaryGroup H) (t : ℝ) (ψ : H) :
    ‖waveOpFamily U U₀ (1 : H →L[ℂ] H) t ψ‖ = ‖ψ‖ := by
  simp [waveOpFamily_apply, U.norm_map, U₀.norm_map]

theorem inner_waveOpFamily_id (U U₀ : UnitaryGroup H) (t : ℝ) (φ ψ : H) :
    ⟪waveOpFamily U U₀ (1 : H →L[ℂ] H) t φ, waveOpFamily U U₀ (1 : H →L[ℂ] H) t ψ⟫_ℂ =
      ⟪φ, ψ⟫_ℂ := by
  simp [waveOpFamily_apply, U.inner_map_map, U₀.inner_map_map]

theorem adjoint_waveOpFamily_id (U U₀ : UnitaryGroup H) (t : ℝ) :
    (waveOpFamily U U₀ (1 : H →L[ℂ] H) t).adjoint = waveOpFamily U₀ U (1 : H →L[ℂ] H) t := by
  ext ψ : 1; refine ext_inner_left ℂ fun φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [waveOpFamily_apply, ← ContinuousLinearMap.adjoint_inner_right, U.adjoint_eq, U₀.adjoint_eq]

/-- Strong existence predicate for `Ω_+(U, U₀; J) ψ = lim_{t → +∞} U(-t) J U₀(t) ψ`. -/
def HasWaveLimitPos (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H) (ψ : H₀) :
    Prop :=
  ∃ φ : H, Tendsto (fun t : ℝ => waveOpFamily U U₀ J t ψ) atTop (𝓝 φ)

/-- Strong existence predicate for `Ω_-(U, U₀; J) ψ = lim_{t → -∞} U(-t) J U₀(t) ψ`. -/
def HasWaveLimitNeg (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H) (ψ : H₀) :
    Prop :=
  ∃ φ : H, Tendsto (fun t : ℝ => waveOpFamily U U₀ J t ψ) atBot (𝓝 φ)

/-- Reversing time converts `HasWaveLimitNeg` into `HasWaveLimitPos`. -/
theorem hasWaveLimitNeg_iff_rev (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H)
    (ψ : H₀) :
    HasWaveLimitNeg U U₀ J ψ ↔
      HasWaveLimitPos
        ⟨fun t => U (-t), by simp, fun s t => by simp [U.map_add, add_comm],
          fun t => by simp [U.adjoint_eq], fun x => (U.continuous_apply x).comp continuous_neg⟩
        ⟨fun t => U₀ (-t), by simp, fun s t => by simp [U₀.map_add, add_comm],
          fun t => by simp [U₀.adjoint_eq], fun x => (U₀.continuous_apply x).comp continuous_neg⟩
        J ψ := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, (hφ.comp tendsto_neg_atTop_atBot).congr fun t => by simp [waveOpFamily_apply]⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, (hφ.comp tendsto_neg_atBot_atTop).congr fun t => by simp [waveOpFamily_apply]⟩

/-- The positive wave limit vector (defined via `Classical.choose` on `HasWaveLimitPos`, else `0`).
-/
def waveLimitPos (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H) (ψ : H₀) : H :=
  by
    classical
    exact if h : HasWaveLimitPos U U₀ J ψ then h.choose else 0

/-- The negative wave limit vector (defined via `Classical.choose` on `HasWaveLimitNeg`, else `0`).
-/
def waveLimitNeg (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H) (ψ : H₀) : H :=
  by
    classical
    exact if h : HasWaveLimitNeg U U₀ J ψ then h.choose else 0

theorem tendsto_waveLimitPos {U : UnitaryGroup H} {U₀ : UnitaryGroup H₀} {J : H₀ →L[ℂ] H}
    {ψ : H₀} (h : HasWaveLimitPos U U₀ J ψ) :
    Tendsto (fun t : ℝ => waveOpFamily U U₀ J t ψ) atTop (𝓝 (waveLimitPos U U₀ J ψ)) := by
  classical
  simpa [waveLimitPos, h] using h.choose_spec

theorem tendsto_waveLimitNeg {U : UnitaryGroup H} {U₀ : UnitaryGroup H₀} {J : H₀ →L[ℂ] H}
    {ψ : H₀} (h : HasWaveLimitNeg U U₀ J ψ) :
    Tendsto (fun t : ℝ => waveOpFamily U U₀ J t ψ) atBot (𝓝 (waveLimitNeg U U₀ J ψ)) := by
  classical
  simpa [waveLimitNeg, h] using h.choose_spec

theorem waveLimitPos_eq_of_tendsto {U : UnitaryGroup H} {U₀ : UnitaryGroup H₀} {J : H₀ →L[ℂ] H}
    {ψ : H₀} {φ : H} (h : Tendsto (fun t : ℝ => waveOpFamily U U₀ J t ψ) atTop (𝓝 φ)) :
    waveLimitPos U U₀ J ψ = φ :=
  tendsto_nhds_unique (tendsto_waveLimitPos ⟨φ, h⟩) h

theorem waveLimitNeg_eq_of_tendsto {U : UnitaryGroup H} {U₀ : UnitaryGroup H₀} {J : H₀ →L[ℂ] H}
    {ψ : H₀} {φ : H} (h : Tendsto (fun t : ℝ => waveOpFamily U U₀ J t ψ) atBot (𝓝 φ)) :
    waveLimitNeg U U₀ J ψ = φ :=
  tendsto_nhds_unique (tendsto_waveLimitNeg ⟨φ, h⟩) h

/-- The domain of `Ω_+(U, U₀; J)` as a complex submodule of `H₀`. -/
def waveDomainPos (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H) :
    Submodule ℂ H₀ where
  carrier := {ψ | HasWaveLimitPos U U₀ J ψ}
  zero_mem' := ⟨0, by simp [waveOpFamily_apply]⟩
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩
    exact ⟨φ₁ + φ₂, (h₁.add h₂).congr fun t => by simp [map_add]⟩
  smul_mem' := by
    rintro c ψ ⟨φ, h⟩
    exact ⟨c • φ, (h.const_smul c).congr fun t => by simp [map_smul]⟩

/-- The domain of `Ω_-(U, U₀; J)` as a complex submodule of `H₀`. -/
def waveDomainNeg (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H) :
    Submodule ℂ H₀ where
  carrier := {ψ | HasWaveLimitNeg U U₀ J ψ}
  zero_mem' := ⟨0, by simp [waveOpFamily_apply]⟩
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩
    exact ⟨φ₁ + φ₂, (h₁.add h₂).congr fun t => by simp [map_add]⟩
  smul_mem' := by
    rintro c ψ ⟨φ, h⟩
    exact ⟨c • φ, (h.const_smul c).congr fun t => by simp [map_smul]⟩

/-- Uniform equicontinuity implies `waveDomainPos` is closed in `H₀`. -/
theorem isClosed_waveDomainPos (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H) :
    IsClosed (waveDomainPos U U₀ J : Set H₀) := by
  rw [← closure_subset_iff_isClosed]
  intro ψ hψ
  change HasWaveLimitPos U U₀ J ψ
  have hcauchy : Cauchy (Filter.map (fun t : ℝ => waveOpFamily U U₀ J t ψ) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    set δ : ℝ := ε / (3 * (‖J‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨χ, hχ_mem, hχ_dist⟩ := Metric.mem_closure_iff.mp hψ δ hδ
    obtain ⟨φ, hφ⟩ := hχ_mem
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hφ) (ε / 6) (by positivity)
    refine ⟨(fun t : ℝ => waveOpFamily U U₀ J t ψ) '' Set.Ici T,
      Filter.image_mem_map (Filter.Ici_mem_atTop T), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    have h1 : ‖waveOpFamily U U₀ J s ψ - waveOpFamily U U₀ J s χ‖ ≤ ‖J‖ * δ := by
      rw [← map_sub]
      calc ‖waveOpFamily U U₀ J s (ψ - χ)‖ ≤ ‖J‖ * ‖ψ - χ‖ :=
            norm_waveOpFamily_apply_le U U₀ J s (ψ - χ)
        _ = ‖J‖ * dist ψ χ := by rw [dist_eq_norm]
        _ ≤ ‖J‖ * δ := mul_le_mul_of_nonneg_left hχ_dist.le (norm_nonneg J)
    have h2 : ‖waveOpFamily U U₀ J t χ - waveOpFamily U U₀ J t ψ‖ ≤ ‖J‖ * δ := by
      rw [← map_sub]
      calc ‖waveOpFamily U U₀ J t (χ - ψ)‖ ≤ ‖J‖ * ‖χ - ψ‖ :=
            norm_waveOpFamily_apply_le U U₀ J t (χ - ψ)
        _ = ‖J‖ * dist ψ χ := by rw [dist_eq_norm, norm_sub_rev]
        _ ≤ ‖J‖ * δ := mul_le_mul_of_nonneg_left hχ_dist.le (norm_nonneg J)
    have h3 : ‖waveOpFamily U U₀ J s χ - φ‖ < ε / 6 := by
      rw [← dist_eq_norm]; exact hT s hs
    have h4 : ‖φ - waveOpFamily U U₀ J t χ‖ < ε / 6 := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact hT t ht
    have hJδ : ‖J‖ * δ < ε / 3 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith [norm_nonneg J]
    calc ‖waveOpFamily U U₀ J s ψ - waveOpFamily U U₀ J t ψ‖
        = ‖(waveOpFamily U U₀ J s ψ - waveOpFamily U U₀ J s χ) +
            (waveOpFamily U U₀ J s χ - φ) +
            (φ - waveOpFamily U U₀ J t χ) +
            (waveOpFamily U U₀ J t χ - waveOpFamily U U₀ J t ψ)‖ := by congr 1; abel
      _ ≤ ‖waveOpFamily U U₀ J s ψ - waveOpFamily U U₀ J s χ‖ +
            ‖waveOpFamily U U₀ J s χ - φ‖ +
            ‖φ - waveOpFamily U U₀ J t χ‖ +
            ‖waveOpFamily U U₀ J t χ - waveOpFamily U U₀ J t ψ‖ := by
          linarith [norm_add_le
              ((waveOpFamily U U₀ J s ψ - waveOpFamily U U₀ J s χ) +
                (waveOpFamily U U₀ J s χ - φ) + (φ - waveOpFamily U U₀ J t χ))
              (waveOpFamily U U₀ J t χ - waveOpFamily U U₀ J t ψ),
            norm_add_le
              ((waveOpFamily U U₀ J s ψ - waveOpFamily U U₀ J s χ) +
                (waveOpFamily U U₀ J s χ - φ))
              (φ - waveOpFamily U U₀ J t χ),
            norm_add_le
              (waveOpFamily U U₀ J s ψ - waveOpFamily U U₀ J s χ)
              (waveOpFamily U U₀ J s χ - φ)]
      _ < ε := by linarith
  exact CompleteSpace.complete hcauchy

/-- Uniform equicontinuity implies `waveDomainNeg` is closed in `H₀`. -/
theorem isClosed_waveDomainNeg (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H) :
    IsClosed (waveDomainNeg U U₀ J : Set H₀) := by
  let Urev : UnitaryGroup H :=
    ⟨fun t => U (-t), by simp, fun s t => by simp [U.map_add, add_comm],
      fun t => by simp [U.adjoint_eq], fun x => (U.continuous_apply x).comp continuous_neg⟩
  let U₀rev : UnitaryGroup H₀ :=
    ⟨fun t => U₀ (-t), by simp, fun s t => by simp [U₀.map_add, add_comm],
      fun t => by simp [U₀.adjoint_eq], fun x => (U₀.continuous_apply x).comp continuous_neg⟩
  have hset : (waveDomainNeg U U₀ J : Set H₀) = (waveDomainPos Urev U₀rev J : Set H₀) := by
    ext ψ; exact hasWaveLimitNeg_iff_rev U U₀ J ψ
  rw [hset]
  exact isClosed_waveDomainPos Urev U₀rev J

/-- Density criterion: if `HasWaveLimitPos` holds on a dense set, it holds on all of `H₀`. -/
theorem hasWaveLimitPos_all_of_dense {U : UnitaryGroup H} {U₀ : UnitaryGroup H₀} {J : H₀ →L[ℂ] H}
    {S : Set H₀} (hd : Dense S) (hS : ∀ ψ ∈ S, HasWaveLimitPos U U₀ J ψ) (ψ : H₀) :
    HasWaveLimitPos U U₀ J ψ :=
  (isClosed_waveDomainPos U U₀ J).closure_subset_iff.mpr hS (hd ψ)

/-- Density criterion: if `HasWaveLimitNeg` holds on a dense set, it holds on all of `H₀`. -/
theorem hasWaveLimitNeg_all_of_dense {U : UnitaryGroup H} {U₀ : UnitaryGroup H₀} {J : H₀ →L[ℂ] H}
    {S : Set H₀} (hd : Dense S) (hS : ∀ ψ ∈ S, HasWaveLimitNeg U U₀ J ψ) (ψ : H₀) :
    HasWaveLimitNeg U U₀ J ψ :=
  (isClosed_waveDomainNeg U U₀ J).closure_subset_iff.mpr hS (hd ψ)

/-- Bounded linear operator `Ω_+(U, U₀; J)` when `HasWaveLimitPos` holds everywhere. -/
def waveOpPosCLM (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H)
    (hall : ∀ ψ, HasWaveLimitPos U U₀ J ψ) : H₀ →L[ℂ] H :=
  let L : H₀ →ₗ[ℂ] H :=
    { toFun := waveLimitPos U U₀ J
      map_add' := fun ψ₁ ψ₂ =>
        waveLimitPos_eq_of_tendsto
          (((tendsto_waveLimitPos (hall ψ₁)).add (tendsto_waveLimitPos (hall ψ₂))).congr
            fun t => by simp [map_add])
      map_smul' := fun c ψ =>
        waveLimitPos_eq_of_tendsto
          (((tendsto_waveLimitPos (hall ψ)).const_smul c).congr fun t => by simp [map_smul]) }
  L.mkContinuous ‖J‖ fun ψ =>
    le_of_tendsto (tendsto_waveLimitPos (hall ψ)).norm
      (Eventually.of_forall fun t => norm_waveOpFamily_apply_le U U₀ J t ψ)

/-- Bounded linear operator `Ω_-(U, U₀; J)` when `HasWaveLimitNeg` holds everywhere. -/
def waveOpNegCLM (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H)
    (hall : ∀ ψ, HasWaveLimitNeg U U₀ J ψ) : H₀ →L[ℂ] H :=
  let L : H₀ →ₗ[ℂ] H :=
    { toFun := waveLimitNeg U U₀ J
      map_add' := fun ψ₁ ψ₂ =>
        waveLimitNeg_eq_of_tendsto
          (((tendsto_waveLimitNeg (hall ψ₁)).add (tendsto_waveLimitNeg (hall ψ₂))).congr
            fun t => by simp [map_add])
      map_smul' := fun c ψ =>
        waveLimitNeg_eq_of_tendsto
          (((tendsto_waveLimitNeg (hall ψ)).const_smul c).congr fun t => by simp [map_smul]) }
  L.mkContinuous ‖J‖ fun ψ =>
    le_of_tendsto (tendsto_waveLimitNeg (hall ψ)).norm
      (Eventually.of_forall fun t => norm_waveOpFamily_apply_le U U₀ J t ψ)

@[simp]
theorem waveOpPosCLM_apply (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H)
    (hall : ∀ ψ, HasWaveLimitPos U U₀ J ψ) (ψ : H₀) :
    waveOpPosCLM U U₀ J hall ψ = waveLimitPos U U₀ J ψ := rfl

@[simp]
theorem waveOpNegCLM_apply (U : UnitaryGroup H) (U₀ : UnitaryGroup H₀) (J : H₀ →L[ℂ] H)
    (hall : ∀ ψ, HasWaveLimitNeg U U₀ J ψ) (ψ : H₀) :
    waveOpNegCLM U U₀ J hall ψ = waveLimitNeg U U₀ J ψ := rfl

/-- `Ω_+` is an isometry for `J = 1`. -/
theorem norm_waveLimitPos_id {U U₀ : UnitaryGroup H} {ψ : H}
    (h : HasWaveLimitPos U U₀ (1 : H →L[ℂ] H) ψ) :
    ‖waveLimitPos U U₀ (1 : H →L[ℂ] H) ψ‖ = ‖ψ‖ :=
  tendsto_nhds_unique (tendsto_waveLimitPos h).norm
    (tendsto_const_nhds.congr fun t => (norm_waveOpFamily_id U U₀ t ψ).symm)

/-- `Ω_-` is an isometry for `J = 1`. -/
theorem norm_waveLimitNeg_id {U U₀ : UnitaryGroup H} {ψ : H}
    (h : HasWaveLimitNeg U U₀ (1 : H →L[ℂ] H) ψ) :
    ‖waveLimitNeg U U₀ (1 : H →L[ℂ] H) ψ‖ = ‖ψ‖ :=
  tendsto_nhds_unique (tendsto_waveLimitNeg h).norm
    (tendsto_const_nhds.congr fun t => (norm_waveOpFamily_id U U₀ t ψ).symm)

/-- `Ω_+` preserves inner products for `J = 1`. -/
theorem inner_waveLimitPos_id {U U₀ : UnitaryGroup H} {φ ψ : H}
    (hφ : HasWaveLimitPos U U₀ (1 : H →L[ℂ] H) φ)
    (hψ : HasWaveLimitPos U U₀ (1 : H →L[ℂ] H) ψ) :
    ⟪waveLimitPos U U₀ (1 : H →L[ℂ] H) φ, waveLimitPos U U₀ (1 : H →L[ℂ] H) ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  tendsto_nhds_unique ((tendsto_waveLimitPos hφ).inner (tendsto_waveLimitPos hψ))
    (tendsto_const_nhds.congr fun t => (inner_waveOpFamily_id U U₀ t φ ψ).symm)

/-- `Ω_-` preserves inner products for `J = 1`. -/
theorem inner_waveLimitNeg_id {U U₀ : UnitaryGroup H} {φ ψ : H}
    (hφ : HasWaveLimitNeg U U₀ (1 : H →L[ℂ] H) φ)
    (hψ : HasWaveLimitNeg U U₀ (1 : H →L[ℂ] H) ψ) :
    ⟪waveLimitNeg U U₀ (1 : H →L[ℂ] H) φ, waveLimitNeg U U₀ (1 : H →L[ℂ] H) ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  tendsto_nhds_unique ((tendsto_waveLimitNeg hφ).inner (tendsto_waveLimitNeg hψ))
    (tendsto_const_nhds.congr fun t => (inner_waveOpFamily_id U U₀ t φ ψ).symm)

/-- Unitary intertwining and `U₀`-invariance for `Ω_+`. -/
theorem intertwining_waveLimitPos {U : UnitaryGroup H} {U₀ : UnitaryGroup H₀} {J : H₀ →L[ℂ] H}
    (s : ℝ) {ψ : H₀} (h : HasWaveLimitPos U U₀ J ψ) :
    HasWaveLimitPos U U₀ J (U₀ s ψ) ∧
      waveLimitPos U U₀ J (U₀ s ψ) = U s (waveLimitPos U U₀ J ψ) := by
  have hshift : Tendsto (fun t : ℝ => t + s) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop s tendsto_id
  have ht := ((U s).continuous.tendsto _).comp ((tendsto_waveLimitPos h).comp hshift)
  have ht' : Tendsto (fun t : ℝ => waveOpFamily U U₀ J t (U₀ s ψ)) atTop
      (𝓝 (U s (waveLimitPos U U₀ J ψ))) :=
    ht.congr fun t => by
      dsimp only [Function.comp_apply]
      simp only [waveOpFamily_apply, ← U.map_add_apply, ← U₀.map_add_apply]
      congr 2
      ring
  exact ⟨⟨_, ht'⟩, waveLimitPos_eq_of_tendsto ht'⟩

/-- Unitary intertwining and `U₀`-invariance for `Ω_-`. -/
theorem intertwining_waveLimitNeg {U : UnitaryGroup H} {U₀ : UnitaryGroup H₀} {J : H₀ →L[ℂ] H}
    (s : ℝ) {ψ : H₀} (h : HasWaveLimitNeg U U₀ J ψ) :
    HasWaveLimitNeg U U₀ J (U₀ s ψ) ∧
      waveLimitNeg U U₀ J (U₀ s ψ) = U s (waveLimitNeg U U₀ J ψ) := by
  have hshift : Tendsto (fun t : ℝ => t + s) atBot atBot :=
    Filter.tendsto_atBot_add_const_right atBot s tendsto_id
  have ht := ((U s).continuous.tendsto _).comp ((tendsto_waveLimitNeg h).comp hshift)
  have ht' : Tendsto (fun t : ℝ => waveOpFamily U U₀ J t (U₀ s ψ)) atBot
      (𝓝 (U s (waveLimitNeg U U₀ J ψ))) :=
    ht.congr fun t => by
      dsimp only [Function.comp_apply]
      simp only [waveOpFamily_apply, ← U.map_add_apply, ← U₀.map_add_apply]
      congr 2
      ring
  exact ⟨⟨_, ht'⟩, waveLimitNeg_eq_of_tendsto ht'⟩

/-- Resolvent intertwining for `Ω_+` when `Ω_+` exists on all of `H₀` (`Im z > 0`). -/
theorem resolvent_intertwining_pos {U : UnitaryGroup H} {U₀ : UnitaryGroup H₀} {J : H₀ →L[ℂ] H}
    (hall : ∀ ψ, HasWaveLimitPos U U₀ J ψ) (z : ℂ) (hz : 0 < z.im) (ψ : H₀) :
    resolvent (UnitaryGroup.generator U) (UnitaryGroup.generator_isSelfAdjoint U) z
        (ne_of_gt hz) (waveOpPosCLM U U₀ J hall ψ) =
      waveOpPosCLM U U₀ J hall
        (resolvent (UnitaryGroup.generator U₀) (UnitaryGroup.generator_isSelfAdjoint U₀) z
          (ne_of_gt hz) ψ) := by
  rw [UnitaryGroup.resolvent_generator_eq_laplacePos U z hz,
    UnitaryGroup.resolvent_generator_eq_laplacePos U₀ z hz]
  unfold UnitaryGroup.laplacePos
  rw [map_smul]
  congr 1
  set Ω := waveOpPosCLM U U₀ J hall
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (Complex.I * z * (t : ℂ)) • U₀ t ψ)
      (Ioi 0) volume := by
    have hc : Continuous (fun t : ℝ => Complex.exp (Complex.I * z * (t : ℂ)) • U₀ t ψ) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
        (U₀.continuous_apply ψ)
    have hdom := (integrableOn_exp_mul_Ioi (by linarith : -z.im < 0) 0).mul_const ‖ψ‖
    refine hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_exp, U₀.norm_map]
    have hre : (Complex.I * z * (t : ℂ)).re = -z.im * t := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
  have hmap := Ω.integral_comp_comm hint
  rw [← hmap]
  congr 1; funext t
  rw [map_smul, waveOpPosCLM_apply, waveOpPosCLM_apply, (intertwining_waveLimitPos t (hall ψ)).2]

/-- Generator intertwining: `Ω_+` maps `D(H₀)` into `D(H)` and `H (Ω_+ x) = Ω_+ (H₀ x)`. -/
theorem generator_intertwining_pos {U : UnitaryGroup H} {U₀ : UnitaryGroup H₀} {J : H₀ →L[ℂ] H}
    (hall : ∀ ψ, HasWaveLimitPos U U₀ J ψ) (x : (UnitaryGroup.generator U₀).domain) :
    ∃ hmem : waveOpPosCLM U U₀ J hall x.1 ∈ (UnitaryGroup.generator U).domain,
      UnitaryGroup.generator U ⟨waveOpPosCLM U U₀ J hall x.1, hmem⟩ =
        waveOpPosCLM U U₀ J hall (UnitaryGroup.generator U₀ x) := by
  set Ω := waveOpPosCLM U U₀ J hall
  have hlim : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (U t (Ω x.1) - Ω x.1)) (𝓝[≠] 0)
      (𝓝 (-Complex.I • Ω (UnitaryGroup.generator U₀ x))) := by
    have h0 := (Ω.continuous.tendsto _).comp (UnitaryGroup.generator_tendsto U₀ x)
    rw [map_smul] at h0
    refine h0.congr fun t => ?_
    dsimp only [Function.comp_apply]
    rw [map_smul, map_sub]
    congr 2
    change waveLimitPos U U₀ J (U₀ t x.1) = U t (waveLimitPos U U₀ J x.1)
    exact (intertwining_waveLimitPos t (hall x.1)).2
  exact UnitaryGroup.generator_eq_of_tendsto U hlim

/-- **Chain rule** for positive Møller wave operators:
`Ω_+(U₂, U₀; J₂ ∘L J₁) ψ = Ω_+(U₂, U₁; J₂) (Ω_+(U₁, U₀; J₁) ψ)`. -/
theorem chain_rule_pos {U₂ : UnitaryGroup H₂} {U₁ : UnitaryGroup H₁} {U₀ : UnitaryGroup H₀}
    {J₂ : H₁ →L[ℂ] H₂} {J₁ : H₀ →L[ℂ] H₁} {ψ : H₀}
    (h1 : HasWaveLimitPos U₁ U₀ J₁ ψ)
    (h2 : HasWaveLimitPos U₂ U₁ J₂ (waveLimitPos U₁ U₀ J₁ ψ)) :
    HasWaveLimitPos U₂ U₀ (J₂ ∘L J₁) ψ ∧
      waveLimitPos U₂ U₀ (J₂ ∘L J₁) ψ =
        waveLimitPos U₂ U₁ J₂ (waveLimitPos U₁ U₀ J₁ ψ) := by
  set φ₁ := waveLimitPos U₁ U₀ J₁ ψ
  set φ₂ := waveLimitPos U₂ U₁ J₂ φ₁
  have ht : Tendsto (fun t : ℝ => waveOpFamily U₂ U₀ (J₂ ∘L J₁) t ψ) atTop (𝓝 φ₂) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp (tendsto_waveLimitPos h1))
      (ε / (2 * (‖J₂‖ + 1))) (by positivity)
    obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp (tendsto_waveLimitPos h2))
      (ε / 2) (by positivity)
    refine ⟨max T₁ T₂, fun t ht => ?_⟩
    rw [dist_eq_norm]
    have hsplit : waveOpFamily U₂ U₀ (J₂ ∘L J₁) t ψ - φ₂ =
        U₂ (-t) (J₂ (U₁ t (waveOpFamily U₁ U₀ J₁ t ψ - φ₁))) +
          (waveOpFamily U₂ U₁ J₂ t φ₁ - φ₂) := by
      simp only [waveOpFamily_apply, ContinuousLinearMap.comp_apply, map_sub,
        ← U₁.map_add_apply, add_neg_cancel, U₁.map_zero, one_apply_eq_self]
      abel
    rw [hsplit]
    have hb1 : ‖U₂ (-t) (J₂ (U₁ t (waveOpFamily U₁ U₀ J₁ t ψ - φ₁)))‖ < ε / 2 := by
      rw [U₂.norm_map]
      have hJ : ‖J₂ (U₁ t (waveOpFamily U₁ U₀ J₁ t ψ - φ₁))‖ ≤
          ‖J₂‖ * ‖waveOpFamily U₁ U₀ J₁ t ψ - φ₁‖ :=
        (ContinuousLinearMap.le_opNorm J₂ _).trans_eq (by rw [U₁.norm_map])
      have hd := hT₁ t (le_of_max_le_left ht)
      rw [dist_eq_norm] at hd
      calc ‖J₂ (U₁ t (waveOpFamily U₁ U₀ J₁ t ψ - φ₁))‖
          ≤ ‖J₂‖ * ‖waveOpFamily U₁ U₀ J₁ t ψ - φ₁‖ := hJ
        _ ≤ ‖J₂‖ * (ε / (2 * (‖J₂‖ + 1))) := mul_le_mul_of_nonneg_left hd.le (norm_nonneg J₂)
        _ < ε / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            nlinarith [norm_nonneg J₂]
    have hb2 : ‖waveOpFamily U₂ U₁ J₂ t φ₁ - φ₂‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact hT₂ t (le_of_max_le_right ht)
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨⟨φ₂, ht⟩, waveLimitPos_eq_of_tendsto ht⟩

/-- **Adjoint / completeness identity**: if `Ω_+(U, U₀) ψ` and `Ω_+(U₀, U) (Ω_+(U, U₀) ψ)` exist
for `J = 1`, then `Ω_+(U₀, U) (Ω_+(U, U₀) ψ) = ψ`. -/
theorem waveLimitPos_inverse_cancel {U U₀ : UnitaryGroup H} {ψ : H}
    (h1 : HasWaveLimitPos U U₀ (1 : H →L[ℂ] H) ψ)
    (h2 : HasWaveLimitPos U₀ U (1 : H →L[ℂ] H) (waveLimitPos U U₀ (1 : H →L[ℂ] H) ψ)) :
    waveLimitPos U₀ U (1 : H →L[ℂ] H) (waveLimitPos U U₀ (1 : H →L[ℂ] H) ψ) = ψ := by
  have hc := (chain_rule_pos h1 h2).2
  have hself : waveLimitPos U₀ U₀ ((1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H)) ψ = ψ :=
    waveLimitPos_eq_of_tendsto (tendsto_const_nhds.congr fun t => by
      simp [waveOpFamily_apply, ← U₀.map_add_apply])
  exact hc.symm.trans hself

/-- **Orthogonality to bound states**: for any `ψ ∈ continuousSubspace H₀`, the wave limit
`Ω_+(U, U₀) ψ` lies in `continuousSubspace H` (proved via `wiener_cesaro_zero`). -/
theorem waveLimitPos_mem_continuousSubspace {A A₀ : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀)
    {ψ : H} (hψ : ψ ∈ continuousSubspace A₀)
    (h : HasWaveLimitPos (unitaryGroupOfSelfAdjoint A hA) (unitaryGroupOfSelfAdjoint A₀ hA₀)
      (1 : H →L[ℂ] H) ψ) :
    waveLimitPos (unitaryGroupOfSelfAdjoint A hA) (unitaryGroupOfSelfAdjoint A₀ hA₀)
      (1 : H →L[ℂ] H) ψ ∈ continuousSubspace A := by
  set U := unitaryGroupOfSelfAdjoint A hA
  set U₀ := unitaryGroupOfSelfAdjoint A₀ hA₀
  set φ := waveLimitPos U U₀ (1 : H →L[ℂ] H) ψ
  have horth_eig : ∀ (lam : ℝ) (u : H), u ∈ kerSub (shiftOp A (lam : ℂ)) → ⟪u, φ⟫_ℂ = 0 := by
    intro lam u hu
    have heig : ∀ t : ℝ, U t u = Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) • u := by
      intro t
      obtain ⟨⟨u', hu_dom⟩, hu_ker, hu_eq⟩ := hu
      have hu_eq' : u' = u := hu_eq
      subst hu_eq'
      have hAu : A ⟨u', hu_dom⟩ = (lam : ℂ) • u' := by
        have h0 : A ⟨u', hu_dom⟩ - (lam : ℂ) • u' = 0 := hu_ker
        exact sub_eq_zero.mp h0
      have hdu : ∀ s : ℝ, HasDerivAt (fun r => U (-r) (Complex.exp (-Complex.I * (lam : ℂ) *
          (r : ℂ)) • u')) 0 s := by
        intro s
        have h2 : HasDerivAt (fun r : ℝ => U (-r) u') (Complex.I • U (-s) (A ⟨u', hu_dom⟩)) s := by
          have hgen := generator_unitaryGroupOfSelfAdjoint A hA
          have hu_gen : u' ∈ (UnitaryGroup.generator U).domain := hgen.symm ▸ hu_dom
          have hlin := UnitaryGroup.generator_tendsto U ⟨u', hu_gen⟩
          have hval := linearPMap_apply_eq_of_eq hgen hu_gen hu_dom
          rw [hval] at hlin
          have hd0 : HasDerivAt (fun r : ℝ => U r u') (-Complex.I • A ⟨u', hu_dom⟩) 0 := by
            refine hasDerivAt_iff_tendsto_slope_zero.mpr (hlin.congr fun r => ?_)
            simp only [zero_add, U.map_zero, one_apply_eq_self]
            rw [← Complex.coe_smul, Complex.ofReal_inv]
          have hds : HasDerivAt (fun r : ℝ => U r u') (-Complex.I • U (-s) (A ⟨u', hu_dom⟩))
              (-s) := by
            refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
            have hcmp := ((U (-s)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0
            have h1' : HasDerivAt (fun r : ℝ => U (-s + r) u')
                (-Complex.I • U (-s) (A ⟨u', hu_dom⟩)) 0 := by
              have hc := hcmp.congr_of_eventuallyEq
                (Eventually.of_forall fun r => U.map_add_apply (-s) r u')
              simpa [map_smul] using hc
            simpa [slope_def_module] using hasDerivAt_iff_tendsto_slope_zero.mp h1'
          refine (hds.scomp s (hasDerivAt_neg s)).congr_deriv ?_
          change (-1 : ℝ) • (-Complex.I • U (-s) (A ⟨u', hu_dom⟩)) = _
          simp
        have hcomb : (fun r : ℝ => U (-r) (Complex.exp (-Complex.I * (lam : ℂ) * (r : ℂ)) • u')) =
            fun r : ℝ => Complex.exp (-Complex.I * (lam : ℂ) * (r : ℂ)) • U (-r) u' := by
          ext r; rw [map_smul]
        rw [hcomb]
        have hexp_d : HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * (lam : ℂ) * (r : ℂ)))
            ((-Complex.I * (lam : ℂ)) * Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ))) s := by
          have hc : HasDerivAt (fun r : ℝ => -Complex.I * (lam : ℂ) * (r : ℂ))
              (-Complex.I * (lam : ℂ)) s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
              (-Complex.I * (lam : ℂ))
          exact ((Complex.hasDerivAt_exp _).comp s hc).congr_deriv (by ring)
        refine (hexp_d.smul h2).congr_deriv ?_
        rw [hAu, map_smul, smul_smul, smul_smul, ← add_smul]
        convert zero_smul ℂ (U (-s) u') using 2
        ring
      have hconst := is_const_of_deriv_eq_zero (fun s => (hdu s).differentiableAt)
        (fun s => (hdu s).deriv) t 0
      simp only [neg_zero, U.map_zero, one_apply_eq_self, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_smul] at hconst
      have happ := congrArg (U t) hconst
      simpa [← U.map_add_apply, add_neg_cancel, U.map_zero] using happ.symm
    have hnorm_eq : ∀ t : ℝ, ‖⟪u, U₀ t ψ⟫_ℂ‖ = ‖⟪u, U (-t) (U₀ t ψ)⟫_ℂ‖ := fun t => by
      have hstep : ⟪u, U (-t) (U₀ t ψ)⟫_ℂ = ⟪U t u, U₀ t ψ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, U.adjoint_eq, neg_neg]
      rw [hstep, heig t, inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_exp]
      have hre : (-Complex.I * (lam : ℂ) * (t : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_zero, one_mul]
    have htend_norm : Tendsto (fun t : ℝ => ‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2) atTop (𝓝 (‖⟪u, φ⟫_ℂ‖ ^ 2)) :=
      (((tendsto_const_nhds.inner (tendsto_waveLimitPos h)).norm).pow 2).congr fun t => by
        simp only [waveOpFamily_apply, one_apply_eq_self, ← hnorm_eq t]
    have hces : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2) atTop
        (𝓝 (‖⟪u, φ⟫_ℂ‖ ^ 2)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp htend_norm) (ε / 2) (half_pos hε)
      set T₀ : ℝ := max T₁ 0
      set C₀ : ℝ := ∫ t in (0 : ℝ)..T₀, |‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2 - ‖⟪u, φ⟫_ℂ‖ ^ 2|
      refine ⟨max (T₀ + 1) (2 * (C₀ + 1) / ε), fun T hT => ?_⟩
      have hT₀_le : T₀ ≤ T := by linarith [le_of_max_le_left hT]
      have hT_pos : 0 < T := by
        have h1 : T₀ + 1 ≤ T := le_of_max_le_left hT
        have h2 : 0 ≤ T₀ := le_max_right T₁ 0
        linarith
      have hc : Continuous (fun t : ℝ => ‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2) :=
        (((continuous_const.inner (U₀.continuous_apply ψ)).norm).pow 2)
      have hdiff_eq : T⁻¹ * (∫ t in (0 : ℝ)..T, ‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2) - ‖⟪u, φ⟫_ℂ‖ ^ 2 =
          T⁻¹ * ∫ t in (0 : ℝ)..T, (‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2 - ‖⟪u, φ⟫_ℂ‖ ^ 2) := by
        rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 T) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_sub]
        field_simp [hT_pos.ne']
      rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hc.sub (continuous_const (y := ‖⟪u, φ⟫_ℂ‖ ^ 2))).intervalIntegrable (μ := volume) 0 T₀)
        ((hc.sub (continuous_const (y := ‖⟪u, φ⟫_ℂ‖ ^ 2))).intervalIntegrable (μ := volume) T₀ T)
      dsimp only [Pi.sub_apply] at hsplit
      have hbd1 : |∫ t in (0 : ℝ)..T₀, (‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2 - ‖⟪u, φ⟫_ℂ‖ ^ 2)| ≤ C₀ :=
        intervalIntegral.abs_integral_le_integral_abs (le_max_right T₁ 0)
      have hbd2 : |∫ t in T₀..T, (‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2 - ‖⟪u, φ⟫_ℂ‖ ^ 2)| ≤ (ε / 2) * T := by
        calc |∫ t in T₀..T, (‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2 - ‖⟪u, φ⟫_ℂ‖ ^ 2)|
            ≤ ∫ t in T₀..T, |‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2 - ‖⟪u, φ⟫_ℂ‖ ^ 2| :=
              intervalIntegral.abs_integral_le_integral_abs hT₀_le
          _ ≤ ∫ _ in T₀..T, (ε / 2) :=
              intervalIntegral.integral_mono_on hT₀_le
                (((hc.sub continuous_const).abs).intervalIntegrable T₀ T)
                intervalIntegrable_const fun t ht => by
                  have := hT₁ t ((le_max_left T₁ 0).trans ht.1)
                  rw [Real.dist_eq] at this; exact this.le
          _ = (ε / 2) * (T - T₀) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ (ε / 2) * T :=
              mul_le_mul_of_nonneg_left (by linarith [le_max_right T₁ 0]) (by linarith)
      have hbd_tot : |∫ t in (0 : ℝ)..T, (‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2 - ‖⟪u, φ⟫_ℂ‖ ^ 2)| ≤
          C₀ + (ε / 2) * T := by
        rw [← hsplit]; exact (abs_add_le _ _).trans (add_le_add hbd1 hbd2)
      have hC_lt : T⁻¹ * C₀ < ε / 2 := by
        have hT2 : 2 * (C₀ + 1) / ε ≤ T := le_of_max_le_right hT
        have hC_nn : 0 ≤ C₀ := intervalIntegral.integral_nonneg (le_max_right T₁ 0) fun _ _ =>
          abs_nonneg _
        rw [inv_mul_lt_iff₀ hT_pos]
        have := (div_le_iff₀ hε).mp hT2
        linarith
      calc T⁻¹ * |∫ t in (0 : ℝ)..T, (‖⟪u, U₀ t ψ⟫_ℂ‖ ^ 2 - ‖⟪u, φ⟫_ℂ‖ ^ 2)|
          ≤ T⁻¹ * (C₀ + (ε / 2) * T) := mul_le_mul_of_nonneg_left hbd_tot (by positivity)
        _ = T⁻¹ * C₀ + ε / 2 := by rw [mul_add]; field_simp [hT_pos.ne']
        _ < ε := by linarith
    have hzero := tendsto_nhds_unique hces (wiener_cesaro_zero A₀ hA₀ hψ u)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg ⟪u, φ⟫_ℂ])
  change φ ∈ (purePointSubspace A)ᗮ
  rw [Submodule.mem_orthogonal]
  have hsub : (⨆ lam : ℝ, kerSub (shiftOp A (lam : ℂ))) ≤
      (Submodule.span ℂ {φ})ᗮ := by
    refine iSup_le fun lam u hu => ?_
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [inner_smul_left, ← inner_conj_symm φ u, horth_eig lam u hu, map_zero, mul_zero]
  have hcl : (purePointSubspace A : Set H) ⊆ ((Submodule.span ℂ {φ})ᗮ : Set H) :=
    closure_minimal hsub (Submodule.isClosed_orthogonal (Submodule.span ℂ {φ}))
  intro u hu
  have this : u ∈ (Submodule.span ℂ {φ})ᗮ := hcl hu
  rw [Submodule.mem_orthogonal] at this
  exact inner_eq_zero_symm.mp (this φ (Submodule.mem_span_singleton_self φ))

end AbstractWave

end BotgeQuantum3Lean.Scattering
