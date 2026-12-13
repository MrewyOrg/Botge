/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3DOSReflection

/-!
# D-Dimensional Torus Partition Trace Identity and Iterated Transfer Kernel

Proves the exact periodic torus partition trace identity `su3d_torus_partition_eq_transfer_trace`
and iterated transfer-operator integral representation `su3dTransferOp_pow_apply_ae` in spacetime
dimension `D = d + 1`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped ENNReal

/-! ### Torus Link/Plaquette Decomposition into Spatial Slices and Temporal Slabs -/

private def siteCons {d T : ℕ} {L_s : Fin d → ℕ}
    (t : Fin (T + 1)) (xs : SiteD d L_s) : SiteD (d + 1) (Fin.cons (T + 1) L_s) :=
  Fin.cons t xs

private def siteHead {d T : ℕ} {L_s : Fin d → ℕ}
    (x : SiteD (d + 1) (Fin.cons (T + 1) L_s)) : Fin (T + 1) :=
  Fin.cast rfl (x 0)

private def siteTail {d T : ℕ} {L_s : Fin d → ℕ}
    (x : SiteD (d + 1) (Fin.cons (T + 1) L_s)) : SiteD d L_s :=
  fun i => Fin.cast rfl (x i.succ)

@[simp]
private theorem siteHead_siteCons {d T : ℕ} {L_s : Fin d → ℕ}
    (t : Fin (T + 1)) (xs : SiteD d L_s) :
    siteHead (siteCons t xs) = t :=
  Fin.ext rfl

@[simp]
private theorem siteTail_siteCons {d T : ℕ} {L_s : Fin d → ℕ}
    (t : Fin (T + 1)) (xs : SiteD d L_s) :
    siteTail (siteCons t xs) = xs :=
  funext fun _ => Fin.ext rfl

@[simp]
private theorem siteCons_head_tail {d T : ℕ} {L_s : Fin d → ℕ}
    (x : SiteD (d + 1) (Fin.cons (T + 1) L_s)) :
    siteCons (siteHead x) (siteTail x) = x :=
  funext fun μ => Fin.cases (Fin.ext rfl) (fun _ => Fin.ext rfl) μ

/-- Index equivalence separating `(T + 1) × LinkD` (spatial links) and `(T + 1) × SiteD`
(temporal links) inside `LinkD (d + 1) (Fin.cons (T + 1) L_s)`. -/
private def linkDSuccEquiv (d T : ℕ) (L_s : Fin d → ℕ) :
    LinkD (d + 1) (Fin.cons (T + 1) L_s) ≃
      (Fin (T + 1) × LinkD d L_s) ⊕ (Fin (T + 1) × SiteD d L_s) where
  toFun e := Fin.cases (Sum.inr (siteHead e.1, siteTail e.1))
    (fun i => Sum.inl (siteHead e.1, (siteTail e.1, i))) e.2
  invFun s :=
    match s with
    | Sum.inl (t, (xs, i)) => (siteCons t xs, i.succ)
    | Sum.inr (t, xs) => (siteCons t xs, 0)
  left_inv e := by
    rcases e with ⟨x, μ⟩
    refine Fin.cases ?_ ?_ μ
    · exact Prod.ext (siteCons_head_tail x) rfl
    · intro i; exact Prod.ext (siteCons_head_tail x) rfl
  right_inv s := by
    rcases s with ⟨t, ⟨xs, i⟩⟩ | ⟨t, xs⟩
    · exact congrArg Sum.inl (Prod.ext (siteHead_siteCons t xs)
        (Prod.ext (siteTail_siteCons t xs) rfl))
    · exact congrArg Sum.inr (Prod.ext (siteHead_siteCons t xs) (siteTail_siteCons t xs))

private theorem stepSucc_cons_zero {d T : ℕ} {L_s : Fin d → ℕ}
    (t : Fin (T + 1)) (xs : SiteD d L_s) :
    stepSucc (L := Fin.cons (T + 1) L_s) (siteCons t xs) 0 =
      siteCons (finWrapSucc t) xs := by
  funext α
  refine Fin.cases ?_ ?_ α
  · apply Fin.ext
    change (stepSucc (L := Fin.cons (T + 1) L_s) (siteCons t xs) 0 0).1 = (finWrapSucc t).1
    rw [stepSucc_apply_same]
    rfl
  · intro i
    apply Fin.ext
    change (stepSucc (L := Fin.cons (T + 1) L_s) (siteCons t xs) 0 i.succ).1 = (xs i).1
    rw [stepSucc_apply_ne (siteCons t xs) (Fin.succ_ne_zero i)]
    rfl

private theorem stepSucc_cons_succ {d T : ℕ} {L_s : Fin d → ℕ}
    (t : Fin (T + 1)) (xs : SiteD d L_s) (i : Fin d) :
    stepSucc (L := Fin.cons (T + 1) L_s) (siteCons t xs) i.succ =
      siteCons t (stepSucc xs i) := by
  funext α
  refine Fin.cases ?_ ?_ α
  · apply Fin.ext
    change (stepSucc (L := Fin.cons (T + 1) L_s) (siteCons t xs) i.succ 0).1 = t.1
    rw [stepSucc_apply_ne (siteCons t xs) (Fin.succ_ne_zero i).symm]
    rfl
  · intro j
    apply Fin.ext
    change (stepSucc (L := Fin.cons (T + 1) L_s) (siteCons t xs) i.succ j.succ).1 =
      (stepSucc xs i j).1
    by_cases h : j = i
    · subst h
      rw [stepSucc_apply_same, stepSucc_apply_same]
      rfl
    · rw [stepSucc_apply_ne (siteCons t xs) (mt Fin.succ_inj.mp h), stepSucc_apply_ne xs h]
      rfl

private def elecPlaqEquiv (d T : ℕ) (L_s : Fin d → ℕ) :
    { p : PlaqD (d + 1) (Fin.cons (T + 1) L_s) // p.2.1.1.1 = 0 } ≃
      Fin (T + 1) × LinkD d L_s where
  toFun p :=
    let x := p.1.1
    let ν := p.1.2.1.2
    let hμν : p.1.2.1.1.1 < ν.1 := p.1.2.2
    let h0 : p.1.2.1.1.1 = 0 := p.2
    let i : Fin d := ⟨ν.1 - 1, by
      have hlt : ν.1 < d + 1 := ν.2; omega⟩
    (siteHead x, (siteTail x, i))
  invFun q :=
    ⟨(siteCons q.1 q.2.1, ⟨(0, q.2.2.succ), Fin.succ_pos q.2.2⟩), rfl⟩
  left_inv p := by
    rcases p with ⟨⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩, hp⟩
    refine Subtype.ext (Prod.ext (siteCons_head_tail x) (Subtype.ext (Prod.ext ?_ ?_)))
    · exact Fin.ext hp.symm
    · apply Fin.ext
      have hlt : μ.1 < ν.1 := hμν
      have h0 : μ.1 = 0 := hp
      change ν.1 - 1 + 1 = ν.1
      omega
  right_inv q := by
    rcases q with ⟨t, ⟨xs, i⟩⟩
    exact Prod.ext (siteHead_siteCons t xs) (Prod.ext (siteTail_siteCons t xs) rfl)

private def magPlaqEquiv (d T : ℕ) (L_s : Fin d → ℕ) :
    { p : PlaqD (d + 1) (Fin.cons (T + 1) L_s) // 0 < p.2.1.1.1 } ≃
      Fin (T + 1) × PlaqD d L_s where
  toFun p :=
    let x := p.1.1
    let μ := p.1.2.1.1
    let ν := p.1.2.1.2
    let h0 : 0 < μ.1 := p.2
    let hμν : μ.1 < ν.1 := p.1.2.2
    let i : Fin d := ⟨μ.1 - 1, by have : μ.1 < d + 1 := μ.2; omega⟩
    let j : Fin d := ⟨ν.1 - 1, by have : ν.1 < d + 1 := ν.2; omega⟩
    (siteHead x, (siteTail x, ⟨(i, j), by change μ.1 - 1 < ν.1 - 1; omega⟩))
  invFun q :=
    ⟨(siteCons q.1 q.2.1, ⟨(q.2.2.1.1.succ, q.2.2.1.2.succ), Nat.succ_lt_succ q.2.2.2⟩),
      Nat.succ_pos _⟩
  left_inv p := by
    rcases p with ⟨⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩, hp⟩
    refine Subtype.ext (Prod.ext (siteCons_head_tail x) (Subtype.ext (Prod.ext ?_ ?_)))
    · apply Fin.ext
      have h0 : 0 < μ.1 := hp
      change μ.1 - 1 + 1 = μ.1
      omega
    · apply Fin.ext
      have h0 : 0 < μ.1 := hp
      have hlt : μ.1 < ν.1 := hμν
      change ν.1 - 1 + 1 = ν.1
      omega
  right_inv q := by
    rcases q with ⟨t, ⟨xs, ⟨⟨i, j⟩, hij⟩⟩⟩
    exact Prod.ext (siteHead_siteCons t xs) (Prod.ext (siteTail_siteCons t xs) rfl)

private noncomputable def assembleConfigD {d T : ℕ} {L_s : Fin d → ℕ}
    (u : Fin (T + 1) → LinkConfigD d L_s) (w : Fin (T + 1) → GaugeTransformD d L_s) :
    LinkConfigD (d + 1) (Fin.cons (T + 1) L_s) :=
  fun e => Fin.cases (motive := fun _ => SU3)
    (w (siteHead e.1) (siteTail e.1))
    (fun i => u (siteHead e.1) (siteTail e.1, i)) e.2

@[simp]
private theorem assembleConfigD_zero {d T : ℕ} {L_s : Fin d → ℕ}
    (u : Fin (T + 1) → LinkConfigD d L_s) (w : Fin (T + 1) → GaugeTransformD d L_s)
    (t : Fin (T + 1)) (xs : SiteD d L_s) :
    assembleConfigD u w (siteCons t xs, 0) = w t xs := by
  simp [assembleConfigD]

@[simp]
private theorem assembleConfigD_succ {d T : ℕ} {L_s : Fin d → ℕ}
    (u : Fin (T + 1) → LinkConfigD d L_s) (w : Fin (T + 1) → GaugeTransformD d L_s)
    (t : Fin (T + 1)) (xs : SiteD d L_s) (i : Fin d) :
    assembleConfigD u w (siteCons t xs, i.succ) = u t (xs, i) := by
  simp [assembleConfigD]

private theorem electricActionD_assemble {d T : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (u : Fin (T + 1) → LinkConfigD d L_s) (w : Fin (T + 1) → GaugeTransformD d L_s) :
    electricActionD β (assembleConfigD u w) =
      ∑ t : Fin (T + 1), ∑ e : LinkD d L_s,
        β * (1 - (1 / 3 : ℝ) *
          (gaugeActD (w t) (u (finWrapSucc t)) e * (u t e)⁻¹).mat.trace.re) := by
  unfold electricActionD
  rw [Finset.mul_sum]
  let s := Finset.univ.filter (fun p : PlaqD (d + 1) (Fin.cons (T + 1) L_s) => p.2.1.1.1 = 0)
  have hcoe : (∑ p ∈ s, β * (1 - (1 / 3 : ℝ) *
      (plaquetteD (assembleConfigD u w) p).mat.trace.re)) =
      ∑ p : s, β * (1 - (1 / 3 : ℝ) *
        (plaquetteD (assembleConfigD u w) p.1).mat.trace.re) :=
    (Finset.sum_coe_sort s _).symm
  rw [hcoe]
  let eSub : ↥s ≃ { p : PlaqD (d + 1) (Fin.cons (T + 1) L_s) // p.2.1.1.1 = 0 } :=
    Equiv.subtypeEquivRight (fun _ => by simp [s])
  rw [Fintype.sum_equiv (eSub.trans (elecPlaqEquiv d T L_s)) _ (fun q : Fin (T + 1) × LinkD d L_s =>
    β * (1 - (1 / 3 : ℝ) *
      (gaugeActD (w q.1) (u (finWrapSucc q.1)) q.2 * (u q.1 q.2)⁻¹).mat.trace.re)) fun p => by
    let p' : { p : PlaqD (d + 1) (Fin.cons (T + 1) L_s) // p.2.1.1.1 = 0 } := eSub p
    have hp := (elecPlaqEquiv d T L_s).symm_apply_apply p'
    set q := elecPlaqEquiv d T L_s p'
    have hpeq : p.1 = (siteCons q.1 q.2.1, ⟨(0, q.2.2.succ), Fin.succ_pos q.2.2⟩) :=
      congrArg Subtype.val hp.symm
    change β * (1 - (1 / 3 : ℝ) * (plaquetteD (assembleConfigD u w) p.1).mat.trace.re) = _
    rw [hpeq]
    unfold plaquetteD gaugeActD
    dsimp only
    rw [stepSucc_cons_zero, stepSucc_cons_succ, assembleConfigD_zero, assembleConfigD_succ,
      assembleConfigD_zero, assembleConfigD_succ]
    rfl]
  exact Fintype.sum_prod_type _

private theorem magneticActionD_assemble {d T : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (u : Fin (T + 1) → LinkConfigD d L_s) (w : Fin (T + 1) → GaugeTransformD d L_s) :
    magneticActionD β (assembleConfigD u w) =
      ∑ t : Fin (T + 1), wilsonActionD β (u t) := by
  unfold magneticActionD
  rw [Finset.mul_sum]
  let s := Finset.univ.filter (fun p : PlaqD (d + 1) (Fin.cons (T + 1) L_s) => 0 < p.2.1.1.1)
  have hcoe : (∑ p ∈ s, β * (1 - (1 / 3 : ℝ) *
      (plaquetteD (assembleConfigD u w) p).mat.trace.re)) =
      ∑ p : s, β * (1 - (1 / 3 : ℝ) *
        (plaquetteD (assembleConfigD u w) p.1).mat.trace.re) :=
    (Finset.sum_coe_sort s _).symm
  rw [hcoe]
  let eSub : ↥s ≃ { p : PlaqD (d + 1) (Fin.cons (T + 1) L_s) // 0 < p.2.1.1.1 } :=
    Equiv.subtypeEquivRight (fun _ => by simp [s])
  rw [Fintype.sum_equiv (eSub.trans (magPlaqEquiv d T L_s)) _ (fun q : Fin (T + 1) × PlaqD d L_s =>
    β * (1 - (1 / 3 : ℝ) * (plaquetteD (u q.1) q.2).mat.trace.re)) fun p => by
    let p' : { p : PlaqD (d + 1) (Fin.cons (T + 1) L_s) // 0 < p.2.1.1.1 } := eSub p
    have hp := (magPlaqEquiv d T L_s).symm_apply_apply p'
    set q := magPlaqEquiv d T L_s p'
    have hpeq : p.1 =
        (siteCons q.1 q.2.1, ⟨(q.2.2.1.1.succ, q.2.2.1.2.succ), Nat.succ_lt_succ q.2.2.2⟩) :=
      congrArg Subtype.val hp.symm
    change β * (1 - (1 / 3 : ℝ) * (plaquetteD (assembleConfigD u w) p.1).mat.trace.re) = _
    rw [hpeq]
    unfold plaquetteD
    dsimp only
    rw [stepSucc_cons_succ, stepSucc_cons_succ, assembleConfigD_succ, assembleConfigD_succ,
      assembleConfigD_succ, assembleConfigD_succ]
    rfl]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold wilsonActionD
  rw [Finset.mul_sum]

private theorem measurePreserving_uncurry {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (μ : Measure SU3) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (g : ι₁ → ι₂ → SU3) (p : ι₁ × ι₂) => g p.1 p.2)
      (Measure.pi fun _ : ι₁ => Measure.pi fun _ : ι₂ => μ)
      (Measure.pi fun _ : ι₁ × ι₂ => μ) := by
  let uncurry : (ι₁ → ι₂ → SU3) → (ι₁ × ι₂ → SU3) := fun g p => g p.1 p.2
  have hm : Measurable uncurry := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hm, (Measure.pi_eq fun E hE => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hE)]
  have hpre : uncurry ⁻¹' (Set.univ.pi E) =
      Set.univ.pi fun i₁ => Set.univ.pi fun i₂ => E (i₁, i₂) := by
    ext g; simp [uncurry, Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine (Finset.prod_congr rfl fun i₁ _ => Measure.pi_pi _ _).trans ?_
  exact (Fintype.prod_prod_type fun p : ι₁ × ι₂ => μ (E p)).symm

private theorem measurePreserving_linkDSucc {d T : ℕ} (L_s : Fin d → ℕ) :
    MeasurePreserving (fun (U : LinkConfigD (d + 1) (Fin.cons (T + 1) L_s)) =>
        ((fun (t : Fin (T + 1)) (e : LinkD d L_s) => U (siteCons t e.1, e.2.succ)),
         (fun (t : Fin (T + 1)) (x : SiteD d L_s) => U (siteCons t x, 0))))
      (linkHaarD (d + 1) (Fin.cons (T + 1) L_s))
      ((Measure.pi fun _ : Fin (T + 1) => linkHaarD d L_s).prod
        (Measure.pi fun _ : Fin (T + 1) => gaugeHaarD d L_s)) := by
  let eqIdx := (linkDSuccEquiv d T L_s).symm
  let φ0 : LinkConfigD (d + 1) (Fin.cons (T + 1) L_s) ≃ᵐ
      (((Fin (T + 1) × LinkD d L_s) ⊕ (Fin (T + 1) × SiteD d L_s)) → SU3) :=
    (MeasurableEquiv.piCongrLeft (fun _ => SU3) eqIdx).symm
  have hmp0 : MeasurePreserving φ0 (linkHaarD (d + 1) (Fin.cons (T + 1) L_s))
      (Measure.pi fun _ : (Fin (T + 1) × LinkD d L_s) ⊕ (Fin (T + 1) × SiteD d L_s) => su3Haar) :=
    (measurePreserving_piCongrLeft
      (fun _ : LinkD (d + 1) (Fin.cons (T + 1) L_s) => su3Haar) eqIdx).symm
  let φ1 := MeasurableEquiv.sumPiEquivProdPi
    (fun _ : (Fin (T + 1) × LinkD d L_s) ⊕ (Fin (T + 1) × SiteD d L_s) => SU3)
  have hmp1 : MeasurePreserving φ1
      (Measure.pi fun _ => su3Haar)
      ((Measure.pi fun _ : Fin (T + 1) × LinkD d L_s => su3Haar).prod
        (Measure.pi fun _ : Fin (T + 1) × SiteD d L_s => su3Haar)) :=
    measurePreserving_sumPiEquivProdPi _
  let cU : ((Fin (T + 1) × LinkD d L_s) → SU3) ≃ᵐ (Fin (T + 1) → LinkConfigD d L_s) :=
    MeasurableEquiv.curry (Fin (T + 1)) (LinkD d L_s) SU3
  let cW : ((Fin (T + 1) × SiteD d L_s) → SU3) ≃ᵐ (Fin (T + 1) → GaugeTransformD d L_s) :=
    MeasurableEquiv.curry (Fin (T + 1)) (SiteD d L_s) SU3
  have hmp_u : MeasurePreserving cU (Measure.pi fun _ => su3Haar)
      (Measure.pi fun _ : Fin (T + 1) => linkHaarD d L_s) := by
    have hinv := measurePreserving_uncurry (ι₁ := Fin (T + 1)) (ι₂ := LinkD d L_s) su3Haar
    exact ⟨cU.measurable, by
      rw [← hinv.map_eq, Measure.map_map cU.measurable hinv.measurable]
      have hid : (cU ∘ fun (g : Fin (T + 1) → LinkConfigD d L_s) (p : Fin (T + 1) × LinkD d L_s) =>
          g p.1 p.2) = id := funext fun g => funext fun t => funext fun e => rfl
      rw [hid, Measure.map_id]
      rfl⟩
  have hmp_w : MeasurePreserving cW (Measure.pi fun _ => su3Haar)
      (Measure.pi fun _ : Fin (T + 1) => gaugeHaarD d L_s) := by
    have hinv := measurePreserving_uncurry (ι₁ := Fin (T + 1)) (ι₂ := SiteD d L_s) su3Haar
    exact ⟨cW.measurable, by
      rw [← hinv.map_eq, Measure.map_map cW.measurable hinv.measurable]
      have hid : (cW ∘ fun (g : Fin (T + 1) → GaugeTransformD d L_s)
          (p : Fin (T + 1) × SiteD d L_s) => g p.1 p.2) = id :=
        funext fun g => funext fun t => funext fun x => rfl
      rw [hid, Measure.map_id]
      rfl⟩
  have hfin : (fun (U : LinkConfigD (d + 1) (Fin.cons (T + 1) L_s)) =>
      ((fun (t : Fin (T + 1)) (e : LinkD d L_s) => U (siteCons t e.1, e.2.succ)),
       (fun (t : Fin (T + 1)) (x : SiteD d L_s) => U (siteCons t x, 0)))) =
      (fun p => (cU p.1, cW p.2)) ∘ φ1 ∘ φ0 := by
    funext U
    refine Prod.ext (funext fun t => funext fun e => ?_) (funext fun t => funext fun x => ?_)
    · rfl
    · rfl
  rw [hfin]
  exact (hmp_u.prod hmp_w).comp (hmp1.comp hmp0)

private theorem assembleConfigD_split {d T : ℕ} {L_s : Fin d → ℕ}
    (U : LinkConfigD (d + 1) (Fin.cons (T + 1) L_s)) :
    assembleConfigD
      (fun (t : Fin (T + 1)) (e : LinkD d L_s) => U (siteCons t e.1, e.2.succ))
      (fun (t : Fin (T + 1)) (x : SiteD d L_s) => U (siteCons t x, 0)) = U := by
  funext ⟨x, μ⟩
  refine Fin.cases ?_ ?_ μ
  · change U (siteCons (siteHead x) (siteTail x), 0) = U (x, 0)
    rw [siteCons_head_tail]
  · intro i
    change U (siteCons (siteHead x) (siteTail x), i.succ) = U (x, i.succ)
    rw [siteCons_head_tail]

/-! ### Iterated Transfer Kernel and Torus Partition Trace Identity -/

/-- Iterated `D`-dimensional transfer kernel `K_D^{(n)}(β; u, v)` for `n` steps (`1 ≤ n`). -/
noncomputable def su3dIterKernel (d : ℕ) (L_s : Fin d → ℕ) (n : ℕ) (β : ℝ) :
    LinkConfigD d L_s → LinkConfigD d L_s → ℝ :=
  match n with
  | 0 => fun _ _ => 1
  | 1 => su3dTransferKernel β
  | k + 2 => fun u v =>
      ∫ z : LinkConfigD d L_s,
        su3dIterKernel d L_s (k + 1) β u z * su3dTransferKernel β z v ∂linkHaarD d L_s

/-- Trace `Tr(T_D^n) = ∫ K_D^{(n)}(β; u, u) dμ(u)` on `linkHaarD d L_s`. -/
noncomputable def su3dIterKernelTrace (d : ℕ) (L_s : Fin d → ℕ) (n : ℕ) (β : ℝ) : ℝ :=
  ∫ u : LinkConfigD d L_s, su3dIterKernel d L_s n β u u ∂linkHaarD d L_s

private noncomputable def kernelExpRate (d : ℕ) (L_s : Fin d → ℕ) (β : ℝ) : ℝ :=
  2 * |β| * (Fintype.card (PlaqD d L_s) : ℝ) + |β| * (Fintype.card (LinkD d L_s) : ℝ)

private theorem su3dIterKernel_pos_and_le (d : ℕ) (L_s : Fin d → ℕ) (β : ℝ) :
    ∀ (n : ℕ) (u v : LinkConfigD d L_s),
      0 ≤ su3dIterKernel d L_s n β u v ∧
        su3dIterKernel d L_s n β u v ≤ Real.exp ((n : ℝ) * kernelExpRate d L_s β)
  | 0, u, v => by dsimp [su3dIterKernel]; exact ⟨by norm_num, by simp⟩
  | 1, u, v => by
      dsimp [su3dIterKernel]
      refine ⟨(su3dTransferKernel_pos β u v).le, ?_⟩
      simpa [kernelExpRate] using su3dTransferKernel_le β u v
  | k + 2, u, v => by
      dsimp only [su3dIterKernel]
      have hlo : ∀ z, 0 ≤ su3dIterKernel d L_s (k + 1) β u z * su3dTransferKernel β z v := fun z =>
        mul_nonneg (su3dIterKernel_pos_and_le d L_s β (k + 1) u z).1
          (su3dTransferKernel_pos β z v).le
      have hhi : ∀ z, su3dIterKernel d L_s (k + 1) β u z * su3dTransferKernel β z v ≤
          Real.exp (((k + 2 : ℕ) : ℝ) * kernelExpRate d L_s β) := fun z => by
        have ih := (su3dIterKernel_pos_and_le d L_s β (k + 1) u z).2
        have h1 : su3dTransferKernel β z v ≤ Real.exp (kernelExpRate d L_s β) :=
          su3dTransferKernel_le β z v
        have hm := mul_le_mul ih h1 (su3dTransferKernel_pos β z v).le (Real.exp_pos _).le
        rw [← Real.exp_add] at hm
        have hadd : ((k + 1 : ℕ) : ℝ) * kernelExpRate d L_s β + kernelExpRate d L_s β =
            ((k + 2 : ℕ) : ℝ) * kernelExpRate d L_s β := by
          push_cast; ring
        rwa [hadd] at hm
      refine ⟨integral_nonneg hlo, ?_⟩
      have hconst : (∫ _z : LinkConfigD d L_s,
          Real.exp (((k + 2 : ℕ) : ℝ) * kernelExpRate d L_s β) ∂linkHaarD d L_s) =
          Real.exp (((k + 2 : ℕ) : ℝ) * kernelExpRate d L_s β) := by simp [Measure.real]
      rw [← hconst]
      exact integral_mono_of_nonneg (ae_of_all _ hlo) (integrable_const _) (ae_of_all _ hhi)

private theorem continuous_su3dTransferKernel_comp {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    {X : Type*} [TopologicalSpace X] {f g : X → LinkConfigD d L_s}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => su3dTransferKernel β (f x) (g x)) := by
  simpa only [Function.comp_def] using (continuous_su3dTransferKernel β).comp (hf.prodMk hg)

theorem continuous_su3dIterKernel (d : ℕ) (L_s : Fin d → ℕ) (n : ℕ) (β : ℝ) :
    Continuous (fun p : LinkConfigD d L_s × LinkConfigD d L_s =>
      su3dIterKernel d L_s n β p.1 p.2) := by
  induction n with
  | zero => exact continuous_const
  | succ k ih =>
    cases k with
    | zero => exact continuous_su3dTransferKernel β
    | succ m =>
      let M : ℝ := Real.exp (((m + 2 : ℕ) : ℝ) * kernelExpRate d L_s β)
      let F : (LinkConfigD d L_s × LinkConfigD d L_s) → LinkConfigD d L_s → ℝ := fun p z =>
        su3dIterKernel d L_s (m + 1) β p.1 z * su3dTransferKernel β z p.2
      have h1 : Continuous (fun q : (LinkConfigD d L_s × LinkConfigD d L_s) ×
          LinkConfigD d L_s => su3dIterKernel d L_s (m + 1) β q.1.1 q.2) := by
        simpa only [Function.comp_def] using
          ih.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have h2 : Continuous (fun q : (LinkConfigD d L_s × LinkConfigD d L_s) ×
          LinkConfigD d L_s => su3dTransferKernel β q.2 q.1.2) :=
        continuous_su3dTransferKernel_comp β continuous_snd (continuous_snd.comp continuous_fst)
      have hF_cont_all : Continuous (fun q : (LinkConfigD d L_s × LinkConfigD d L_s) ×
          LinkConfigD d L_s => F q.1 q.2) := h1.mul h2
      have hF_meas : ∀ p, AEStronglyMeasurable (F p) (linkHaarD d L_s) := fun p =>
        (hF_cont_all.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hF_cont : ∀ z, Continuous (fun p => F p z) := fun z =>
        hF_cont_all.comp (continuous_id.prodMk continuous_const)
      refine continuous_of_dominated hF_meas (fun p => ae_of_all _ fun z => ?_)
        (integrable_const M) (ae_of_all _ hF_cont)
      rw [Real.norm_eq_abs, abs_mul]
      have h1b := su3dIterKernel_pos_and_le d L_s β (m + 1) p.1 z
      have h2b : su3dTransferKernel β z p.2 ≤ Real.exp (kernelExpRate d L_s β) :=
        su3dTransferKernel_le β z p.2
      rw [abs_of_nonneg h1b.1, abs_of_pos (su3dTransferKernel_pos β z p.2)]
      have hm := mul_le_mul h1b.2 h2b (su3dTransferKernel_pos β z p.2).le (Real.exp_pos _).le
      rw [← Real.exp_add] at hm
      have hadd : ((m + 1 : ℕ) : ℝ) * kernelExpRate d L_s β + kernelExpRate d L_s β =
          ((m + 2 : ℕ) : ℝ) * kernelExpRate d L_s β := by push_cast; ring
      rwa [hadd] at hm

private noncomputable def openChain {X : Type*} (K : X → X → ℝ) :
    (k : ℕ) → X → (Fin k → X) → X → ℝ
  | 0 => fun a _ b => K a b
  | k + 1 => fun a v b =>
      openChain K k a (Fin.init v) (v (Fin.last k)) * K (v (Fin.last k)) b

private theorem continuous_openChain_joint {X : Type*} [TopologicalSpace X] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2)) (k : ℕ) :
    Continuous (fun q : (X × (Fin k → X)) × X => openChain K k q.1.1 q.1.2 q.2) := by
  induction k with
  | zero => exact hK.comp (continuous_fst.comp continuous_fst |>.prodMk continuous_snd)
  | succ k ih =>
    have hinit : Continuous (fun q : (X × (Fin (k + 1) → X)) × X => Fin.init q.1.2) :=
      continuous_pi fun i =>
        (continuous_apply i.castSucc).comp (continuous_snd.comp continuous_fst)
    have hlast : Continuous (fun q : (X × (Fin (k + 1) → X)) × X => q.1.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp (continuous_snd.comp continuous_fst)
    have ha : Continuous (fun q : (X × (Fin (k + 1) → X)) × X => q.1.1) :=
      continuous_fst.comp continuous_fst
    have h1 : Continuous (fun q : (X × (Fin (k + 1) → X)) × X =>
        openChain K k q.1.1 (Fin.init q.1.2) (q.1.2 (Fin.last k))) :=
      ih.comp ((ha.prodMk hinit).prodMk hlast)
    have h2 : Continuous (fun q : (X × (Fin (k + 1) → X)) × X =>
        K (q.1.2 (Fin.last k)) q.2) :=
      hK.comp (hlast.prodMk continuous_snd)
    exact h1.mul h2

private theorem continuous_openChain_comp {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ) (k : ℕ)
    {Y : Type*} [TopologicalSpace Y] {fa fb : Y → LinkConfigD d L_s}
    {fv : Y → Fin k → LinkConfigD d L_s}
    (hfa : Continuous fa) (hfv : Continuous fv) (hfb : Continuous fb) :
    Continuous (fun y => openChain (su3dTransferKernel β) k (fa y) (fv y) (fb y)) := by
  simpa only [Function.comp_def] using
    (continuous_openChain_joint (continuous_su3dTransferKernel β) k).comp
      ((hfa.prodMk hfv).prodMk hfb)

private theorem integral_openChain_eq_iter {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ) (k : ℕ)
    (a b : LinkConfigD d L_s) :
    ∫ v : Fin k → LinkConfigD d L_s, openChain (su3dTransferKernel β) k a v b
        ∂(Measure.pi fun _ : Fin k => linkHaarD d L_s) =
      su3dIterKernel d L_s (k + 1) β a b := by
  induction k generalizing b with
  | zero => simp [openChain, su3dIterKernel, Measure.real]
  | succ k ih =>
    let e : (Fin (k + 1) → LinkConfigD d L_s) ≃ᵐ
        LinkConfigD d L_s × (Fin k → LinkConfigD d L_s) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => LinkConfigD d L_s) (Fin.last k)
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) => linkHaarD d L_s)
        ((linkHaarD d L_s).prod (Measure.pi fun _ : Fin k => linkHaarD d L_s)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => linkHaarD d L_s) (Fin.last k)
    have hcont_prod : Continuous (fun p : LinkConfigD d L_s × (Fin k → LinkConfigD d L_s) =>
        openChain (su3dTransferKernel β) k a p.2 p.1 * su3dTransferKernel β p.1 b) := by
      have hc1 : Continuous (fun p : LinkConfigD d L_s × (Fin k → LinkConfigD d L_s) =>
          openChain (su3dTransferKernel β) k a p.2 p.1) :=
        continuous_openChain_comp β k continuous_const continuous_snd continuous_fst
      have hc2 : Continuous (fun p : LinkConfigD d L_s × (Fin k → LinkConfigD d L_s) =>
          su3dTransferKernel β p.1 b) :=
        continuous_su3dTransferKernel_comp β continuous_fst continuous_const
      exact hc1.mul hc2
    have he_inv : ∀ v : Fin (k + 1) → LinkConfigD d L_s,
        openChain (su3dTransferKernel β) k a (e v).2 (e v).1 * su3dTransferKernel β (e v).1 b =
          openChain (su3dTransferKernel β) (k + 1) a v b := fun v => by
      have h2 : (e v).2 = Fin.init v := by
        ext i; simp [e, Fin.init]
      have h1 : (e v).1 = v (Fin.last k) := rfl
      rw [h1, h2]; rfl
    rw [← funext he_inv]
    have hmap :
        (∫ v : Fin (k + 1) → LinkConfigD d L_s,
            openChain (su3dTransferKernel β) k a (e v).2 (e v).1 *
              su3dTransferKernel β (e v).1 b ∂(Measure.pi fun _ => linkHaarD d L_s)) =
          ∫ p : LinkConfigD d L_s × (Fin k → LinkConfigD d L_s),
            openChain (su3dTransferKernel β) k a p.2 p.1 * su3dTransferKernel β p.1 b
            ∂((linkHaarD d L_s).prod (Measure.pi fun _ => linkHaarD d L_s)) := by
      have hi := integral_map (μ := Measure.pi fun _ : Fin (k + 1) => linkHaarD d L_s)
        hmp.measurable.aemeasurable hcont_prod.aestronglyMeasurable
      rw [hmp.map_eq] at hi
      exact hi.symm
    rw [hmap, integral_prod _ (hcont_prod.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have hinner : ∀ z : LinkConfigD d L_s,
        (∫ w : Fin k → LinkConfigD d L_s,
            openChain (su3dTransferKernel β) k a w z * su3dTransferKernel β z b
            ∂(Measure.pi fun _ => linkHaarD d L_s)) =
          su3dIterKernel d L_s (k + 1) β a z * su3dTransferKernel β z b := fun z => by
      rw [integral_mul_const, ih z]
    simp_rw [hinner]
    rfl

private theorem prod_prefix_eq_openChain {X : Type*} (K : X → X → ℝ) (T' : ℕ)
    (u : Fin (T' + 2) → X) (m : ℕ) (hm : m ≤ T') :
    (∏ j : Fin (m + 1), K (u ⟨j.1, by omega⟩) (u ⟨j.1 + 1, by omega⟩)) =
      openChain K m (u 0) (fun i : Fin m => u ⟨i.1 + 1, by omega⟩) (u ⟨m + 1, by omega⟩) := by
  induction m with
  | zero => simp [openChain]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have hcast : (∏ i : Fin (m + 1), K (u ⟨i.castSucc.1, by omega⟩)
        (u ⟨i.castSucc.1 + 1, by omega⟩)) =
        ∏ j : Fin (m + 1), K (u ⟨j.1, by omega⟩) (u ⟨j.1 + 1, by omega⟩) := by
      refine Finset.prod_congr rfl fun _ _ => rfl
    rw [hcast, ih (by omega)]
    rfl

private theorem prod_wrapSucc_eq_openChain {X : Type*} (K : X → X → ℝ) :
    ∀ (T : ℕ) (u : Fin (T + 1) → X),
      (∏ t : Fin (T + 1), K (u t) (u (finWrapSucc t))) =
        openChain K T (u 0) (fun i : Fin T => u i.succ) (u 0)
  | 0, u => by simp [openChain, finWrapSucc]
  | T' + 1, u => by
    rw [Fin.prod_univ_castSucc]
    have hlast : finWrapSucc (Fin.last (T' + 1)) = 0 := by
      ext; simp [finWrapSucc]
    rw [hlast]
    have hpref : (∏ j : Fin (T' + 1), K (u j.castSucc) (u (finWrapSucc j.castSucc))) =
        ∏ j : Fin (T' + 1), K (u ⟨j.1, by omega⟩) (u ⟨j.1 + 1, by omega⟩) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hws : finWrapSucc j.castSucc = ⟨j.1 + 1, by omega⟩ := by
        ext; simp [finWrapSucc, Nat.mod_eq_of_lt (show j.1 + 1 < T' + 2 by omega)]
      rw [hws]; rfl
    rw [hpref, prod_prefix_eq_openChain K T' u T' le_rfl]
    rfl

private theorem integral_pi_fin_prod {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [SecondCountableTopology α] [BorelSpace α] [CompactSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (f : Fin n → α → ℝ), (∀ t, Continuous (f t)) →
      ∫ w : Fin n → α, (∏ t : Fin n, f t (w t)) ∂(Measure.pi fun _ => μ) =
        ∏ t : Fin n, ∫ c : α, f t c ∂μ
  | 0, _, _ => by simp [Measure.real]
  | n + 1, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    let e : (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have hrew : ∀ w : Fin (n + 1) → α,
        (∏ t : Fin (n + 1), f t (w t)) =
          f 0 (e w).1 * ∏ i : Fin n, f i.succ ((e w).2 i) := fun w => by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hrew]
    have hcont : Continuous (fun p : α × (Fin n → α) =>
        f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) :=
      ((hf 0).comp continuous_fst).mul
        (continuous_finsetProd Finset.univ fun i _ =>
          (hf i.succ).comp ((continuous_apply i).comp continuous_snd))
    have hi := integral_map (μ := Measure.pi fun _ : Fin (n + 1) => μ)
      hmp.measurable.aemeasurable hcont.aestronglyMeasurable
    rw [hmp.map_eq] at hi
    rw [← hi, integral_prod_mul (f := f 0) (g := fun v : Fin n → α => ∏ i : Fin n, f i.succ (v i))]
    rw [Fin.prod_univ_succ, integral_pi_fin_prod μ n (fun i => f i.succ) (fun i => hf i.succ)]

private theorem sum_finWrapSucc {T : ℕ} (f : Fin (T + 1) → ℝ) :
    (∑ t : Fin (T + 1), f (finWrapSucc t)) = ∑ t : Fin (T + 1), f t := by
  let e : Fin (T + 1) ≃ Fin (T + 1) :=
    { toFun := finWrapSucc
      invFun := finWrapPred
      left_inv := finWrapPred_finWrapSucc
      right_inv := finWrapSucc_finWrapPred }
  exact Fintype.sum_equiv e _ f (fun _ => rfl)

/-- Exact `D`-dimensional periodic torus partition trace identity:
`Z_{L_t, L_s}(β) = exp(-β · L_t · |E_s|) · Tr(T_D^{L_t})` (`L_t = T + 1 ≥ 1`). -/
theorem su3d_torus_partition_eq_transfer_trace {d T : ℕ} (L_s : Fin d → ℕ) (β : ℝ) :
    su3dPartitionZ (D := d + 1) (L := Fin.cons (T + 1) L_s) β =
      Real.exp (-β * ((T + 1 : ℕ) * Fintype.card (LinkD d L_s) : ℝ)) *
        su3dIterKernelTrace d L_s (T + 1) β := by
  unfold su3dPartitionZ su3dIterKernelTrace
  let φ : LinkConfigD (d + 1) (Fin.cons (T + 1) L_s) →
      (Fin (T + 1) → LinkConfigD d L_s) × (Fin (T + 1) → GaugeTransformD d L_s) := fun U =>
    ((fun (t : Fin (T + 1)) (e : LinkD d L_s) => U (siteCons t e.1, e.2.succ)),
     (fun (t : Fin (T + 1)) (x : SiteD d L_s) => U (siteCons t x, 0)))
  have hmp := measurePreserving_linkDSucc (d := d) (T := T) L_s
  let G : (Fin (T + 1) → LinkConfigD d L_s) × (Fin (T + 1) → GaugeTransformD d L_s) → ℝ :=
    fun p => Real.exp (-wilsonActionD β (assembleConfigD p.1 p.2))
  have hG_rew : ∀ U : LinkConfigD (d + 1) (Fin.cons (T + 1) L_s),
      Real.exp (-wilsonActionD β U) = G (φ U) := fun U => by
    dsimp [G, φ]; rw [assembleConfigD_split]
  have hcont_assemble : Continuous (fun p : (Fin (T + 1) → LinkConfigD d L_s) ×
      (Fin (T + 1) → GaugeTransformD d L_s) => assembleConfigD p.1 p.2) := by
    refine continuous_pi fun ⟨x, μ⟩ => ?_
    refine Fin.cases ?_ ?_ μ
    · have hid : (fun p : (Fin (T + 1) → LinkConfigD d L_s) ×
          (Fin (T + 1) → GaugeTransformD d L_s) =>
          assembleConfigD p.1 p.2 (x, 0)) =
          fun p => p.2 (siteHead x) (siteTail x) := funext fun p => rfl
      rw [hid]
      exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
    · intro i
      have hid : (fun p : (Fin (T + 1) → LinkConfigD d L_s) ×
          (Fin (T + 1) → GaugeTransformD d L_s) =>
          assembleConfigD p.1 p.2 (x, i.succ)) =
          fun p => p.1 (siteHead x) (siteTail x, i) := funext fun p => rfl
      rw [hid]
      exact (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)
  have hG_cont : Continuous G :=
    Real.continuous_exp.comp ((continuous_wilsonActionD β).comp hcont_assemble).neg
  simp_rw [hG_rew]
  have hi := integral_map (μ := linkHaarD (d + 1) (Fin.cons (T + 1) L_s))
    hmp.measurable.aemeasurable hG_cont.aestronglyMeasurable
  rw [hmp.map_eq] at hi
  rw [← hi, integral_prod _ (hG_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  have hfactor : ∀ u : Fin (T + 1) → LinkConfigD d L_s, ∀ w : Fin (T + 1) → GaugeTransformD d L_s,
      G (u, w) = Real.exp (-β * ((T + 1 : ℕ) * Fintype.card (LinkD d L_s) : ℝ)) *
        ∏ t : Fin (T + 1),
          ((∏ e : LinkD d L_s,
              su3TransferKernel β (gaugeActD (w t) (u (finWrapSucc t)) e) (u t e)) *
            Real.exp (-(wilsonActionD β (u t)) / 2) *
            Real.exp (-(wilsonActionD β (u (finWrapSucc t))) / 2)) := fun u w => by
    dsimp [G]
    rw [wilsonActionD_eq_electric_add_magnetic, electricActionD_assemble, magneticActionD_assemble]
    have hmag_split : ∑ t : Fin (T + 1), wilsonActionD β (u t) =
        ∑ t : Fin (T + 1),
          (wilsonActionD β (u t) / 2 + wilsonActionD β (u (finWrapSucc t)) / 2) := by
      rw [Finset.sum_add_distrib, sum_finWrapSucc (fun t => wilsonActionD β (u t) / 2),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    have helec_exp : ∀ t : Fin (T + 1),
        (∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD (w t) (u (finWrapSucc t)) e) (u t e)) *
          Real.exp (-(wilsonActionD β (u t)) / 2) *
          Real.exp (-(wilsonActionD β (u (finWrapSucc t))) / 2) =
          Real.exp (β * (Fintype.card (LinkD d L_s) : ℝ)) *
            Real.exp (-(∑ e : LinkD d L_s, β * (1 - (1 / 3 : ℝ) *
                (gaugeActD (w t) (u (finWrapSucc t)) e * (u t e)⁻¹).mat.trace.re) +
              (wilsonActionD β (u t) / 2 + wilsonActionD β (u (finWrapSucc t)) / 2))) := fun t => by
      unfold su3TransferKernel
      rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine congrArg Real.exp ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      have h3 : (∑ e : LinkD d L_s, β / 3 *
          (gaugeActD (w t) (u (finWrapSucc t)) e * (u t e)⁻¹).mat.trace.re) =
          ∑ e : LinkD d L_s, β * ((1 / 3 : ℝ) *
            (gaugeActD (w t) (u (finWrapSucc t)) e * (u t e)⁻¹).mat.trace.re) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h3]
      ring
    simp_rw [helec_exp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add]
    rw [hmag_split, ← Finset.sum_add_distrib]
    refine congrArg Real.exp ?_
    rw [← Finset.sum_neg_distrib, ← add_assoc]
    have hcancel : -β * ((T + 1 : ℕ) * (Fintype.card (LinkD d L_s) : ℝ)) +
        ((T + 1 : ℕ) : ℝ) * (β * (Fintype.card (LinkD d L_s) : ℝ)) = 0 := by ring
    rw [hcancel, zero_add]
  have hinner_w : ∀ u : Fin (T + 1) → LinkConfigD d L_s,
      (∫ w : Fin (T + 1) → GaugeTransformD d L_s, G (u, w)
          ∂(Measure.pi fun _ => gaugeHaarD d L_s)) =
        Real.exp (-β * ((T + 1 : ℕ) * Fintype.card (LinkD d L_s) : ℝ)) *
          ∏ t : Fin (T + 1), su3dTransferKernel β (u t) (u (finWrapSucc t)) := fun u => by
    simp_rw [hfactor u]
    rw [integral_const_mul]
    congr 1
    let f : Fin (T + 1) → GaugeTransformD d L_s → ℝ := fun t c =>
      (∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD c (u (finWrapSucc t)) e) (u t e)) *
        Real.exp (-(wilsonActionD β (u t)) / 2) *
        Real.exp (-(wilsonActionD β (u (finWrapSucc t))) / 2)
    have hf_cont : ∀ t : Fin (T + 1), Continuous (f t) := fun t => by
      dsimp [f]
      refine ((continuous_finsetProd Finset.univ fun e _ => ?_).mul continuous_const).mul
        continuous_const
      unfold su3TransferKernel gaugeActD
      refine Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
        (SU3.continuous_trace.comp ?_)))
      exact (((continuous_apply e.1).mul continuous_const).mul
        (continuous_inv.comp (continuous_apply (stepSucc e.1 e.2)))).mul continuous_const
    rw [integral_pi_fin_prod (gaugeHaarD d L_s) (T + 1) f hf_cont]
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp [f]
    rw [integral_mul_const, integral_mul_const]
    have helec : (∫ c : GaugeTransformD d L_s,
        ∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD c (u (finWrapSucc t)) e) (u t e)
        ∂gaugeHaarD d L_s) = su3dElecKernel β (u (finWrapSucc t)) (u t) := rfl
    rw [helec, su3dElecKernel_symm]
    unfold su3dTransferKernel
    ring
  simp_rw [hinner_w, integral_const_mul]
  congr 1
  let e0 : (Fin (T + 1) → LinkConfigD d L_s) ≃ᵐ
      LinkConfigD d L_s × (Fin T → LinkConfigD d L_s) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => LinkConfigD d L_s) 0
  have hmp0 : MeasurePreserving e0 (Measure.pi fun _ : Fin (T + 1) => linkHaarD d L_s)
      ((linkHaarD d L_s).prod (Measure.pi fun _ : Fin T => linkHaarD d L_s)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => linkHaarD d L_s) 0
  have hrew_chain : ∀ u : Fin (T + 1) → LinkConfigD d L_s,
      (∏ t : Fin (T + 1), su3dTransferKernel β (u t) (u (finWrapSucc t))) =
        openChain (su3dTransferKernel β) T (e0 u).1 (e0 u).2 (e0 u).1 := fun u => by
    rw [prod_wrapSucc_eq_openChain]
    rfl
  simp_rw [hrew_chain]
  have hcont_chain : Continuous (fun p : LinkConfigD d L_s × (Fin T → LinkConfigD d L_s) =>
      openChain (su3dTransferKernel β) T p.1 p.2 p.1) :=
    continuous_openChain_comp β T continuous_fst continuous_snd continuous_fst
  have hi0 := integral_map (μ := Measure.pi fun _ : Fin (T + 1) => linkHaarD d L_s)
    hmp0.measurable.aemeasurable hcont_chain.aestronglyMeasurable
  rw [hmp0.map_eq] at hi0
  rw [← hi0, integral_prod _ (hcont_chain.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun u₀ => ?_)
  exact integral_openChain_eq_iter β T u₀ u₀

/-! ### Iterated Transfer Operator Kernel Action (`n ≥ 1`) -/

theorem su3dTransferOp_pow_apply_ae (d : ℕ) (L_s : Fin d → ℕ) (β : ℝ) :
    ∀ (k : ℕ) (ψ : Lp ℂ 2 (linkHaarD d L_s)),
      ((su3dTransferOp d L_s β) ^ (k + 1)) ψ =ᵐ[linkHaarD d L_s]
        fun u => ∫ v : LinkConfigD d L_s,
          (su3dIterKernel d L_s (k + 1) β u v : ℂ) * ψ v ∂linkHaarD d L_s
  | 0, ψ => by
    rw [pow_one]
    exact (su3dSeparableKernel d L_s β).transferOp_apply_ae ψ
  | k + 1, ψ => by
    have hpow : ((su3dTransferOp d L_s β) ^ (k + 2)) ψ =
        ((su3dTransferOp d L_s β) ^ (k + 1)) (su3dTransferOp d L_s β ψ) := by
      rw [pow_succ]; rfl
    rw [hpow]
    have hIH := su3dTransferOp_pow_apply_ae d L_s β k (su3dTransferOp d L_s β ψ)
    have h1 := (su3dSeparableKernel d L_s β).transferOp_apply_ae ψ
    filter_upwards [hIH] with u hu
    rw [hu]
    have hswap1 :
        (∫ z : LinkConfigD d L_s,
            (su3dIterKernel d L_s (k + 1) β u z : ℂ) * (su3dTransferOp d L_s β ψ) z
            ∂linkHaarD d L_s) =
          ∫ z : LinkConfigD d L_s, (su3dIterKernel d L_s (k + 1) β u z : ℂ) *
            (∫ v : LinkConfigD d L_s, (su3dTransferKernel β z v : ℂ) * ψ v ∂linkHaarD d L_s)
            ∂linkHaarD d L_s := by
      refine integral_congr_ae ?_
      filter_upwards [h1] with z hz
      change (su3dIterKernel d L_s (k + 1) β u z : ℂ) *
          (su3dSeparableKernel d L_s β).transferOp ψ z = _
      rw [hz]; rfl
    rw [hswap1]
    have hψ_int : Integrable (fun v : LinkConfigD d L_s => ‖ψ v‖) (linkHaarD d L_s) :=
      (memLp_one_iff_integrable.mp ((Lp.memLp ψ).mono_exponent (by norm_num))).norm
    let M₁ : ℝ := Real.exp (((k + 1 : ℕ) : ℝ) *
      (2 * |β| * (Fintype.card (PlaqD d L_s) : ℝ) + |β| * (Fintype.card (LinkD d L_s) : ℝ)))
    let M₂ : ℝ := Real.exp (2 * |β| * (Fintype.card (PlaqD d L_s) : ℝ) +
      |β| * (Fintype.card (LinkD d L_s) : ℝ))
    let G : LinkConfigD d L_s → LinkConfigD d L_s → ℂ := fun z v =>
      (su3dIterKernel d L_s (k + 1) β u z : ℂ) * (su3dTransferKernel β z v : ℂ) * ψ v
    have hG_int : Integrable (Function.uncurry G)
        ((linkHaarD d L_s).prod (linkHaarD d L_s)) := by
      have hm1 : AEStronglyMeasurable (fun q : LinkConfigD d L_s × LinkConfigD d L_s =>
          (su3dIterKernel d L_s (k + 1) β u q.1 : ℂ) * (su3dTransferKernel β q.1 q.2 : ℂ))
          ((linkHaarD d L_s).prod (linkHaarD d L_s)) :=
        ((Complex.continuous_ofReal.comp ((continuous_su3dIterKernel d L_s (k + 1) β).comp
          (continuous_const.prodMk continuous_fst))).mul
          (Complex.continuous_ofReal.comp
            (continuous_su3dTransferKernel β))).aestronglyMeasurable
      have hm : AEStronglyMeasurable (Function.uncurry G)
          ((linkHaarD d L_s).prod (linkHaarD d L_s)) :=
        hm1.mul (Lp.aestronglyMeasurable ψ).comp_snd
      refine ((integrable_const (M₁ * M₂)).mul_prod hψ_int).mono' hm (ae_of_all _ fun q => ?_)
      dsimp [Function.uncurry, G]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have h1_le := su3dIterKernel_pos_and_le d L_s β (k + 1) u q.1
      have h2_le := su3dTransferKernel_le β q.1 q.2
      rw [abs_of_nonneg h1_le.1, abs_of_pos (su3dTransferKernel_pos β q.1 q.2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1_le.2 h2_le (su3dTransferKernel_pos β q.1 q.2).le (Real.exp_pos _).le)
        (norm_nonneg _)
    have hrew1 : (fun z => (su3dIterKernel d L_s (k + 1) β u z : ℂ) *
        ∫ v, (su3dTransferKernel β z v : ℂ) * ψ v ∂linkHaarD d L_s) =
        fun z => ∫ v, G z v ∂linkHaarD d L_s := by
      funext z
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => by dsimp [G]; ring)
    rw [hrew1, integral_integral_swap hG_int]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    have hrew2 : (fun z => G z v) = fun z =>
        ((su3dIterKernel d L_s (k + 1) β u z * su3dTransferKernel β z v : ℝ) : ℂ) * ψ v := by
      funext z; dsimp [G]; rw [Complex.ofReal_mul]
    rw [hrew2, integral_mul_const]
    have hr : (∫ z : LinkConfigD d L_s,
        ((su3dIterKernel d L_s (k + 1) β u z * su3dTransferKernel β z v : ℝ) : ℂ)
        ∂linkHaarD d L_s) =
        ((∫ z : LinkConfigD d L_s,
          su3dIterKernel d L_s (k + 1) β u z * su3dTransferKernel β z v ∂linkHaarD d L_s : ℝ) :
          ℂ) := integral_ofReal
    rw [hr]
    rfl

end

end BotgeAnalysisLean
