/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.DiscreteLaplacian
public import BotgeAnalysisLean.SU3Continuum
public import BotgeAnalysisLean.SU3DMassGap
public import BotgeAnalysisLean.SU3Lattice

/-!
# Dimension-2 Equivalence, Strong-Coupling Ratio, and Weak-Coupling/Laplacian Bridge

Connects the `D`-dimensional lattice formalism (`SU3DLattice`–`SU3DMassGap`) back to both Part II
(exact `D = 2` torus isomorphism `su3d_dim2_equiv_torus` and strong-coupling string-tension ratio
`tendsto_su3d_stringTension_div_2d`) & Part I (abelianized Bianchi `abelian_bianchi_cube`,
diagonal `SU(3)` Cartan quadratic plaquette bound `su3_diag_plaquette_quad_bound`, and the
discrete Dirichlet Laplacian quadratic form `su3d_cartan_dirichlet_eq_laplacian`).
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory TopologicalSpace

/-! ### Exact `D = 2` Isomorphism with Part II `TorusLinkConfig L T` (`su3d_dim2_equiv_torus`) -/

/-- Map grid indices `(r, t)` to a `2`-dimensional torus site in `SiteD 2 ![L, T]`. -/
def site2D {L T : ℕ} (r : Fin L) (t : Fin T) : SiteD 2 ![L, T] :=
  Fin.cases (motive := fun α => Fin (![L, T] α)) r
    (Fin.cases (motive := fun j => Fin (![L, T] j.succ)) t finZeroElim)

private theorem site2D_zero_one {L T : ℕ} (x : SiteD 2 ![L, T]) :
    site2D (x 0) (x 1) = x := by
  funext α
  fin_cases α <;> rfl

private def link2DIdxEquiv (L T : ℕ) :
    LinkD 2 ![L, T] ≃ (Fin L × Fin T) ⊕ (Fin L × Fin T) where
  toFun e :=
    if e.2 = 0 then Sum.inl (Fin.cast rfl (e.1 0), Fin.cast rfl (e.1 1))
    else Sum.inr (Fin.cast rfl (e.1 0), Fin.cast rfl (e.1 1))
  invFun s :=
    match s with
    | Sum.inl (r, t) => (site2D r t, 0)
    | Sum.inr (r, t) => (site2D r t, 1)
  left_inv e := by
    rcases e with ⟨x, μ⟩
    refine Fin.cases ?_ (fun j => ?_) μ
    · exact Prod.ext (site2D_zero_one x) rfl
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact Prod.ext (site2D_zero_one x) rfl
  right_inv s := by
    rcases s with ⟨r, t⟩ | ⟨r, t⟩
    · simp only [Fin.isValue, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
      exact ⟨rfl, rfl⟩
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte,
        Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨rfl, rfl⟩

/-- Exact configuration bijection between `LinkConfigD 2 ![L, T]` and `TorusLinkConfig L T`. -/
noncomputable def linkConfig2DEquiv (L T : ℕ) :
    LinkConfigD 2 ![L, T] ≃ TorusLinkConfig L T where
  toFun U := ⟨fun r t => U (site2D r t, 0), fun r t => U (site2D r t, 1)⟩
  invFun V e := if e.2 = 0 then V.horiz (e.1 0) (e.1 1) else V.vert (e.1 0) (e.1 1)
  left_inv U := by
    funext e
    rcases e with ⟨x, μ⟩
    have hx := site2D_zero_one x
    fin_cases μ
    · exact congrArg (fun y : SiteD 2 ![L, T] => U (y, 0)) hx
    · exact congrArg (fun y : SiteD 2 ![L, T] => U (y, 1)) hx
  right_inv V := by
    apply TorusLinkConfig.ext <;> funext r t
    · simp; rfl
    · simp; rfl

private theorem stepSucc_2d_zero {L T : ℕ} (r : Fin L) (t : Fin T) :
    stepSucc (L := ![L, T]) (site2D r t) 0 = site2D (finWrapSucc r) t := by
  funext α
  fin_cases α
  · apply Fin.ext
    change (stepSucc (L := ![L, T]) (site2D r t) 0 0).1 = (finWrapSucc r).1
    rw [stepSucc_apply_same]; rfl
  · apply Fin.ext
    change (stepSucc (L := ![L, T]) (site2D r t) 0 1).1 = t.1
    rw [stepSucc_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]; rfl

private theorem stepSucc_2d_one {L T : ℕ} (r : Fin L) (t : Fin T) :
    stepSucc (L := ![L, T]) (site2D r t) 1 = site2D r (finWrapSucc t) := by
  funext α
  fin_cases α
  · apply Fin.ext
    change (stepSucc (L := ![L, T]) (site2D r t) 1 0).1 = r.1
    rw [stepSucc_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]; rfl
  · apply Fin.ext
    change (stepSucc (L := ![L, T]) (site2D r t) 1 1).1 = (finWrapSucc t).1
    rw [stepSucc_apply_same]; rfl

theorem plaquetteD_2d_eq_torusPlaquette {L T : ℕ} (U : LinkConfigD 2 ![L, T])
    (r : Fin L) (t : Fin T) :
    plaquetteD U (site2D r t, ⟨(0, 1), by decide⟩) =
      torusPlaquette (linkConfig2DEquiv L T U) r t := by
  unfold plaquetteD torusPlaquette linkConfig2DEquiv
  dsimp only
  rw [stepSucc_2d_zero, stepSucc_2d_one]
  rfl

private def plaq2DEquiv (L T : ℕ) : PlaqD 2 ![L, T] ≃ Fin L × Fin T where
  toFun p := (p.1 0, p.1 1)
  invFun q := (site2D q.1 q.2, ⟨(0, 1), by decide⟩)
  left_inv p := by
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
    have hx := site2D_zero_one x
    have hμ0 : μ = 0 := by
      fin_cases μ <;> fin_cases ν <;> first | rfl | exact absurd hμν (by decide)
    have hν1 : ν = 1 := by
      fin_cases μ <;> fin_cases ν <;> first | rfl | exact absurd hμν (by decide)
    subst hμ0; subst hν1
    exact Prod.ext hx (Subtype.ext rfl)
  right_inv q := by rcases q with ⟨r, t⟩; rfl

theorem wilsonActionD_2d_eq_torusWilsonAction (L T : ℕ) (β : ℝ)
    (U : LinkConfigD 2 ![L, T]) :
    wilsonActionD (D := 2) (L := ![L, T]) β U =
      torusWilsonAction β (linkConfig2DEquiv L T U) := by
  unfold wilsonActionD torusWilsonAction
  have hpull : β * ∑ p : PlaqD 2 ![L, T], (1 - 1 / 3 * (plaquetteD U p).mat.trace.re) =
      (β / 3) * ∑ p : PlaqD 2 ![L, T], (3 - (plaquetteD U p).mat.trace.re) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hpull]
  congr 1
  refine (Fintype.sum_equiv (plaq2DEquiv L T) _
    (fun q : Fin L × Fin T =>
      3 - (torusPlaquette (linkConfig2DEquiv L T U) q.1 q.2).mat.trace.re)
    fun p => ?_).trans (Fintype.sum_prod_type _)
  have hp := (plaq2DEquiv L T).symm_apply_apply p
  set q := plaq2DEquiv L T p
  have hpeq : p = (site2D q.1 q.2, ⟨(0, 1), by decide⟩) := hp.symm
  rw [hpeq, plaquetteD_2d_eq_torusPlaquette]

private theorem measurePreserving_uncurry2D {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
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

theorem measurePreserving_linkConfig2DEquiv (L T : ℕ) :
    MeasurePreserving (linkConfig2DEquiv L T) (linkHaarD 2 ![L, T]) (torusHaar L T) := by
  let eqIdx := (link2DIdxEquiv L T).symm
  let φ0 : LinkConfigD 2 ![L, T] ≃ᵐ (((Fin L × Fin T) ⊕ (Fin L × Fin T)) → SU3) :=
    (MeasurableEquiv.piCongrLeft (fun _ => SU3) eqIdx).symm
  have hmp0 : MeasurePreserving φ0 (linkHaarD 2 ![L, T])
      (Measure.pi fun _ : (Fin L × Fin T) ⊕ (Fin L × Fin T) => su3Haar) :=
    (measurePreserving_piCongrLeft (fun _ : LinkD 2 ![L, T] => su3Haar) eqIdx).symm
  let φ1 := MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin L × Fin T) ⊕ (Fin L × Fin T) => SU3)
  have hmp1 : MeasurePreserving φ1
      (Measure.pi fun _ => su3Haar)
      ((Measure.pi fun _ : Fin L × Fin T => su3Haar).prod
        (Measure.pi fun _ : Fin L × Fin T => su3Haar)) :=
    measurePreserving_sumPiEquivProdPi _
  let cG : ((Fin L × Fin T) → SU3) ≃ᵐ (Fin L → Fin T → SU3) :=
    MeasurableEquiv.curry (Fin L) (Fin T) SU3
  have hmp_g : MeasurePreserving cG
      (Measure.pi fun _ : Fin L × Fin T => su3Haar) (gridHaar L T) := by
    have hinv := measurePreserving_uncurry2D (ι₁ := Fin L) (ι₂ := Fin T) su3Haar
    exact ⟨cG.measurable, by
      rw [← hinv.map_eq, Measure.map_map cG.measurable hinv.measurable]
      have hid : (cG ∘ fun (g : Fin L → Fin T → SU3) (p : Fin L × Fin T) => g p.1 p.2) = id :=
        funext fun g => funext fun r => funext fun t => rfl
      rw [hid, Measure.map_id]
      rfl⟩
  have hmp_tor : MeasurePreserving (torusLinkMeasEquiv L T).symm
      ((gridHaar L T).prod (gridHaar L T)) (torusHaar L T) := by
    refine ⟨(torusLinkMeasEquiv L T).symm.measurable, rfl⟩
  have hfin : (linkConfig2DEquiv L T : LinkConfigD 2 ![L, T] → TorusLinkConfig L T) =
      (torusLinkMeasEquiv L T).symm ∘ (fun p => (cG p.1, cG p.2)) ∘ φ1 ∘ φ0 := by
    funext U
    apply TorusLinkConfig.ext <;> funext r t <;> rfl
  rw [hfin]
  exact hmp_tor.comp ((hmp_g.prod hmp_g).comp (hmp1.comp hmp0))

/-- Exact `D = 2` partition function equivalence with `TorusLinkConfig L T`. -/
theorem su3d_dim2_equiv_torus (L T : ℕ) (β : ℝ) :
    (∀ U : LinkConfigD 2 ![L, T],
        wilsonActionD (D := 2) (L := ![L, T]) β U =
          torusWilsonAction β (linkConfig2DEquiv L T U)) ∧
      MeasurePreserving (linkConfig2DEquiv L T) (linkHaarD 2 ![L, T]) (torusHaar L T) ∧
      su3dPartitionZ (D := 2) (L := ![L, T]) β =
        ∫ V : TorusLinkConfig L T, Real.exp (-torusWilsonAction β V) ∂torusHaar L T := by
  refine ⟨wilsonActionD_2d_eq_torusWilsonAction L T β, measurePreserving_linkConfig2DEquiv L T, ?_⟩
  unfold su3dPartitionZ
  simp_rw [wilsonActionD_2d_eq_torusWilsonAction L T β]
  have hcont : Continuous (fun V : TorusLinkConfig L T => Real.exp (-torusWilsonAction β V)) := by
    refine Real.continuous_exp.comp (Continuous.neg ?_)
    unfold torusWilsonAction
    refine continuous_const.mul (continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun t _ =>
      continuous_const.sub (Complex.continuous_re.comp (SU3.continuous_trace.comp ?_)))
    have hc := (torusLinkHomeomorph L T).continuous
    have hh1 : Continuous (fun V : TorusLinkConfig L T => V.horiz r t) :=
      (continuous_apply t).comp ((continuous_apply r).comp (continuous_fst.comp hc))
    have hv1 : Continuous (fun V : TorusLinkConfig L T => V.vert (finWrapSucc r) t) :=
      (continuous_apply t).comp ((continuous_apply (finWrapSucc r)).comp (continuous_snd.comp hc))
    have hh2 : Continuous (fun V : TorusLinkConfig L T => V.horiz r (finWrapSucc t)) :=
      (continuous_apply (finWrapSucc t)).comp ((continuous_apply r).comp (continuous_fst.comp hc))
    have hv2 : Continuous (fun V : TorusLinkConfig L T => V.vert r t) :=
      (continuous_apply t).comp ((continuous_apply r).comp (continuous_snd.comp hc))
    exact ((hh1.mul hv1).mul hh2.inv).mul hv2.inv
  have hmp := measurePreserving_linkConfig2DEquiv L T
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]

/-! ### Strong-Coupling String-Tension Asymptotic Ratio (`tendsto_su3d_stringTension_div_2d`) -/

theorem tendsto_su3dEta_div_beta_zero :
    Filter.Tendsto (fun β : ℝ => su3dEta β / β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hexp_lim :
      Filter.Tendsto (fun β : ℝ => (Real.exp β - 1) / β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
    rw [Real.exp_zero] at hd
    refine (hd.mono_left (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) (t := ({0} : Set ℝ)ᶜ)
      (fun β hβ => Set.mem_compl_singleton_iff.mpr (ne_of_gt hβ)))).congr'
        (eventually_mem_nhdsWithin.mono fun β hβ => ?_)
    have hpos : 0 < β := hβ
    simp only [zero_add, smul_eq_mul]
    field_simp [hpos.ne']
  have hneg_exp_lim :
      Filter.Tendsto (fun β : ℝ => (1 - Real.exp (-β)) / β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hder := ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg 0)).neg
    rw [neg_zero, Real.exp_zero, mul_neg_one, neg_neg] at hder
    have hd := hasDerivAt_iff_tendsto_slope_zero.mp hder
    refine (hd.mono_left (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) (t := ({0} : Set ℝ)ᶜ)
      (fun β hβ => Set.mem_compl_singleton_iff.mpr (ne_of_gt hβ)))).congr'
        (eventually_mem_nhdsWithin.mono fun β hβ => ?_)
    have hpos : 0 < β := hβ
    simp only [Pi.neg_apply, Function.comp_apply, zero_add, neg_zero, Real.exp_zero,
      sub_neg_eq_add, smul_eq_mul]
    field_simp [hpos.ne']
    ring
  have hsinh_lim :
      Filter.Tendsto (fun β : ℝ => (Real.exp β / Real.cosh β - 1) / β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hs1 : Filter.Tendsto (fun β : ℝ => Real.sinh β / β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have havg := (hexp_lim.add hneg_exp_lim).div_const 2
      have h12 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
      rw [h12] at havg
      refine havg.congr fun β => ?_
      rw [Real.sinh_eq]
      ring
    have hc1 : Filter.Tendsto Real.cosh (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc := (Real.continuous_cosh.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [Real.cosh_zero] using hc
    have hdiv := hs1.div hc1 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (eventually_mem_nhdsWithin.mono fun β hβ => ?_)
    have hpos : 0 < β := hβ
    have hcpos : 0 < Real.cosh β := Real.cosh_pos β
    have hid : Real.exp β = Real.cosh β + Real.sinh β := (Real.cosh_add_sinh β).symm
    simp only [Pi.div_apply]
    rw [hid]
    field_simp [hpos.ne', hcpos.ne']
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsinh_lim hexp_lim ?_ ?_
  · refine eventually_mem_nhdsWithin.mono fun β hβ => ?_
    have hpos : 0 < β := hβ
    have hz1 := one_le_su3dPlaqZ β
    have hzc := su3PlaqZ_le_cosh β
    have hzpos : 0 < su3PlaqZ β := su3PlaqZ_pos β
    have hcpos : 0 < Real.cosh β := Real.cosh_pos β
    have hepos : 0 < Real.exp β := Real.exp_pos β
    refine div_le_div_of_nonneg_right ?_ hpos.le
    unfold su3dEta
    linarith [div_le_div_of_nonneg_left hepos.le hzpos hzc]
  · refine eventually_mem_nhdsWithin.mono fun β hβ => ?_
    have hpos : 0 < β := hβ
    have hz1 := one_le_su3dPlaqZ β
    have hzpos : 0 < su3PlaqZ β := su3PlaqZ_pos β
    have hepos : 0 < Real.exp β := Real.exp_pos β
    refine div_le_div_of_nonneg_right ?_ hpos.le
    unfold su3dEta
    have hdiv1 : Real.exp β / su3PlaqZ β ≤ Real.exp β / 1 :=
      div_le_div_of_nonneg_left hepos.le one_pos hz1
    linarith

theorem tendsto_su3d_stringTension_div_2d {D : ℕ} (hD : 3 ≤ D) :
    Filter.Tendsto (fun β : ℝ => su3dStringTensionLB D β / su3StringTension 1 0 β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hΔge : 12 ≤ plaqMaxDeg D := by unfold plaqMaxDeg; omega
  have hΔpos : (0 : ℝ) < (plaqMaxDeg D : ℝ) := by exact_mod_cast (by omega : 0 < plaqMaxDeg D)
  let c₀ : ℝ := 8 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hneg_log : Filter.Tendsto (fun β : ℝ => -Real.log β)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Set.Ioi (0 : ℝ) ∩ Metric.ball (0 : ℝ) (Real.exp (-M)),
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 (Real.exp_pos _)), fun β hβ => ?_⟩
    rcases hβ with ⟨hβ0, hβb⟩
    have hβ_lt : β < Real.exp (-M) := by
      have hdist : |β| < Real.exp (-M) := by simpa [Real.dist_eq] using Metric.mem_ball.mp hβb
      exact (le_abs_self β).trans_lt hdist
    have hlog := Real.log_le_log hβ0 hβ_lt.le
    rw [Real.log_exp] at hlog
    linarith
  have hnum_div : Filter.Tendsto
      (fun β : ℝ => su3dStringTensionLB D β / (-Real.log β))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hη_log : Filter.Tendsto (fun β : ℝ => Real.log (su3dEta β / β))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_su3dEta_div_beta_zero
    rw [Real.log_one] at hη_log
    have hconst_η : Filter.Tendsto (fun β : ℝ => Real.log c₀ + Real.log (su3dEta β / β))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log c₀)) := by
      simpa using tendsto_const_nhds.add hη_log
    have hq_zero := hconst_η.div_atTop hneg_log
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero
    rw [sub_zero] at hsub
    refine hsub.congr' (Filter.eventually_iff_exists_mem.mpr ⟨Set.Ioi (0 : ℝ) ∩ Metric.ball 0 1,
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 one_pos), fun β hβ => ?_⟩)
    rcases hβ with ⟨hβpos, hβb⟩
    have hβ_lt1 : β < 1 := by
      have hd : |β| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hβb
      exact (le_abs_self β).trans_lt hd
    have hlog_neg : Real.log β < 0 := Real.log_neg hβpos hβ_lt1
    have hneg_log_ne : -Real.log β ≠ 0 := by linarith
    have heta_pos : 0 < su3dEta β := su3dEta_pos_of_pos hβpos
    have heq_s : su3dStringTensionLB D β =
        (-Real.log β) - (Real.log c₀ + Real.log (su3dEta β / β)) := by
      unfold su3dStringTensionLB
      change -Real.log (c₀ * su3dEta β) = _
      have hm : c₀ * su3dEta β = β * (c₀ * (su3dEta β / β)) := by field_simp [hβpos.ne']
      conv_lhs => rw [hm]
      rw [Real.log_mul hβpos.ne' (mul_pos hc₀_pos (div_pos heta_pos hβpos)).ne',
        Real.log_mul hc₀_pos.ne' (div_pos heta_pos hβpos).ne']
      ring
    dsimp only
    rw [heq_s]
    field_simp [hlog_neg.ne]
    ring
  have hden_div : Filter.Tendsto
      (fun β : ℝ => su3StringTension 1 0 β / (-Real.log β))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hu_log : Filter.Tendsto (fun β : ℝ => Real.log (su3CharRatio 1 0 β / β))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (1 / 18 : ℝ))) :=
      (Real.continuousAt_log (by norm_num : (1 / 18 : ℝ) ≠ 0)).tendsto.comp
        tendsto_su3CharRatio_one_zero_div_beta_zero
    have hq_zero := hu_log.div_atTop hneg_log
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero
    rw [sub_zero] at hsub
    refine hsub.congr' (Filter.eventually_iff_exists_mem.mpr ⟨Set.Ioi (0 : ℝ) ∩ Metric.ball 0 1,
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 one_pos), fun β hβ => ?_⟩)
    rcases hβ with ⟨hβpos, hβb⟩
    have hβ_lt1 : β < 1 := by
      have hd : |β| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hβb
      exact (le_abs_self β).trans_lt hd
    have hlog_neg : Real.log β < 0 := Real.log_neg hβpos hβ_lt1
    have hneg_log_ne : -Real.log β ≠ 0 := by linarith
    have hu_pos : 0 < su3CharRatio 1 0 β := su3CharRatio_pos hβpos
    have heq_u : su3StringTension 1 0 β =
        (-Real.log β) - Real.log (su3CharRatio 1 0 β / β) := by
      unfold su3StringTension
      have hm : su3CharRatio 1 0 β = β * (su3CharRatio 1 0 β / β) := by field_simp [hβpos.ne']
      conv_lhs => rw [hm]
      rw [Real.log_mul hβpos.ne' (div_pos hu_pos hβpos).ne']
      ring
    dsimp only
    rw [heq_u]
    field_simp [hlog_neg.ne]
    ring
  have hdiv := hnum_div.div hden_div one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' (Filter.eventually_iff_exists_mem.mpr ⟨Set.Ioi (0 : ℝ) ∩ Metric.ball 0 1,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 one_pos), fun β hβ => ?_⟩)
  rcases hβ with ⟨hβpos, hβb⟩
  have hβ_lt1 : β < 1 := by
    have hd : |β| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hβb
    exact (le_abs_self β).trans_lt hd
  have hlog_neg : Real.log β < 0 := Real.log_neg hβpos hβ_lt1
  have hneg_log_ne : -Real.log β ≠ 0 := by linarith
  simp only [Pi.div_apply]
  field_simp [hlog_neg.ne]

/-! ### Abelianized Bianchi Identity, Cartan Quadratic Expansion, and Dirichlet Laplacian -/

/-- Discrete exterior curvature `d A(p)` on oriented plaquette `p = (x, μ, ν)`. -/
def abelianCurvature {D : ℕ} {L : Fin D → ℕ} (A : LinkD D L → ℝ) (p : PlaqD D L) : ℝ :=
  A (p.1, p.2.1.1) + A (stepSucc p.1 p.2.1.1, p.2.1.2) -
    A (stepSucc p.1 p.2.1.2, p.2.1.1) - A (p.1, p.2.1.2)

/-- Abelianized discrete Bianchi identity (`d² A = 0` on every 3-cube `(x, μ, ν, ρ)`). -/
theorem abelian_bianchi_cube {D : ℕ} {L : Fin D → ℕ} (A : LinkD D L → ℝ)
    (x : SiteD D L) {μ ν ρ : Fin D} (hμν : μ < ν) (hνρ : ν < ρ) :
    let hμρ : μ < ρ := hμν.trans hνρ
    (abelianCurvature A (stepSucc x ρ, ⟨(μ, ν), hμν⟩) -
      abelianCurvature A (x, ⟨(μ, ν), hμν⟩)) +
    (abelianCurvature A (x, ⟨(μ, ρ), hμρ⟩) -
      abelianCurvature A (stepSucc x ν, ⟨(μ, ρ), hμρ⟩)) +
    (abelianCurvature A (stepSucc x μ, ⟨(ν, ρ), hνρ⟩) -
      abelianCurvature A (x, ⟨(ν, ρ), hνρ⟩)) = 0 := by
  intro hμρ
  unfold abelianCurvature
  dsimp only
  have hc1 := stepSucc_comm x μ ν
  have hc2 := stepSucc_comm x μ ρ
  have hc3 := stepSucc_comm x ν ρ
  rw [hc1, hc2, hc3]
  ring

/-! ### Weak-Coupling Cartan Quadratic Expansion and Laplacian -/

theorem su3_diag_plaquette_quad_bound (θ₁ θ₂ : ℝ) :
    |3 - (Real.cos θ₁ + Real.cos θ₂ + Real.cos (θ₁ + θ₂)) -
        (θ₁ ^ 2 + θ₁ * θ₂ + θ₂ ^ 2)| ≤
      (1 / 24 : ℝ) * (θ₁ ^ 4 + θ₂ ^ 4 + (θ₁ + θ₂) ^ 4) := by
  have h1c : ∀ x : ℝ, |1 - Real.cos x - x ^ 2 / 2| ≤ x ^ 4 / 24 := by
    intro x
    wlog hx : 0 ≤ x generalizing x
    · have h4 : (-x) ^ 4 = x ^ 4 := by ring
      have := this (-x) (by linarith)
      simpa [Real.cos_neg, h4] using this
    let f₁ : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hf₁_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f₁ t := fun t ht => by
      have hderiv : ∀ u : ℝ, HasDerivAt f₁ (u - Real.sin u) u := fun u => by
        have hc := Real.hasDerivAt_cos u
        have hp := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)
        convert hc.sub hp using 1
        ring
      have hm : MonotoneOn f₁ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (Real.continuous_cos.sub (continuous_const.sub
            ((continuous_pow 2).div_const 2))).continuousOn
          (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hderiv u).deriv]
            linarith [Real.sin_le (interior_subset hu : (0 : ℝ) ≤ u)])
      have hg := hm (by norm_num : (0 : ℝ) ∈ Set.Ici 0) ht ht
      have h0 : f₁ 0 = 0 := by dsimp [f₁]; simp
      linarith
    let f₂ : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
    have hf₂_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f₂ t := fun t ht => by
      have hderiv : ∀ u : ℝ, HasDerivAt f₂ (Real.cos u - (1 - u ^ 2 / 2)) u := fun u => by
        have hs := Real.hasDerivAt_sin u
        have hp := (hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)
        exact (hs.sub hp).congr_deriv (by ring)
      have hm : MonotoneOn f₂ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (Real.continuous_sin.sub (continuous_id.sub
            ((continuous_pow 3).div_const 6))).continuousOn
          (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hderiv u).deriv]
            exact hf₁_nn u (interior_subset hu))
      have hg := hm (by norm_num : (0 : ℝ) ∈ Set.Ici 0) ht ht
      have h0 : f₂ 0 = 0 := by dsimp [f₂]; simp
      linarith
    let f₃ : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
    have hf₃_nn : 0 ≤ f₃ x := by
      have hderiv : ∀ u : ℝ, HasDerivAt f₃ (Real.sin u - (u - u ^ 3 / 6)) u := fun u => by
        have hc := Real.hasDerivAt_cos u
        have hp := ((hasDerivAt_const u (1 : ℝ)).sub
          ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)
        convert hp.sub hc using 1
        ring
      have hm : MonotoneOn f₃ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
            ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
          (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hderiv u).deriv]
            exact hf₂_nn u (interior_subset hu))
      have hg := hm (by norm_num : (0 : ℝ) ∈ Set.Ici 0) hx hx
      have h0 : f₃ 0 = 0 := by dsimp [f₃]; simp
      linarith
    have hlow := hf₁_nn x hx
    dsimp [f₁, f₃] at hlow hf₃_nn
    rw [abs_le]
    constructor <;> linarith
  have hsum :
      3 - (Real.cos θ₁ + Real.cos θ₂ + Real.cos (θ₁ + θ₂)) - (θ₁ ^ 2 + θ₁ * θ₂ + θ₂ ^ 2) =
        (1 - Real.cos θ₁ - θ₁ ^ 2 / 2) + (1 - Real.cos θ₂ - θ₂ ^ 2 / 2) +
          (1 - Real.cos (θ₁ + θ₂) - (θ₁ + θ₂) ^ 2 / 2) := by ring
  rw [hsum]
  calc
    |(1 - Real.cos θ₁ - θ₁ ^ 2 / 2) + (1 - Real.cos θ₂ - θ₂ ^ 2 / 2) +
        (1 - Real.cos (θ₁ + θ₂) - (θ₁ + θ₂) ^ 2 / 2)|
        ≤ |(1 - Real.cos θ₁ - θ₁ ^ 2 / 2) + (1 - Real.cos θ₂ - θ₂ ^ 2 / 2)| +
            |1 - Real.cos (θ₁ + θ₂) - (θ₁ + θ₂) ^ 2 / 2| := abs_add_le _ _
    _ ≤ (|1 - Real.cos θ₁ - θ₁ ^ 2 / 2| + |1 - Real.cos θ₂ - θ₂ ^ 2 / 2|) +
          |1 - Real.cos (θ₁ + θ₂) - (θ₁ + θ₂) ^ 2 / 2| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (θ₁ ^ 4 / 24 + θ₂ ^ 4 / 24) + (θ₁ + θ₂) ^ 4 / 24 :=
          add_le_add (add_le_add (h1c θ₁) (h1c θ₂)) (h1c (θ₁ + θ₂))
    _ = (1 / 24 : ℝ) * (θ₁ ^ 4 + θ₂ ^ 4 + (θ₁ + θ₂) ^ 4) := by ring

/-- Weak-coupling quadratic Dirichlet chain equals Part I discrete Laplacian (`summation_by_parts`):
`(1 / (2 a)) ∑_k (φ₀(k + 1) - φ₀(k))² = (a / 2) φᵀ (-Δ_n) φ`. -/
theorem su3d_cartan_dirichlet_eq_laplacian (n : ℕ) {a : ℝ} (ha : a ≠ 0) (φ : Fin n → ℝ) :
    ∑ k ∈ Finset.range (n + 1), (zeroPad n φ (k + 1) - zeroPad n φ k) ^ 2 / (2 * a) =
      (a / 2) * dotProduct φ (laplacianMat n a *ᵥ φ) := by
  rw [summation_by_parts n a φ, ← Fin.sum_univ_eq_sum_range (f := fun k =>
    (zeroPad n φ (k + 1) - zeroPad n φ k) ^ 2 / (2 * a)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [ha]

end

end BotgeAnalysisLean
