/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3DElitzur
public import BotgeAnalysisLean.SU3OSReflection

/-!
# Higher-Dimensional Osterwalder–Schrader Reflection Positivity and Transfer Operator `T_D`

Lifts Part II's 2D OS reflection positivity and Wilson transfer operator to arbitrary spacetime
dimension `D = d + 1` on `SU(3)^|E_s|`:
1. Gauge-averaged electric transfer kernel `su3dElecKernel β u v` and symmetric magnetic-weighted
   transfer kernel `su3dTransferKernel β u v` on `LinkConfigD d L_s`.
2. Half-space cylinder configuration `CylinderConfigD d L_s T` and reflected double lattice
   `ReflectConfigD d L_s T` with time-reflection involution `reflectThetaD`, proving multi-slice
   OS reflection positivity `su3d_os_reflection_positivity` and `_real`.
3. Self-adjoint positive semidefinite spatial-gauge-invariant Wilson transfer operator
   `su3dTransferOp d L_s β` on `L²(LinkConfigD d L_s, linkHaarD d L_s)`.
4. Exact periodic torus partition trace `su3d_torus_partition_eq_transfer_trace` and abstract
   Cauchy–Schwarz OS log-convexity (`su3d_osCorrelator_log_convex`) & monotone effective mass
   (`su3d_osEffectiveMass_antitone`).
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### Measure-Preserving Helpers on Finite Products of `SU(3)` -/

private theorem measurePreserving_pi_su3_inv {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun U : ι → SU3 => fun i => (U i)⁻¹)
      (Measure.pi fun _ : ι => su3Haar) (Measure.pi fun _ : ι => su3Haar) := by
  have hm : Measurable (fun (U : ι → SU3) (i : ι) => (U i)⁻¹) :=
    measurable_pi_iff.mpr fun i =>
      measurePreserving_su3Haar_inv.measurable.comp (measurable_pi_apply i)
  refine ⟨hm, (Measure.pi_eq fun E hE => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hE)]
  have hpre : (fun (U : ι → SU3) (i : ι) => (U i)⁻¹) ⁻¹' (Set.univ.pi E) =
      Set.univ.pi fun i => Inv.inv ⁻¹' E i := by
    ext U; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ =>
    measurePreserving_su3Haar_inv.measure_preimage (hE i).nullMeasurableSet

private theorem measurePreserving_gaugeHaarD_inv {d : ℕ} {L_s : Fin d → ℕ} :
    MeasurePreserving (fun c : GaugeTransformD d L_s => fun x => (c x)⁻¹)
      (gaugeHaarD d L_s) (gaugeHaarD d L_s) := by
  unfold gaugeHaarD
  exact measurePreserving_pi_su3_inv

private theorem measurePreserving_gaugeHaarD_conj {d : ℕ} {L_s : Fin d → ℕ}
    (g h : GaugeTransformD d L_s) :
    MeasurePreserving (fun c : GaugeTransformD d L_s => fun x => (h x)⁻¹ * c x * g x)
      (gaugeHaarD d L_s) (gaugeHaarD d L_s) := by
  have hcoord : ∀ x : SiteD d L_s,
      MeasurePreserving (fun y : SU3 => (h x)⁻¹ * y * g x) su3Haar su3Haar := fun x =>
    (measurePreserving_su3Haar_mul_right (g x)).comp
      (measurePreserving_su3Haar_mul_left (h x)⁻¹)
  have hm : Measurable (fun (c : GaugeTransformD d L_s) (x : SiteD d L_s) =>
      (h x)⁻¹ * c x * g x) :=
    measurable_pi_iff.mpr fun x => (hcoord x).measurable.comp (measurable_pi_apply x)
  refine ⟨hm, (Measure.pi_eq fun E hE => ?_).symm⟩
  unfold gaugeHaarD
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hE)]
  have hpre : (fun (c : GaugeTransformD d L_s) (x : SiteD d L_s) => (h x)⁻¹ * c x * g x) ⁻¹'
      (Set.univ.pi E) = Set.univ.pi fun x => (fun y => (h x)⁻¹ * y * g x) ⁻¹' E x := by
    ext c; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun x _ => (hcoord x).measure_preimage (hE x).nullMeasurableSet

private theorem continuous_su3TransferKernel_of (β : ℝ) {X : Type*} [TopologicalSpace X]
    {f g : X → SU3} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => su3TransferKernel β (f x) (g x)) := by
  unfold su3TransferKernel
  refine Real.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_re.comp (SU3.continuous_trace.comp (hf.mul hg.inv))))

private theorem su3_trace_inv_re (U : SU3) : (U⁻¹).mat.trace.re = U.mat.trace.re := by
  have hinv : (U⁻¹).mat = U.matᴴ := SU3.mat_inv U
  rw [hinv, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

private theorem su3Vec_abs_le_one (U : SU3) (a : Fin 3 × Fin 3 × Bool) :
    |su3Vec U a| ≤ 1 := by
  have hdiag : (U.matᴴ * U.mat) a.2.1 a.2.1 = 1 := by
    rw [U.conjTranspose_mul_self]; simp
  have hc := congrArg Complex.re hdiag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.one_re] at hc
  have hnsq : Complex.normSq (U.mat a.1 a.2.1) ≤ 1 := by
    have hsum : ∑ k : Fin 3, Complex.normSq (U.mat k a.2.1) = 1 := by
      rw [← hc, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq]
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U.mat k a.2.1))
      (Finset.mem_univ a.1)
  have hre : |(U.mat a.1 a.2.1).re| ≤ 1 := by
    have hsq : (U.mat a.1 a.2.1).re ^ 2 ≤ 1 :=
      le_trans (by rw [Complex.normSq_apply]; nlinarith [sq_nonneg (U.mat a.1 a.2.1).im]) hnsq
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have him : |(U.mat a.1 a.2.1).im| ≤ 1 := by
    have hsq : (U.mat a.1 a.2.1).im ^ 2 ≤ 1 :=
      le_trans (by rw [Complex.normSq_apply]; nlinarith [sq_nonneg (U.mat a.1 a.2.1).re]) hnsq
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rcases a with ⟨i, j, b⟩
  cases b <;> simpa [su3Vec] using (by first | exact hre | exact him)

/-! ### D-Dimensional Spatial-Slice Wilson Transfer Kernel -/

/-- Gauge-averaged electric plaquette transfer kernel between spatial configurations
`u, v : LinkConfigD d L_s`. -/
noncomputable def su3dElecKernel {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (u v : LinkConfigD d L_s) : ℝ :=
  ∫ c : GaugeTransformD d L_s,
    (∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD c u e) (v e)) ∂gaugeHaarD d L_s

/-- Symmetric magnetic-weighted `D`-dimensional Wilson transfer kernel `K_D(β; u, v)`. -/
noncomputable def su3dTransferKernel {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (u v : LinkConfigD d L_s) : ℝ :=
  Real.exp (-(wilsonActionD β u) / 2) * su3dElecKernel β u v *
    Real.exp (-(wilsonActionD β v) / 2)

private theorem continuous_elec_prod {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (u v : LinkConfigD d L_s) :
    Continuous (fun c : GaugeTransformD d L_s =>
      ∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD c u e) (v e)) := by
  refine continuous_finsetProd Finset.univ fun e _ => ?_
  refine continuous_su3TransferKernel_of β ?_ continuous_const
  unfold gaugeActD
  exact ((continuous_apply e.1).mul continuous_const).mul
    (continuous_inv.comp (continuous_apply (stepSucc e.1 e.2)))

theorem su3dElecKernel_pos {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ) (u v : LinkConfigD d L_s) :
    0 < su3dElecKernel β u v := by
  unfold su3dElecKernel
  let f : GaugeTransformD d L_s → ℝ := fun c =>
    ∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD c u e) (v e)
  have hf_int : Integrable f (gaugeHaarD d L_s) :=
    (continuous_elec_prod β u v).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlo : ∀ c : GaugeTransformD d L_s,
      Real.exp (-|β| * (Fintype.card (LinkD d L_s) : ℝ)) ≤ f c := fun c => by
    calc
      Real.exp (-|β| * (Fintype.card (LinkD d L_s) : ℝ))
          = ∏ _e : LinkD d L_s, Real.exp (-|β|) := by
            simp [← Real.exp_nat_mul, mul_comm, neg_mul]
      _ ≤ f c :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
            (fun e _ => exp_neg_abs_le_su3TransferKernel β _ _)
  have hle : Real.exp (-|β| * (Fintype.card (LinkD d L_s) : ℝ)) ≤ ∫ c, f c ∂gaugeHaarD d L_s := by
    calc
      Real.exp (-|β| * (Fintype.card (LinkD d L_s) : ℝ))
          = ∫ _c : GaugeTransformD d L_s,
              Real.exp (-|β| * (Fintype.card (LinkD d L_s) : ℝ)) ∂gaugeHaarD d L_s := by
            simp [Measure.real]
      _ ≤ ∫ c, f c ∂gaugeHaarD d L_s := integral_mono (integrable_const _) hf_int hlo
  exact lt_of_lt_of_le (Real.exp_pos _) hle

theorem su3dElecKernel_le {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ) (u v : LinkConfigD d L_s) :
    su3dElecKernel β u v ≤ Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) := by
  unfold su3dElecKernel
  let f : GaugeTransformD d L_s → ℝ := fun c =>
    ∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD c u e) (v e)
  have hf_int : Integrable f (gaugeHaarD d L_s) :=
    (continuous_elec_prod β u v).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhi : ∀ c : GaugeTransformD d L_s,
      f c ≤ Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) := fun c => by
    calc
      f c ≤ ∏ _e : LinkD d L_s, Real.exp |β| :=
        Finset.prod_le_prod₀ (fun _ _ => (su3TransferKernel_pos β _ _).le)
          (fun e _ => su3TransferKernel_le_exp_abs β _ _)
      _ = Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) := by
        simp [← Real.exp_nat_mul, mul_comm]
  calc
    ∫ c, f c ∂gaugeHaarD d L_s
        ≤ ∫ _c : GaugeTransformD d L_s,
            Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) ∂gaugeHaarD d L_s :=
          integral_mono hf_int (integrable_const _) hhi
    _ = Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) := by simp [Measure.real]

theorem continuous_su3dElecKernel {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ) :
    Continuous (fun p : LinkConfigD d L_s × LinkConfigD d L_s =>
      su3dElecKernel β p.1 p.2) := by
  let F : (LinkConfigD d L_s × LinkConfigD d L_s) → GaugeTransformD d L_s → ℝ := fun p c =>
    ∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD c p.1 e) (p.2 e)
  have hF_meas : ∀ p, AEStronglyMeasurable (F p) (gaugeHaarD d L_s) := fun p =>
    (continuous_elec_prod β p.1 p.2).aestronglyMeasurable
  have hF_cont : ∀ c : GaugeTransformD d L_s, Continuous (fun p => F p c) := fun c => by
    dsimp [F]
    refine continuous_finsetProd Finset.univ fun e _ => ?_
    refine continuous_su3TransferKernel_of β ?_ ((continuous_apply e).comp continuous_snd)
    unfold gaugeActD
    exact (continuous_const.mul ((continuous_apply e).comp continuous_fst)).mul continuous_const
  refine continuous_of_dominated hF_meas (fun p => ae_of_all _ fun c => ?_)
    (integrable_const (Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)))) (ae_of_all _ hF_cont)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ =>
    (su3TransferKernel_pos β _ _).le)]
  calc
    F p c ≤ ∏ _e : LinkD d L_s, Real.exp |β| :=
      Finset.prod_le_prod₀ (fun _ _ => (su3TransferKernel_pos β _ _).le)
        (fun e _ => su3TransferKernel_le_exp_abs β _ _)
    _ = Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) := by
      simp [← Real.exp_nat_mul, mul_comm]

theorem su3dElecKernel_gauge {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (g h : GaugeTransformD d L_s) (u v : LinkConfigD d L_s) :
    su3dElecKernel β (gaugeActD g u) (gaugeActD h v) = su3dElecKernel β u v := by
  unfold su3dElecKernel
  have hshift :
      (fun c : GaugeTransformD d L_s =>
          ∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD c (gaugeActD g u) e)
            (gaugeActD h v e)) =
        fun c => ∏ e : LinkD d L_s, su3TransferKernel β
          (gaugeActD (fun x => (h x)⁻¹ * c x * g x) u e) (v e) := by
    funext c
    refine Finset.prod_congr rfl fun e _ => ?_
    have h1 : gaugeActD c (gaugeActD g u) e =
        h e.1 * gaugeActD (fun x => (h x)⁻¹ * c x * g x) u e * (h (stepSucc e.1 e.2))⁻¹ := by
      simp [gaugeActD, _root_.mul_inv_rev, mul_assoc]
    have h2 : gaugeActD h v e = h e.1 * v e * (h (stepSucc e.1 e.2))⁻¹ := rfl
    rw [h1, h2, su3TransferKernel_gauge]
  rw [hshift]
  have hmp := measurePreserving_gaugeHaarD_conj g h
  have hmap :
      (∫ c : GaugeTransformD d L_s,
          ∏ e : LinkD d L_s, su3TransferKernel β
            (gaugeActD (fun x => (h x)⁻¹ * c x * g x) u e) (v e) ∂gaugeHaarD d L_s) =
        ∫ c : GaugeTransformD d L_s,
          ∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD c u e) (v e)
            ∂(Measure.map (fun c x => (h x)⁻¹ * c x * g x) (gaugeHaarD d L_s)) :=
    (integral_map hmp.measurable.aemeasurable
      (continuous_elec_prod β u v).aestronglyMeasurable).symm
  rw [hmap, hmp.map_eq]

theorem su3dElecKernel_symm {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ) (u v : LinkConfigD d L_s) :
    su3dElecKernel β u v = su3dElecKernel β v u := by
  have h1 :
      su3dElecKernel β u v =
        ∫ c : GaugeTransformD d L_s,
          (∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD (fun x => (c x)⁻¹) v e) (u e))
          ∂gaugeHaarD d L_s := by
    unfold su3dElecKernel
    refine integral_congr_ae (ae_of_all _ fun c => Finset.prod_congr rfl fun e _ => ?_)
    rw [su3TransferKernel_symm]
    have hg := su3TransferKernel_gauge β (c e.1)⁻¹ (c (stepSucc e.1 e.2)) (gaugeActD c u e) (v e)
    have hleft : (c e.1)⁻¹ * gaugeActD c u e * c (stepSucc e.1 e.2) = u e := by
      simp [gaugeActD, mul_assoc]
    have hright : (c e.1)⁻¹ * v e * c (stepSucc e.1 e.2) =
        gaugeActD (fun x => (c x)⁻¹) v e := by
      simp [gaugeActD]
    rw [hleft, hright] at hg
    rw [su3TransferKernel_symm, ← hg, su3TransferKernel_symm]
  rw [h1]
  have hmp := measurePreserving_gaugeHaarD_inv (d := d) (L_s := L_s)
  have hmap :
      (∫ c : GaugeTransformD d L_s,
          ∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD (fun x => (c x)⁻¹) v e) (u e)
          ∂gaugeHaarD d L_s) =
        su3dElecKernel β v u := by
    have hi := integral_map (μ := gaugeHaarD d L_s) hmp.measurable.aemeasurable
      (continuous_elec_prod β v u).aestronglyMeasurable
    rw [hmp.map_eq] at hi
    exact hi.symm
  exact hmap

theorem su3dElecKernel_eq_double_integral {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (u v : LinkConfigD d L_s) :
    su3dElecKernel β u v =
      ∫ g₁ : GaugeTransformD d L_s, ∫ g₂ : GaugeTransformD d L_s,
        (∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD g₁ u e) (gaugeActD g₂ v e))
        ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s := by
  have hconst : ∀ g₂ : GaugeTransformD d L_s,
      su3dElecKernel β u v =
        ∫ g₁ : GaugeTransformD d L_s,
          (∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD g₁ u e) (gaugeActD g₂ v e))
          ∂gaugeHaarD d L_s := fun g₂ => by
    have hg := su3dElecKernel_gauge β (fun _ => 1) g₂ u v
    rw [gaugeActD_one] at hg
    rw [← hg]
    rfl
  have havg : su3dElecKernel β u v =
      ∫ g₂ : GaugeTransformD d L_s, ∫ g₁ : GaugeTransformD d L_s,
        (∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD g₁ u e) (gaugeActD g₂ v e))
        ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s := by
    calc
      su3dElecKernel β u v
          = ∫ _g₂ : GaugeTransformD d L_s, su3dElecKernel β u v ∂gaugeHaarD d L_s := by
            simp [Measure.real]
      _ = ∫ g₂ : GaugeTransformD d L_s, ∫ g₁ : GaugeTransformD d L_s,
            (∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD g₁ u e) (gaugeActD g₂ v e))
            ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s := integral_congr_ae (ae_of_all _ hconst)
  rw [havg]
  let G : GaugeTransformD d L_s → GaugeTransformD d L_s → ℝ := fun g₂ g₁ =>
    ∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD g₁ u e) (gaugeActD g₂ v e)
  have hcont : Continuous (Function.uncurry G) := by
    refine continuous_finsetProd Finset.univ fun e _ => continuous_su3TransferKernel_of β ?_ ?_
    · unfold gaugeActD
      exact (((continuous_apply e.1).comp continuous_snd).mul continuous_const).mul
        (continuous_inv.comp ((continuous_apply (stepSucc e.1 e.2)).comp continuous_snd))
    · unfold gaugeActD
      exact (((continuous_apply e.1).comp continuous_fst).mul continuous_const).mul
        (continuous_inv.comp ((continuous_apply (stepSucc e.1 e.2)).comp continuous_fst))
  exact integral_integral_swap (f := G)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem su3dTransferKernel_pos {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ) (u v : LinkConfigD d L_s) :
    0 < su3dTransferKernel β u v :=
  mul_pos (mul_pos (Real.exp_pos _) (su3dElecKernel_pos β u v)) (Real.exp_pos _)

theorem wilsonActionD_abs_le {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (U : LinkConfigD D L) :
    |wilsonActionD β U| ≤ 2 * |β| * (Fintype.card (PlaqD D L) : ℝ) := by
  unfold wilsonActionD
  rw [abs_mul]
  have hsum : |∑ p : PlaqD D L, (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)| ≤
      2 * (Fintype.card (PlaqD D L) : ℝ) := by
    calc
      |∑ p : PlaqD D L, (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)|
          ≤ ∑ p : PlaqD D L, |1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : PlaqD D L, (2 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h1 := abs_le.mp (plaquetteD U p).abs_trace_re_le_three_d
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = 2 * (Fintype.card (PlaqD D L) : ℝ) := by simp [mul_comm]
  calc
    |β| * |∑ p : PlaqD D L, (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)|
        ≤ |β| * (2 * (Fintype.card (PlaqD D L) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 2 * |β| * (Fintype.card (PlaqD D L) : ℝ) := by ring

theorem su3dTransferKernel_le {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ) (u v : LinkConfigD d L_s) :
    su3dTransferKernel β u v ≤
      Real.exp (2 * |β| * (Fintype.card (PlaqD d L_s) : ℝ) +
        |β| * (Fintype.card (LinkD d L_s) : ℝ)) := by
  unfold su3dTransferKernel
  have hu : -(wilsonActionD β u) / 2 ≤ |β| * (Fintype.card (PlaqD d L_s) : ℝ) := by
    have h := (abs_le.mp (wilsonActionD_abs_le β u)).1; linarith
  have hv : -(wilsonActionD β v) / 2 ≤ |β| * (Fintype.card (PlaqD d L_s) : ℝ) := by
    have h := (abs_le.mp (wilsonActionD_abs_le β v)).1; linarith
  calc
    Real.exp (-(wilsonActionD β u) / 2) * su3dElecKernel β u v *
        Real.exp (-(wilsonActionD β v) / 2)
        ≤ Real.exp (|β| * (Fintype.card (PlaqD d L_s) : ℝ)) *
            Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) *
            Real.exp (|β| * (Fintype.card (PlaqD d L_s) : ℝ)) := by
          refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hu) (su3dElecKernel_le β u v)
            (su3dElecKernel_pos β u v).le (Real.exp_pos _).le) (Real.exp_le_exp.mpr hv)
            (Real.exp_pos _).le (by positivity)
    _ = Real.exp (2 * |β| * (Fintype.card (PlaqD d L_s) : ℝ) +
          |β| * (Fintype.card (LinkD d L_s) : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; ring

theorem continuous_su3dTransferKernel {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ) :
    Continuous (fun p : LinkConfigD d L_s × LinkConfigD d L_s =>
      su3dTransferKernel β p.1 p.2) :=
  ((Real.continuous_exp.comp
    (((continuous_wilsonActionD β).comp continuous_fst).neg.div_const 2)).mul
    (continuous_su3dElecKernel β)).mul
    (Real.continuous_exp.comp
      (((continuous_wilsonActionD β).comp continuous_snd).neg.div_const 2))

theorem su3dTransferKernel_symm {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ) (u v : LinkConfigD d L_s) :
    su3dTransferKernel β u v = su3dTransferKernel β v u := by
  unfold su3dTransferKernel
  rw [su3dElecKernel_symm]
  ring

theorem su3dTransferKernel_gauge {d : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (g h : GaugeTransformD d L_s) (u v : LinkConfigD d L_s) :
    su3dTransferKernel β (gaugeActD g u) (gaugeActD h v) = su3dTransferKernel β u v := by
  unfold su3dTransferKernel
  rw [wilsonActionD_gaugeActD, wilsonActionD_gaugeActD, su3dElecKernel_gauge]

/-- Core Frobenius-Gram integral positivity for `su3dElecKernel` at any `0 ≤ β`. -/
theorem su3dElecKernel_integral_pos {d : ℕ} {L_s : Fin d → ℕ} {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β) (b : α → LinkConfigD d L_s) (hb : Measurable b)
    (w : α → ℂ) (hw : Integrable w μ) :
    0 ≤ (∫ x : α, ∫ y : α, star (w x) * (su3dElecKernel β (b x) (b y) : ℂ) * w y ∂μ ∂μ).re ∧
      (∫ x : α, ∫ y : α, star (w x) * (su3dElecKernel β (b x) (b y) : ℂ) * w y ∂μ ∂μ).im = 0 := by
  let ν : Measure (α × GaugeTransformD d L_s) := μ.prod (gaugeHaarD d L_s)
  let slice : α × GaugeTransformD d L_s → LinkConfigD d L_s := fun p => gaugeActD p.2 (b p.1)
  have hslice_meas : Measurable slice := by
    refine measurable_pi_iff.mpr fun e => ?_
    unfold slice gaugeActD
    have hm1 : Measurable (fun p : α × GaugeTransformD d L_s => p.2 e.1) :=
      (measurable_pi_apply e.1).comp measurable_snd
    have hm2 : Measurable (fun p : α × GaugeTransformD d L_s => b p.1 e) :=
      (measurable_pi_apply e).comp (hb.comp measurable_fst)
    have hm3 : Measurable (fun p : α × GaugeTransformD d L_s => (p.2 (stepSucc e.1 e.2))⁻¹) :=
      continuous_inv.measurable.comp ((measurable_pi_apply (stepSucc e.1 e.2)).comp measurable_snd)
    exact (hm1.mul hm2).mul hm3
  have hw_ν : Integrable (fun p : α × GaugeTransformD d L_s => w p.1) ν :=
    hw.comp_fst (ν := gaugeHaarD d L_s)
  have hw_star_ν : Integrable (fun p : α × GaugeTransformD d L_s => star (w p.1)) ν :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hw_ν
  have hw_prod_int : Integrable (fun pq : (α × GaugeTransformD d L_s) ×
      (α × GaugeTransformD d L_s) => ‖w pq.1.1‖ * ‖w pq.2.1‖) (ν.prod ν) :=
    (hw_ν.norm).mul_prod (hw_ν.norm)
  have hint_prod_norm :
      (∫ pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s),
          ‖w pq.1.1‖ * ‖w pq.2.1‖ ∂(ν.prod ν)) = (∫ x, ‖w x‖ ∂μ) ^ 2 := by
    rw [integral_prod_mul (f := fun p : α × GaugeTransformD d L_s => ‖w p.1‖)
      (g := fun q : α × GaugeTransformD d L_s => ‖w q.1‖)]
    have h1 : (∫ p : α × GaugeTransformD d L_s, ‖w p.1‖ ∂ν) = ∫ x, ‖w x‖ ∂μ := by
      rw [integral_prod _ hw_ν.norm]; simp [Measure.real]
    rw [h1, sq]
  let kern : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s) → ℝ := fun pq =>
    ∏ e : LinkD d L_s, su3TransferKernel β (slice pq.1 e) (slice pq.2 e)
  have hkern_meas : Measurable kern := by
    refine Finset.measurable_prod Finset.univ fun e _ => ?_
    unfold su3TransferKernel
    refine Real.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_re.measurable.comp (SU3.continuous_trace.measurable.comp ?_)))
    have ha : Measurable (fun pq : (α × GaugeTransformD d L_s) ×
        (α × GaugeTransformD d L_s) => slice pq.1 e) :=
      (measurable_pi_apply e).comp (hslice_meas.comp measurable_fst)
    have hb' : Measurable (fun pq : (α × GaugeTransformD d L_s) ×
        (α × GaugeTransformD d L_s) => (slice pq.2 e)⁻¹) :=
      continuous_inv.measurable.comp
        ((measurable_pi_apply e).comp (hslice_meas.comp measurable_snd))
    exact ha.mul hb'
  have hkern_le : ∀ pq, 0 ≤ kern pq ∧
      kern pq ≤ Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) := fun pq => by
    refine ⟨Finset.prod_nonneg fun _ _ => (su3TransferKernel_pos β _ _).le, ?_⟩
    calc
      kern pq ≤ ∏ _e : LinkD d L_s, Real.exp |β| :=
        Finset.prod_le_prod₀ (fun _ _ => (su3TransferKernel_pos β _ _).le)
          (fun e _ => su3TransferKernel_le_exp_abs β _ _)
      _ = Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) := by
        simp [← Real.exp_nat_mul, mul_comm]
  have hkern_eq_dot : ∀ pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s),
      kern pq = Real.exp ((β / 3) *
        ∑ ea : LinkD d L_s × (Fin 3 × Fin 3 × Bool),
          su3Vec (slice pq.1 ea.1) ea.2 * su3Vec (slice pq.2 ea.1) ea.2) := fun pq => by
    dsimp [kern]
    unfold su3TransferKernel
    rw [← Real.exp_sum, ← Finset.mul_sum (s := Finset.univ)]
    refine congrArg Real.exp (congrArg ((β / 3) * ·) ?_)
    rw [Fintype.sum_prod_type (fun ea : LinkD d L_s × (Fin 3 × Fin 3 × Bool) =>
      su3Vec (slice pq.1 ea.1) ea.2 * su3Vec (slice pq.2 ea.1) ea.2)]
    refine Finset.sum_congr rfl fun (e : LinkD d L_s) _ => ?_
    exact trace_mul_inv_re_eq_dot (slice pq.1 e) (slice pq.2 e)
  have hstep1 :
      (∫ x, ∫ y, star (w x) * (su3dElecKernel β (b x) (b y) : ℂ) * w y ∂μ ∂μ) =
        ∫ pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s),
          star (w pq.1.1) * w pq.2.1 * (kern pq : ℂ) ∂(ν.prod ν) := by
    have hinner_eq : ∀ x y : α,
        star (w x) * (su3dElecKernel β (b x) (b y) : ℂ) * w y =
          ∫ g₁ : GaugeTransformD d L_s, ∫ g₂ : GaugeTransformD d L_s,
            star (w x) * w y * (kern ((x, g₁), (y, g₂)) : ℂ)
            ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s := by
      intro x y
      rw [su3dElecKernel_eq_double_integral]
      have hreal :
          ((∫ g₁ : GaugeTransformD d L_s, ∫ g₂ : GaugeTransformD d L_s,
              kern ((x, g₁), (y, g₂)) ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s : ℝ) : ℂ) =
            ∫ g₁ : GaugeTransformD d L_s, ∫ g₂ : GaugeTransformD d L_s,
              (kern ((x, g₁), (y, g₂)) : ℂ) ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s := by
        have h1 : (fun g₁ : GaugeTransformD d L_s =>
            ((∫ g₂ : GaugeTransformD d L_s,
                kern ((x, g₁), (y, g₂)) ∂gaugeHaarD d L_s : ℝ) : ℂ)) =
            fun g₁ => ∫ g₂ : GaugeTransformD d L_s,
              (kern ((x, g₁), (y, g₂)) : ℂ) ∂gaugeHaarD d L_s := by
          funext g₁; exact (integral_ofReal).symm
        calc
          ((∫ g₁ : GaugeTransformD d L_s, ∫ g₂ : GaugeTransformD d L_s,
              kern ((x, g₁), (y, g₂)) ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s : ℝ) : ℂ)
              = ∫ g₁ : GaugeTransformD d L_s,
                  ((∫ g₂ : GaugeTransformD d L_s,
                      kern ((x, g₁), (y, g₂)) ∂gaugeHaarD d L_s : ℝ) : ℂ)
                  ∂gaugeHaarD d L_s := (integral_ofReal).symm
          _ = ∫ g₁ : GaugeTransformD d L_s, ∫ g₂ : GaugeTransformD d L_s,
                (kern ((x, g₁), (y, g₂)) : ℂ) ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s := by rw [h1]
      rw [hreal]
      have hconst1 :
          star (w x) * (∫ g₁ : GaugeTransformD d L_s, ∫ g₂ : GaugeTransformD d L_s,
              (kern ((x, g₁), (y, g₂)) : ℂ) ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s) * w y =
            (star (w x) * w y) * ∫ g₁ : GaugeTransformD d L_s, ∫ g₂ : GaugeTransformD d L_s,
              (kern ((x, g₁), (y, g₂)) : ℂ) ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s := by ring
      rw [hconst1, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun g₁ => ?_)
      exact (integral_const_mul (star (w x) * w y)
        (fun g₂ : GaugeTransformD d L_s => (kern ((x, g₁), (y, g₂)) : ℂ))).symm
    let F_pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s) → ℂ := fun pq =>
      star (w pq.1.1) * w pq.2.1 * (kern pq : ℂ)
    have hF_int : Integrable F_pq (ν.prod ν) := by
      have hF_meas : AEStronglyMeasurable F_pq (ν.prod ν) :=
        ((hw_star_ν.aestronglyMeasurable.comp_fst).mul
          (hw_ν.aestronglyMeasurable.comp_snd)).mul
          (Complex.continuous_ofReal.measurable.comp hkern_meas).aestronglyMeasurable
      refine (hw_prod_int.const_mul (Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)))).mono'
        hF_meas (ae_of_all _ fun pq => ?_)
      dsimp [F_pq]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_of_nonneg (hkern_le pq).1]
      calc
        ‖w pq.1.1‖ * ‖w pq.2.1‖ * kern pq
            ≤ (‖w pq.1.1‖ * ‖w pq.2.1‖) * Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) :=
              mul_le_mul_of_nonneg_left (hkern_le pq).2 (by positivity)
        _ = Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) * (‖w pq.1.1‖ * ‖w pq.2.1‖) := by
            ring
    rw [integral_prod _ hF_int]
    have houter :
        (∫ p : α × GaugeTransformD d L_s, ∫ q : α × GaugeTransformD d L_s, F_pq (p, q) ∂ν ∂ν) =
          ∫ x : α, ∫ g₁ : GaugeTransformD d L_s,
            (∫ y : α, ∫ g₂ : GaugeTransformD d L_s, F_pq ((x, g₁), (y, g₂))
              ∂gaugeHaarD d L_s ∂μ) ∂gaugeHaarD d L_s ∂μ := by
      rw [integral_prod _ hF_int.integral_prod_left]
      refine integral_congr_ae (ae_of_all _ fun x =>
        integral_congr_ae (ae_of_all _ fun g₁ => ?_))
      have hq_int : Integrable (fun q : α × GaugeTransformD d L_s => F_pq ((x, g₁), q)) ν := by
        have hqm : AEStronglyMeasurable (fun q : α × GaugeTransformD d L_s =>
            F_pq ((x, g₁), q)) ν := by
          dsimp [F_pq]
          exact ((aestronglyMeasurable_const (b := star (w x))).mul
            hw_ν.aestronglyMeasurable).mul
            (Complex.continuous_ofReal.measurable.comp
              (hkern_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        refine (hw_ν.norm.const_mul
          (‖w x‖ * Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)))).mono'
            hqm (ae_of_all _ fun q => ?_)
        dsimp [F_pq]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
          abs_of_nonneg (hkern_le ((x, g₁), q)).1]
        calc
          ‖w x‖ * ‖w q.1‖ * kern ((x, g₁), q)
              ≤ ‖w x‖ * ‖w q.1‖ * Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) :=
                mul_le_mul_of_nonneg_left (hkern_le ((x, g₁), q)).2 (by positivity)
          _ = ‖w x‖ * Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) * ‖w q.1‖ := by ring
      exact integral_prod _ hq_int
    rw [houter]
    have hswap : ∀ x : α,
        (∫ g₁ : GaugeTransformD d L_s, ∫ y : α, ∫ g₂ : GaugeTransformD d L_s,
            F_pq ((x, g₁), (y, g₂)) ∂gaugeHaarD d L_s ∂μ ∂gaugeHaarD d L_s) =
          ∫ y : α, ∫ g₁ : GaugeTransformD d L_s, ∫ g₂ : GaugeTransformD d L_s,
            F_pq ((x, g₁), (y, g₂)) ∂gaugeHaarD d L_s ∂gaugeHaarD d L_s ∂μ := fun x => by
      have hint_xy : Integrable (fun p : GaugeTransformD d L_s × α =>
          ∫ g₂ : GaugeTransformD d L_s, F_pq ((x, p.1), (p.2, g₂)) ∂gaugeHaarD d L_s)
          ((gaugeHaarD d L_s).prod μ) := by
        have hp_int : Integrable (fun r : GaugeTransformD d L_s × (α × GaugeTransformD d L_s) =>
            F_pq ((x, r.1), r.2)) ((gaugeHaarD d L_s).prod ν) := by
          have hm : AEStronglyMeasurable
              (fun r : GaugeTransformD d L_s × (α × GaugeTransformD d L_s) =>
                F_pq ((x, r.1), r.2)) ((gaugeHaarD d L_s).prod ν) := by
            dsimp [F_pq]
            exact ((aestronglyMeasurable_const (b := star (w x))).mul
              hw_ν.aestronglyMeasurable.comp_snd).mul
              (Complex.continuous_ofReal.measurable.comp
                (hkern_meas.comp ((measurable_const.prodMk measurable_fst).prodMk
                  measurable_snd))).aestronglyMeasurable
          refine ((integrable_const
            (‖w x‖ * Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)))).mul_prod
              hw_ν.norm).mono' hm (ae_of_all _ fun r => ?_)
          dsimp [F_pq]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
            abs_of_nonneg (hkern_le ((x, r.1), r.2)).1]
          calc
            ‖w x‖ * ‖w r.2.1‖ * kern ((x, r.1), r.2)
                ≤ ‖w x‖ * ‖w r.2.1‖ * Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hkern_le ((x, r.1), r.2)).2 (by positivity)
            _ = ‖w x‖ * Real.exp (|β| * (Fintype.card (LinkD d L_s) : ℝ)) * ‖w r.2.1‖ := by ring
        have hpassoc := (MeasureTheory.measurePreserving_prodAssoc (gaugeHaarD d L_s) μ
          (gaugeHaarD d L_s)).integrable_comp_emb
          (MeasurableEquiv.prodAssoc (α := GaugeTransformD d L_s) (β := α)
            (γ := GaugeTransformD d L_s)).measurableEmbedding |>.mpr hp_int
        exact hpassoc.integral_prod_left
      exact integral_integral_swap hint_xy
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hswap x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact hinner_eq x y
  rw [hstep1]
  let N : ℕ := Fintype.card (LinkD d L_s)
  let dotFn : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s) → ℝ := fun pq =>
    ∑ ea : LinkD d L_s × (Fin 3 × Fin 3 × Bool),
      su3Vec (slice pq.1 ea.1) ea.2 * su3Vec (slice pq.2 ea.1) ea.2
  have hdot_abs : ∀ pq, |dotFn pq| ≤ 3 * (N : ℝ) := fun pq => by
    have hre_sum : dotFn pq =
        ∑ e : LinkD d L_s, (slice pq.1 e * (slice pq.2 e)⁻¹).mat.trace.re := by
      dsimp [dotFn]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => (trace_mul_inv_re_eq_dot _ _).symm
    rw [hre_sum]
    calc
      |∑ e : LinkD d L_s, (slice pq.1 e * (slice pq.2 e)⁻¹).mat.trace.re|
          ≤ ∑ e : LinkD d L_s, |(slice pq.1 e * (slice pq.2 e)⁻¹).mat.trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : LinkD d L_s, (3 : ℝ) :=
            Finset.sum_le_sum fun e _ => (slice pq.1 e * (slice pq.2 e)⁻¹).abs_trace_re_le_three_d
      _ = 3 * (N : ℝ) := by simp [N, mul_comm]
  let term : ℕ → (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s) → ℂ := fun k pq =>
    star (w pq.1.1) * w pq.2.1 *
      (((β / 3) ^ k / (k.factorial : ℝ) * dotFn pq ^ k : ℝ) : ℂ)
  have hterm_meas : ∀ k, AEStronglyMeasurable (term k) (ν.prod ν) := fun k => by
    have hdot_m : Measurable dotFn := by
      refine Finset.measurable_sum Finset.univ fun ea _ => ?_
      have hvec_m : Measurable (fun U : SU3 => su3Vec U ea.2) := by
        rcases ea.2 with ⟨i, j, c⟩
        cases c
        · exact Complex.continuous_re.measurable.comp
            ((continuous_apply j).comp ((continuous_apply i).comp SU3.continuous_mat)).measurable
        · exact Complex.continuous_im.measurable.comp
            ((continuous_apply j).comp ((continuous_apply i).comp SU3.continuous_mat)).measurable
      exact (hvec_m.comp ((measurable_pi_apply ea.1).comp (hslice_meas.comp measurable_fst))).mul
        (hvec_m.comp ((measurable_pi_apply ea.1).comp (hslice_meas.comp measurable_snd)))
    exact ((hw_star_ν.aestronglyMeasurable.comp_fst).mul
      (hw_ν.aestronglyMeasurable.comp_snd)).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (hdot_m.pow_const k))).aestronglyMeasurable
  have hterm_sum : ∀ pq,
      star (w pq.1.1) * w pq.2.1 * (kern pq : ℂ) = ∑' k : ℕ, term k pq := fun pq => by
    rw [hkern_eq_dot]
    have hexp : Real.exp ((β / 3) * dotFn pq) =
        ∑' k : ℕ, (β / 3) ^ k / (k.factorial : ℝ) * dotFn pq ^ k := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      refine tsum_congr fun k => ?_
      rw [mul_pow]; ring
    have hs_r : Summable fun k : ℕ => (β / 3) ^ k / (k.factorial : ℝ) * dotFn pq ^ k := by
      refine (Real.summable_pow_div_factorial ((β / 3) * dotFn pq)).congr fun k => ?_
      rw [mul_pow]; ring
    rw [hexp, ← (Complex.hasSum_ofReal.mpr hs_r.hasSum).tsum_eq, ← tsum_mul_left]
  have hterm_bd : ∀ k pq, ‖term k pq‖ ≤
      ((β * (N : ℝ)) ^ k / (k.factorial : ℝ)) * (‖w pq.1.1‖ * ‖w pq.2.1‖) := fun k pq => by
    dsimp [term]
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_div, abs_pow, abs_pow, abs_of_nonneg (div_nonneg hβ (by norm_num)),
      abs_of_nonneg (Nat.cast_nonneg k.factorial)]
    have hpow_le : |dotFn pq| ^ k ≤ (3 * (N : ℝ)) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (hdot_abs pq) k
    have hcoef : (β / 3) ^ k / (k.factorial : ℝ) * |dotFn pq| ^ k ≤
        (β * (N : ℝ)) ^ k / (k.factorial : ℝ) := by
      calc
        (β / 3) ^ k / (k.factorial : ℝ) * |dotFn pq| ^ k
            ≤ (β / 3) ^ k / (k.factorial : ℝ) * (3 * (N : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (β * (N : ℝ)) ^ k / (k.factorial : ℝ) := by
              rw [div_mul_eq_mul_div, ← mul_pow]
              congr 1; ring
    calc
      ‖w pq.1.1‖ * ‖w pq.2.1‖ * ((β / 3) ^ k / (k.factorial : ℝ) * |dotFn pq| ^ k)
          ≤ (‖w pq.1.1‖ * ‖w pq.2.1‖) * ((β * (N : ℝ)) ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = ((β * (N : ℝ)) ^ k / (k.factorial : ℝ)) * (‖w pq.1.1‖ * ‖w pq.2.1‖) := by ring
  have hterm_norm : ∀ k, ∫⁻ pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s),
      ‖term k pq‖ₑ ∂(ν.prod ν) ≤
      ENNReal.ofReal (((β * (N : ℝ)) ^ k / (k.factorial : ℝ)) * (∫ x, ‖w x‖ ∂μ) ^ 2) := fun k => by
    have hlint : ∫⁻ pq, ‖term k pq‖ₑ ∂(ν.prod ν) ≤
        ∫⁻ pq, ENNReal.ofReal (((β * (N : ℝ)) ^ k / (k.factorial : ℝ)) *
          (‖w pq.1.1‖ * ‖w pq.2.1‖)) ∂(ν.prod ν) :=
      lintegral_mono fun pq => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hterm_bd k pq)
    have hint_k : Integrable (fun pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s) =>
        ((β * (N : ℝ)) ^ k / (k.factorial : ℝ)) * (‖w pq.1.1‖ * ‖w pq.2.1‖)) (ν.prod ν) :=
      hw_prod_int.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ => by positivity)] at hlint
    rw [integral_const_mul, hint_prod_norm] at hlint
    exact hlint
  have htsum_ne_top :
      (∑' k : ℕ, ∫⁻ pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s),
        ‖term k pq‖ₑ ∂(ν.prod ν)) ≠ ⊤ := by
    have hs_dom : Summable fun k : ℕ =>
        ((β * (N : ℝ)) ^ k / (k.factorial : ℝ)) * (∫ x, ‖w x‖ ∂μ) ^ 2 :=
      (Real.summable_pow_div_factorial (β * (N : ℝ))).mul_right _
    have hsum_le :
        (∑' k : ℕ, ∫⁻ pq, ‖term k pq‖ₑ ∂(ν.prod ν)) ≤
          ∑' k : ℕ, ENNReal.ofReal (((β * (N : ℝ)) ^ k / (k.factorial : ℝ)) *
            (∫ x, ‖w x‖ ∂μ) ^ 2) := tsum_le_tsum hterm_norm
    have hlt_top : (∑' k : ℕ, ENNReal.ofReal (((β * (N : ℝ)) ^ k / (k.factorial : ℝ)) *
        (∫ x, ‖w x‖ ∂μ) ^ 2)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs_dom]
      exact ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt hsum_le hlt_top).ne
  simp_rw [hterm_sum]
  rw [integral_tsum hterm_meas htsum_ne_top]
  have hk_val : ∀ k : ℕ, ∃ a : ℝ, 0 ≤ a ∧
      (∫ pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s),
        term k pq ∂(ν.prod ν)) = (a : ℂ) := by
    intro k
    let ψ : (Fin k → LinkD d L_s × (Fin 3 × Fin 3 × Bool)) → (α × GaugeTransformD d L_s) → ℂ :=
      fun s p => ((∏ m : Fin k, su3Vec (slice p (s m).1) (s m).2 : ℝ) : ℂ)
    have hψ_meas : ∀ s, Measurable (ψ s) := fun s => by
      refine Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_prod Finset.univ fun m _ => ?_)
      rcases (s m).2 with ⟨i, j, c⟩
      have hU : Measurable (fun p : α × GaugeTransformD d L_s => slice p (s m).1) :=
        (measurable_pi_apply (s m).1).comp hslice_meas
      cases c
      · exact (Complex.continuous_re.measurable.comp
          ((continuous_apply j).comp
            ((continuous_apply i).comp SU3.continuous_mat)).measurable).comp hU
      · exact (Complex.continuous_im.measurable.comp
          ((continuous_apply j).comp
            ((continuous_apply i).comp SU3.continuous_mat)).measurable).comp hU
    have hψ_bd : ∀ s p, ‖ψ s p‖ ≤ 1 := fun s p => by
      dsimp [ψ]
      rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
      calc
        ∏ m : Fin k, |su3Vec (slice p (s m).1) (s m).2|
            ≤ ∏ _m : Fin k, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                (fun m _ => su3Vec_abs_le_one (slice p (s m).1) (s m).2)
        _ = 1 := by simp
    have hdot_k : ∀ pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s),
        ((dotFn pq ^ k : ℝ) : ℂ) =
          ∑ s : Fin k → LinkD d L_s × (Fin 3 × Fin 3 × Bool), ψ s pq.1 * ψ s pq.2 := fun pq => by
      dsimp [dotFn, ψ]
      rw [Finset.sum_pow' (Finset.univ : Finset (LinkD d L_s × (Fin 3 × Fin 3 × Bool))) _ k]
      push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.prod_mul_distrib]
    have hterm_eq : ∀ pq,
        term k pq = (((β / 3) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
          ∑ s : Fin k → LinkD d L_s × (Fin 3 × Fin 3 × Bool),
            (star (w pq.1.1) * ψ s pq.1) * (w pq.2.1 * ψ s pq.2) := fun pq => by
      dsimp [term]
      rw [Complex.ofReal_mul, hdot_k pq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    have hs_int : ∀ s : Fin k → LinkD d L_s × (Fin 3 × Fin 3 × Bool),
        Integrable (fun pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s) =>
          (star (w pq.1.1) * ψ s pq.1) * (w pq.2.1 * ψ s pq.2)) (ν.prod ν) := fun s => by
      have h1 : Integrable (fun p : α × GaugeTransformD d L_s => star (w p.1) * ψ s p) ν :=
        (hw_ν.norm).mono' (hw_star_ν.aestronglyMeasurable.mul (hψ_meas s).aestronglyMeasurable)
          (ae_of_all _ fun p => by
            rw [norm_mul, norm_star]
            exact mul_le_of_le_one_right (norm_nonneg _) (hψ_bd s p))
      have h2 : Integrable (fun q : α × GaugeTransformD d L_s => w q.1 * ψ s q) ν :=
        (hw_ν.norm).mono' (hw_ν.aestronglyMeasurable.mul (hψ_meas s).aestronglyMeasurable)
          (ae_of_all _ fun q => by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (hψ_bd s q))
      exact h1.mul_prod h2
    simp_rw [hterm_eq]
    rw [integral_const_mul, integral_finsetSum _ fun s _ => hs_int s]
    have hprod_s : ∀ s : Fin k → LinkD d L_s × (Fin 3 × Fin 3 × Bool),
        (∫ pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s),
          (star (w pq.1.1) * ψ s pq.1) * (w pq.2.1 * ψ s pq.2) ∂(ν.prod ν)) =
        (Complex.normSq (∫ q : α × GaugeTransformD d L_s, w q.1 * ψ s q ∂ν) : ℂ) := fun s => by
      rw [integral_prod_mul (f := fun p : α × GaugeTransformD d L_s => star (w p.1) * ψ s p)
        (g := fun q : α × GaugeTransformD d L_s => w q.1 * ψ s q)]
      have hstar : (fun p : α × GaugeTransformD d L_s => star (w p.1) * ψ s p) =
          fun p => starRingEnd ℂ (w p.1 * ψ s p) := by
        funext p; dsimp [ψ]; simp
      rw [hstar, integral_conj, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    simp_rw [hprod_s]
    refine ⟨((β / 3) ^ k / (k.factorial : ℝ)) *
      ∑ s : Fin k → LinkD d L_s × (Fin 3 × Fin 3 × Bool),
        Complex.normSq (∫ q : α × GaugeTransformD d L_s, w q.1 * ψ s q ∂ν),
      mul_nonneg (div_nonneg (pow_nonneg (div_nonneg hβ (by norm_num)) k)
        (Nat.cast_nonneg k.factorial))
        (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _), by push_cast; rfl⟩
  choose a ha_nn ha_eq using hk_val
  simp_rw [ha_eq]
  have hs_c : Summable fun k : ℕ =>
      ∫ pq : (α × GaugeTransformD d L_s) × (α × GaugeTransformD d L_s), term k pq ∂(ν.prod ν) := by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (β * (N : ℝ))).mul_right ((∫ x, ‖w x‖ ∂μ) ^ 2))
      fun k => by
        have h1 := norm_integral_le_integral_norm (term k) (μ := ν.prod ν)
        have h2 := hterm_norm k
        have hnn : 0 ≤ ((β * (N : ℝ)) ^ k / (k.factorial : ℝ)) * (∫ x, ‖w x‖ ∂μ) ^ 2 := by
          positivity
        have hnorm_int : Integrable (fun pq => ‖term k pq‖) (ν.prod ν) := by
          refine (hw_prod_int.const_mul ((β * (N : ℝ)) ^ k / (k.factorial : ℝ))).mono'
            (hterm_meas k).norm (ae_of_all _ fun pq => ?_)
          rw [Real.norm_eq_abs, abs_norm]; exact hterm_bd k pq
        simp_rw [← ofReal_norm] at h2
        rw [← ofReal_integral_eq_lintegral_ofReal hnorm_int (ae_of_all _ fun _ => norm_nonneg _)]
          at h2
        exact h1.trans ((ENNReal.ofReal_le_ofReal_iff hnn).mp h2)
  have hs_a : Summable a := (Complex.reCLM.hasSum (hs_c.congr ha_eq).hasSum).summable
  have htsum_eq : (∑' k : ℕ, (a k : ℂ)) = ((∑' k : ℕ, a k : ℝ) : ℂ) :=
    (Complex.hasSum_ofReal.mpr hs_a.hasSum).tsum_eq
  rw [htsum_eq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨tsum_nonneg ha_nn, rfl⟩

/-- Core Frobenius-Gram positivity for `su3dTransferKernel` (`0 ≤ β`). -/
theorem su3dTransferKernel_integral_pos {d : ℕ} {L_s : Fin d → ℕ} {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β) (b : α → LinkConfigD d L_s) (hb : Measurable b)
    (w : α → ℂ) (hw : Integrable w μ) :
    0 ≤ (∫ x : α, ∫ y : α, star (w x) * (su3dTransferKernel β (b x) (b y) : ℂ) * w y ∂μ ∂μ).re ∧
      (∫ x : α, ∫ y : α,
        star (w x) * (su3dTransferKernel β (b x) (b y) : ℂ) * w y ∂μ ∂μ).im = 0 := by
  let mag : LinkConfigD d L_s → ℝ := fun u => Real.exp (-(wilsonActionD β u) / 2)
  let w' : α → ℂ := fun x => w x * (mag (b x) : ℂ)
  have hmag_cont : Continuous mag :=
    Real.continuous_exp.comp ((continuous_wilsonActionD β).neg.div_const 2)
  have hw'_int : Integrable w' μ := by
    have hm : AEStronglyMeasurable w' μ :=
      hw.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.measurable.comp
          (hmag_cont.measurable.comp hb)).aestronglyMeasurable)
    have hbd : ∀ x, ‖w' x‖ ≤
        Real.exp (|β| * (Fintype.card (PlaqD d L_s) : ℝ)) * ‖w x‖ := fun x => by
      dsimp [w', mag]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hx : -(wilsonActionD β (b x)) / 2 ≤ |β| * (Fintype.card (PlaqD d L_s) : ℝ) := by
        have h := (abs_le.mp (wilsonActionD_abs_le β (b x))).1; linarith
      calc
        ‖w x‖ * Real.exp (-(wilsonActionD β (b x)) / 2)
            ≤ ‖w x‖ * Real.exp (|β| * (Fintype.card (PlaqD d L_s) : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (norm_nonneg _)
        _ = Real.exp (|β| * (Fintype.card (PlaqD d L_s) : ℝ)) * ‖w x‖ := by ring
    exact (hw.norm.const_mul (Real.exp (|β| * (Fintype.card (PlaqD d L_s) : ℝ)))).mono' hm
      (ae_of_all _ hbd)
  have hcore := su3dElecKernel_integral_pos μ hβ b hb w' hw'_int
  have heq :
      (∫ x : α, ∫ y : α, star (w x) * (su3dTransferKernel β (b x) (b y) : ℂ) * w y ∂μ ∂μ) =
        ∫ x : α, ∫ y : α, star (w' x) * (su3dElecKernel β (b x) (b y) : ℂ) * w' y ∂μ ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
    dsimp only [w', mag, su3dTransferKernel]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [heq]
  exact hcore

/-! ### Multi-Slice `D`-Dimensional OS Reflection Positivity (`thm:su3d-os-reflection`) -/

/-- Half-space `D`-dimensional lattice cylinder with `T + 1` spatial slices `0..T` and `T`
temporal slabs `0..(T-1)`. -/
structure CylinderConfigD (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) where
  /-- Spatial link configurations on slices `0..T`. -/
  spat : Fin (T + 1) → LinkConfigD d L_s
  /-- Temporal gauge links on slabs `0..(T-1)`. -/
  temp : Fin T → GaugeTransformD d L_s

/-- Product equivalence for `CylinderConfigD d L_s T`. -/
def cylinderConfigDEquiv (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    CylinderConfigD d L_s T ≃
      (Fin (T + 1) → LinkConfigD d L_s) × (Fin T → GaugeTransformD d L_s) where
  toFun U := (U.spat, U.temp)
  invFun p := ⟨p.1, p.2⟩
  left_inv U := by cases U; rfl
  right_inv p := by cases p; rfl

noncomputable instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    TopologicalSpace (CylinderConfigD d L_s T) :=
  TopologicalSpace.induced (cylinderConfigDEquiv d L_s T) inferInstance

noncomputable instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    MeasurableSpace (CylinderConfigD d L_s T) :=
  borel (CylinderConfigD d L_s T)

instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) : BorelSpace (CylinderConfigD d L_s T) := ⟨rfl⟩

/-- Homeomorphism for `CylinderConfigD d L_s T`. -/
noncomputable def cylinderConfigDHomeomorph (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    CylinderConfigD d L_s T ≃ₜ
      (Fin (T + 1) → LinkConfigD d L_s) × (Fin T → GaugeTransformD d L_s) where
  toEquiv := cylinderConfigDEquiv d L_s T
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) : T2Space (CylinderConfigD d L_s T) :=
  (cylinderConfigDHomeomorph d L_s T).isEmbedding.t2Space

instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    SecondCountableTopology (CylinderConfigD d L_s T) :=
  (cylinderConfigDHomeomorph d L_s T).isInducing.secondCountableTopology

instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) : CompactSpace (CylinderConfigD d L_s T) :=
  (cylinderConfigDHomeomorph d L_s T).symm.compactSpace

/-- Normalized product Haar measure on `CylinderConfigD d L_s T`. -/
noncomputable def cylinderHaarD (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    Measure (CylinderConfigD d L_s T) :=
  ((Measure.pi fun _ : Fin (T + 1) => linkHaarD d L_s).prod
    (Measure.pi fun _ : Fin T => gaugeHaarD d L_s)).map
      (cylinderConfigDHomeomorph d L_s T).toMeasurableEquiv.symm

instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    IsProbabilityMeasure (cylinderHaarD d L_s T) := by
  unfold cylinderHaarD
  exact (Measure.isProbabilityMeasure_map_iff
    (cylinderConfigDHomeomorph d L_s T).toMeasurableEquiv.symm.measurable.aemeasurable).mpr
    inferInstance

/-- Half-space cylinder Wilson action: temporal electric plaquettes plus full spatial magnetic
plaquettes on all slices `0..T`. -/
noncomputable def cylinderWilsonActionD {d : ℕ} {L_s : Fin d → ℕ} {T : ℕ} (β : ℝ)
    (U : CylinderConfigD d L_s T) : ℝ :=
  (∑ t : Fin T, (β / 3) * ∑ e : LinkD d L_s,
      (3 - (gaugeActD (U.temp t) (U.spat t.succ) e * (U.spat t.castSucc e)⁻¹).mat.trace.re)) +
    ∑ t : Fin (T + 1), wilsonActionD β (U.spat t)

theorem continuous_cylinderWilsonActionD {d : ℕ} {L_s : Fin d → ℕ} {T : ℕ} (β : ℝ) :
    Continuous (cylinderWilsonActionD (d := d) (L_s := L_s) (T := T) β) := by
  have hc := (cylinderConfigDHomeomorph d L_s T).continuous
  have hspat : ∀ t : Fin (T + 1), Continuous (fun U : CylinderConfigD d L_s T => U.spat t) :=
    fun t => (continuous_apply t).comp (continuous_fst.comp hc)
  have htemp : ∀ t : Fin T, Continuous (fun U : CylinderConfigD d L_s T => U.temp t) :=
    fun t => (continuous_apply t).comp (continuous_snd.comp hc)
  refine (continuous_finsetSum Finset.univ fun t _ =>
    continuous_const.mul (continuous_finsetSum Finset.univ fun e _ =>
      continuous_const.sub (Complex.continuous_re.comp (SU3.continuous_trace.comp ?_)))).add
    (continuous_finsetSum Finset.univ fun t _ => (continuous_wilsonActionD β).comp (hspat t))
  have h1 : Continuous (fun U : CylinderConfigD d L_s T =>
      gaugeActD (U.temp t) (U.spat t.succ) e) := by
    unfold gaugeActD
    exact (((continuous_apply e.1).comp (htemp t)).mul
      ((continuous_apply e).comp (hspat t.succ))).mul
      (continuous_inv.comp ((continuous_apply (stepSucc e.1 e.2)).comp (htemp t)))
  exact h1.mul (continuous_inv.comp ((continuous_apply e).comp (hspat t.castSucc)))

/-- Reflected double `D`-dimensional lattice joined across temporal boundary links `cross`. -/
structure ReflectConfigD (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) where
  /-- Negative-time half-space cylinder configuration. -/
  neg : CylinderConfigD d L_s T
  /-- Positive-time half-space cylinder configuration. -/
  pos : CylinderConfigD d L_s T
  /-- Temporal link slice bridging the reflection plane. -/
  cross : GaugeTransformD d L_s

/-- Product equivalence for `ReflectConfigD d L_s T`. -/
def reflectConfigDEquiv (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    ReflectConfigD d L_s T ≃
      CylinderConfigD d L_s T × (CylinderConfigD d L_s T × GaugeTransformD d L_s) where
  toFun U := (U.neg, (U.pos, U.cross))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv U := by cases U; rfl
  right_inv p := by cases p; rfl

noncomputable instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    TopologicalSpace (ReflectConfigD d L_s T) :=
  TopologicalSpace.induced (reflectConfigDEquiv d L_s T) inferInstance

noncomputable instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    MeasurableSpace (ReflectConfigD d L_s T) :=
  borel (ReflectConfigD d L_s T)

instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) : BorelSpace (ReflectConfigD d L_s T) := ⟨rfl⟩

/-- Homeomorphism for `ReflectConfigD d L_s T`. -/
noncomputable def reflectConfigDHomeomorph (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    ReflectConfigD d L_s T ≃ₜ
      CylinderConfigD d L_s T × (CylinderConfigD d L_s T × GaugeTransformD d L_s) where
  toEquiv := reflectConfigDEquiv d L_s T
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) : T2Space (ReflectConfigD d L_s T) :=
  (reflectConfigDHomeomorph d L_s T).isEmbedding.t2Space

instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    SecondCountableTopology (ReflectConfigD d L_s T) :=
  (reflectConfigDHomeomorph d L_s T).isInducing.secondCountableTopology

instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) : CompactSpace (ReflectConfigD d L_s T) :=
  (reflectConfigDHomeomorph d L_s T).symm.compactSpace

/-- Normalized product Haar measure on `ReflectConfigD d L_s T`. -/
noncomputable def reflectHaarD (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    Measure (ReflectConfigD d L_s T) :=
  ((cylinderHaarD d L_s T).prod ((cylinderHaarD d L_s T).prod (gaugeHaarD d L_s))).map
    (reflectConfigDHomeomorph d L_s T).toMeasurableEquiv.symm

instance (d : ℕ) (L_s : Fin d → ℕ) (T : ℕ) :
    IsProbabilityMeasure (reflectHaarD d L_s T) := by
  unfold reflectHaarD
  exact (Measure.isProbabilityMeasure_map_iff
    (reflectConfigDHomeomorph d L_s T).toMeasurableEquiv.symm.measurable.aemeasurable).mpr
    inferInstance

theorem integral_reflectHaarD {d T : ℕ} {L_s : Fin d → ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ReflectConfigD d L_s T → E) :
    ∫ U, f U ∂reflectHaarD d L_s T =
      ∫ p : CylinderConfigD d L_s T × (CylinderConfigD d L_s T × GaugeTransformD d L_s),
        f ⟨p.1, p.2.1, p.2.2⟩
        ∂((cylinderHaarD d L_s T).prod ((cylinderHaarD d L_s T).prod (gaugeHaarD d L_s))) :=
  ((⟨(reflectConfigDHomeomorph d L_s T).toMeasurableEquiv.symm.measurable, rfl⟩ :
    MeasurePreserving (reflectConfigDHomeomorph d L_s T).toMeasurableEquiv.symm _ _).integral_comp
    (reflectConfigDHomeomorph d L_s T).toMeasurableEquiv.symm.measurableEmbedding f).symm

/-- Crossing plaquette holonomy between `neg.spat 0` and `pos.spat 0` across `cross`. -/
noncomputable def reflectCrossPlaqD {d T : ℕ} {L_s : Fin d → ℕ}
    (U : ReflectConfigD d L_s T) (e : LinkD d L_s) : SU3 :=
  gaugeActD U.cross (U.pos.spat 0) e * (U.neg.spat 0 e)⁻¹

/-- Crossing electric Wilson action across the reflection plane `t = 0`. -/
noncomputable def reflectCrossActionD {d T : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (U : ReflectConfigD d L_s T) : ℝ :=
  (β / 3) * ∑ e : LinkD d L_s, (3 - (reflectCrossPlaqD U e).mat.trace.re)

/-- Full reflected `D`-dimensional lattice Wilson action. -/
noncomputable def reflectWilsonActionD {d T : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (U : ReflectConfigD d L_s T) : ℝ :=
  cylinderWilsonActionD β U.neg + cylinderWilsonActionD β U.pos + reflectCrossActionD β U

/-- Osterwalder–Schrader time-reflection involution `θ` swapping half-spaces and inverting
crossing links. -/
noncomputable def reflectThetaD {d T : ℕ} {L_s : Fin d → ℕ}
    (U : ReflectConfigD d L_s T) : ReflectConfigD d L_s T :=
  ⟨U.pos, U.neg, fun x => (U.cross x)⁻¹⟩

theorem reflectWilsonActionD_theta {d T : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (U : ReflectConfigD d L_s T) :
    reflectWilsonActionD β (reflectThetaD U) = reflectWilsonActionD β U := by
  unfold reflectWilsonActionD reflectCrossActionD
  dsimp only [reflectThetaD]
  rw [add_comm (cylinderWilsonActionD β U.pos) (cylinderWilsonActionD β U.neg)]
  refine congrArg (fun s : ℝ =>
    cylinderWilsonActionD β U.neg + cylinderWilsonActionD β U.pos + (β / 3) * s)
    (Finset.sum_congr rfl fun e _ => ?_)
  refine congrArg (fun x : ℝ => 3 - x) ?_
  have hconj : (U.cross e.1)⁻¹ * (reflectCrossPlaqD U e)⁻¹ * U.cross e.1 =
      reflectCrossPlaqD ⟨U.pos, U.neg, fun x => (U.cross x)⁻¹⟩ e := by
    unfold reflectCrossPlaqD gaugeActD
    dsimp only
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have htr : ((U.cross e.1)⁻¹ * (reflectCrossPlaqD U e)⁻¹ * ((U.cross e.1)⁻¹)⁻¹).mat.trace.re =
      ((reflectCrossPlaqD U e)⁻¹).mat.trace.re := by
    rw [SU3.trace_conj]
  simp only [inv_inv] at htr
  rw [← hconj, htr, su3_trace_inv_re]

theorem continuous_reflectCrossActionD {d T : ℕ} {L_s : Fin d → ℕ} (β : ℝ) :
    Continuous (reflectCrossActionD (d := d) (L_s := L_s) (T := T) β) := by
  have hc := (reflectConfigDHomeomorph d L_s T).continuous
  have hneg : Continuous (fun U : ReflectConfigD d L_s T => U.neg.spat 0) :=
    (continuous_apply 0).comp (continuous_fst.comp
      ((cylinderConfigDHomeomorph d L_s T).continuous.comp (continuous_fst.comp hc)))
  have hpos : Continuous (fun U : ReflectConfigD d L_s T => U.pos.spat 0) :=
    (continuous_apply 0).comp (continuous_fst.comp
      ((cylinderConfigDHomeomorph d L_s T).continuous.comp (continuous_fst.comp
        (continuous_snd.comp hc))))
  have hcross : Continuous (fun U : ReflectConfigD d L_s T => U.cross) :=
    continuous_snd.comp (continuous_snd.comp hc)
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun e _ =>
    continuous_const.sub (Complex.continuous_re.comp (SU3.continuous_trace.comp ?_)))
  unfold reflectCrossPlaqD gaugeActD
  exact (((continuous_apply e.1).comp hcross).mul ((continuous_apply e).comp hpos)).mul
    (continuous_inv.comp ((continuous_apply (stepSucc e.1 e.2)).comp hcross)) |>.mul
    (continuous_inv.comp ((continuous_apply e).comp hneg))

theorem continuous_reflectWilsonActionD {d T : ℕ} {L_s : Fin d → ℕ} (β : ℝ) :
    Continuous (reflectWilsonActionD (d := d) (L_s := L_s) (T := T) β) := by
  have hc := (reflectConfigDHomeomorph d L_s T).continuous
  exact (((continuous_cylinderWilsonActionD β).comp (continuous_fst.comp hc)).add
    ((continuous_cylinderWilsonActionD β).comp (continuous_fst.comp (continuous_snd.comp hc)))).add
    (continuous_reflectCrossActionD β)

private theorem integral_reflectCrossActionD_eq {d T : ℕ} {L_s : Fin d → ℕ} (β : ℝ)
    (neg pos : CylinderConfigD d L_s T) :
    ∫ cross : GaugeTransformD d L_s, Real.exp (-reflectCrossActionD β ⟨neg, pos, cross⟩)
        ∂gaugeHaarD d L_s =
      Real.exp (-β * (Fintype.card (LinkD d L_s) : ℝ)) *
        su3dElecKernel β (neg.spat 0) (pos.spat 0) := by
  have hinv_eq : ∀ c : GaugeTransformD d L_s,
      Real.exp (-reflectCrossActionD β ⟨neg, pos, fun x => (c x)⁻¹⟩) =
        Real.exp (-β * (Fintype.card (LinkD d L_s) : ℝ)) *
          ∏ e : LinkD d L_s, su3TransferKernel β (gaugeActD c (neg.spat 0) e) (pos.spat 0 e) :=
    fun c => by
      unfold reflectCrossActionD su3TransferKernel
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      have htr : ∀ e : LinkD d L_s,
          (reflectCrossPlaqD ⟨neg, pos, fun x => (c x)⁻¹⟩ e).mat.trace.re =
            (gaugeActD c (neg.spat 0) e * (pos.spat 0 e)⁻¹).mat.trace.re := fun e => by
        have hconj :
            c e.1 * (reflectCrossPlaqD ⟨neg, pos, fun x => (c x)⁻¹⟩ e)⁻¹ * (c e.1)⁻¹ =
              gaugeActD c (neg.spat 0) e * (pos.spat 0 e)⁻¹ := by
          unfold reflectCrossPlaqD gaugeActD
          dsimp only
          simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
          rw [mul_inv_cancel, mul_one]
        have htr' := congrArg (fun M : SU3 => M.mat.trace.re) hconj
        rw [SU3.trace_conj, su3_trace_inv_re] at htr'
        exact htr'
      simp_rw [htr]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_sub, ← Finset.mul_sum]
      ring
  have hmp := measurePreserving_gaugeHaarD_inv (d := d) (L_s := L_s)
  have hcont : Continuous (fun cross : GaugeTransformD d L_s =>
      Real.exp (-reflectCrossActionD β ⟨neg, pos, cross⟩)) :=
    (Real.continuous_exp.comp (continuous_reflectCrossActionD β).neg).comp
      ((reflectConfigDHomeomorph d L_s T).symm.continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  simp_rw [hinv_eq]
  rw [integral_const_mul]
  rfl

/-- Multi-slice `D`-dimensional OS reflection positivity (`thm:su3d-os-reflection`):
for any `0 ≤ β` and continuous half-space observable `F : CylinderConfigD d L_s T → ℂ`,
`∫ F(U.pos) star(F((θ U).pos)) exp(-S_W^{(D)}(U)) ≥ 0` (real and nonnegative). -/
theorem su3d_os_reflection_positivity {d T : ℕ} {L_s : Fin d → ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {F : CylinderConfigD d L_s T → ℂ} (hF : Continuous F) :
    0 ≤ (∫ U : ReflectConfigD d L_s T,
        F U.pos * star (F (reflectThetaD U).pos) * (Real.exp (-reflectWilsonActionD β U) : ℂ)
        ∂reflectHaarD d L_s T).re ∧
      (∫ U : ReflectConfigD d L_s T,
        F U.pos * star (F (reflectThetaD U).pos) * (Real.exp (-reflectWilsonActionD β U) : ℂ)
        ∂reflectHaarD d L_s T).im = 0 := by
  let b : CylinderConfigD d L_s T → LinkConfigD d L_s := fun U => U.spat 0
  have hb : Measurable b :=
    ((continuous_apply 0).comp (continuous_fst.comp
      (cylinderConfigDHomeomorph d L_s T).continuous)).measurable
  let w : CylinderConfigD d L_s T → ℂ := fun U =>
    F U * (Real.exp (-cylinderWilsonActionD β U) : ℂ)
  have hw_cont : Continuous w :=
    hF.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_cylinderWilsonActionD β).neg))
  have hw : Integrable w (cylinderHaarD d L_s T) :=
    hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcore := su3dElecKernel_integral_pos (cylinderHaarD d L_s T) hβ b hb w hw
  have hint_eq :
      (∫ U : ReflectConfigD d L_s T,
          F U.pos * star (F (reflectThetaD U).pos) * (Real.exp (-reflectWilsonActionD β U) : ℂ)
          ∂reflectHaarD d L_s T) =
        (Real.exp (-β * (Fintype.card (LinkD d L_s) : ℝ)) : ℂ) *
          ∫ neg : CylinderConfigD d L_s T, ∫ pos : CylinderConfigD d L_s T,
            star (w neg) * (su3dElecKernel β (b neg) (b pos) : ℂ) * w pos
            ∂cylinderHaarD d L_s T ∂cylinderHaarD d L_s T := by
    rw [integral_reflectHaarD]
    let G : CylinderConfigD d L_s T × (CylinderConfigD d L_s T × GaugeTransformD d L_s) → ℂ :=
      fun p => F p.2.1 * star (F p.1) *
        (Real.exp (-reflectWilsonActionD β ⟨p.1, p.2.1, p.2.2⟩) : ℂ)
    have hG_cont : Continuous G :=
      ((hF.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_star.comp (hF.comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_reflectWilsonActionD β).comp
            (reflectConfigDHomeomorph d L_s T).symm.continuous).neg))
    have hG_int : Integrable G
        ((cylinderHaarD d L_s T).prod ((cylinderHaarD d L_s T).prod (gaugeHaarD d L_s))) :=
      hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ p, G p ∂((cylinderHaarD d L_s T).prod
      ((cylinderHaarD d L_s T).prod (gaugeHaarD d L_s))) = _
    rw [integral_prod _ hG_int]
    have hinner1 : ∀ neg : CylinderConfigD d L_s T,
        Integrable (fun q : CylinderConfigD d L_s T × GaugeTransformD d L_s => G (neg, q))
          ((cylinderHaarD d L_s T).prod (gaugeHaarD d L_s)) := fun neg =>
      (hG_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hneg_eq : ∀ neg : CylinderConfigD d L_s T,
        (∫ q : CylinderConfigD d L_s T × GaugeTransformD d L_s, G (neg, q)
            ∂((cylinderHaarD d L_s T).prod (gaugeHaarD d L_s))) =
          (Real.exp (-β * (Fintype.card (LinkD d L_s) : ℝ)) : ℂ) *
            ∫ pos : CylinderConfigD d L_s T,
              star (w neg) * (su3dElecKernel β (b neg) (b pos) : ℂ) * w pos
              ∂cylinderHaarD d L_s T := fun neg => by
      rw [integral_prod _ (hinner1 neg)]
      have hcross_step : ∀ pos : CylinderConfigD d L_s T,
          (∫ cross : GaugeTransformD d L_s, G (neg, (pos, cross)) ∂gaugeHaarD d L_s) =
            (Real.exp (-β * (Fintype.card (LinkD d L_s) : ℝ)) : ℂ) *
              (star (w neg) * (su3dElecKernel β (b neg) (b pos) : ℂ) * w pos) := fun pos => by
        have hsplit : ∀ cross : GaugeTransformD d L_s,
            G (neg, (pos, cross)) = (star (w neg) * w pos) *
              (Real.exp (-reflectCrossActionD β ⟨neg, pos, cross⟩) : ℂ) := fun cross => by
          dsimp [G, w]
          unfold reflectWilsonActionD
          have hexp :
              Real.exp (-(cylinderWilsonActionD β neg + cylinderWilsonActionD β pos +
                reflectCrossActionD β ⟨neg, pos, cross⟩)) =
                Real.exp (-cylinderWilsonActionD β neg) *
                  Real.exp (-cylinderWilsonActionD β pos) *
                  Real.exp (-reflectCrossActionD β ⟨neg, pos, cross⟩) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
          ring
        simp_rw [hsplit]
        have hco :
            (∫ cross : GaugeTransformD d L_s,
                (Real.exp (-reflectCrossActionD β ⟨neg, pos, cross⟩) : ℂ) ∂gaugeHaarD d L_s) =
              ((∫ cross : GaugeTransformD d L_s,
                  Real.exp (-reflectCrossActionD β ⟨neg, pos, cross⟩) ∂gaugeHaarD d L_s : ℝ) :
                ℂ) := integral_ofReal
        rw [integral_const_mul, hco, integral_reflectCrossActionD_eq, Complex.ofReal_mul]
        ring
      simp_rw [hcross_step, integral_const_mul]
    simp_rw [hneg_eq, integral_const_mul]
  rw [hint_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hcore.2]
  exact ⟨by nlinarith [Real.exp_pos (-β * (Fintype.card (LinkD d L_s) : ℝ))], by ring⟩

/-- Real-valued version of `su3d_os_reflection_positivity`. -/
theorem su3d_os_reflection_positivity_real {d T : ℕ} {L_s : Fin d → ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {F : CylinderConfigD d L_s T → ℝ} (hF : Continuous F) :
    0 ≤ ∫ U : ReflectConfigD d L_s T,
      F U.pos * F (reflectThetaD U).pos * Real.exp (-reflectWilsonActionD β U)
      ∂reflectHaarD d L_s T := by
  have hC := su3d_os_reflection_positivity hβ (Complex.continuous_ofReal.comp hF)
  simp only [Function.comp_apply] at hC
  have hid :
      (∫ U : ReflectConfigD d L_s T,
          (F U.pos : ℂ) * star (F (reflectThetaD U).pos : ℂ) *
            (Real.exp (-reflectWilsonActionD β U) : ℂ) ∂reflectHaarD d L_s T) =
        ((∫ U : ReflectConfigD d L_s T,
            F U.pos * F (reflectThetaD U).pos * Real.exp (-reflectWilsonActionD β U)
            ∂reflectHaarD d L_s T : ℝ) : ℂ) := by
    have hr :
        ((∫ U : ReflectConfigD d L_s T,
            F U.pos * F (reflectThetaD U).pos * Real.exp (-reflectWilsonActionD β U)
            ∂reflectHaarD d L_s T : ℝ) : ℂ) =
          ∫ U : ReflectConfigD d L_s T,
            ((F U.pos * F (reflectThetaD U).pos * Real.exp (-reflectWilsonActionD β U) : ℝ) : ℂ)
            ∂reflectHaarD d L_s T := (integral_ofReal).symm
    rw [hr]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [hid, Complex.ofReal_re] at hC
  exact hC.1

/-! ### Self-Adjoint Positive Gauge-Invariant Transfer Operator `T_D` -/

/-- Separable-kernel bundle for `su3dTransferKernel β` on `linkHaarD d L_s`. -/
noncomputable def su3dSeparableKernel (d : ℕ) (L_s : Fin d → ℕ) (β : ℝ) :
    SeparableKernel (LinkConfigD d L_s) (linkHaarD d L_s) where
  kernel := su3dTransferKernel β
  bound := fun _ => Real.exp (|β| * (Fintype.card (PlaqD d L_s) : ℝ) +
    |β| * (Fintype.card (LinkD d L_s) : ℝ) / 2)
  kernel_meas := (continuous_su3dTransferKernel β).measurable
  kernel_symm := su3dTransferKernel_symm β
  bound_nonneg := fun _ => (Real.exp_pos _).le
  bound_memLp := memLp_const _
  kernel_le u v := by
    rw [abs_of_pos (su3dTransferKernel_pos β u v), ← Real.exp_add]
    have h2 : (|β| * (Fintype.card (PlaqD d L_s) : ℝ) +
          |β| * (Fintype.card (LinkD d L_s) : ℝ) / 2) +
        (|β| * (Fintype.card (PlaqD d L_s) : ℝ) +
          |β| * (Fintype.card (LinkD d L_s) : ℝ) / 2) =
        2 * |β| * (Fintype.card (PlaqD d L_s) : ℝ) +
          |β| * (Fintype.card (LinkD d L_s) : ℝ) := by ring
    rw [h2]
    exact su3dTransferKernel_le β u v

/-- Bounded linear `D`-dimensional Wilson transfer operator `T_D` on `L²(SU(3)^|E_s|)`. -/
noncomputable def su3dTransferOp (d : ℕ) (L_s : Fin d → ℕ) (β : ℝ) :
    Lp ℂ 2 (linkHaarD d L_s) →L[ℂ] Lp ℂ 2 (linkHaarD d L_s) :=
  (su3dSeparableKernel d L_s β).transferOp

theorem su3dTransferOp_isSelfAdjoint (d : ℕ) (L_s : Fin d → ℕ) (β : ℝ) :
    IsSelfAdjoint (su3dTransferOp d L_s β) :=
  (su3dSeparableKernel d L_s β).transferOp_isSelfAdjoint

theorem su3dTransferOp_pos_semidef (d : ℕ) (L_s : Fin d → ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (ψ : Lp ℂ 2 (linkHaarD d L_s)) :
    0 ≤ (⟪ψ, su3dTransferOp d L_s β ψ⟫_ℂ).re ∧
      (⟪ψ, su3dTransferOp d L_s β ψ⟫_ℂ).im = 0 := by
  refine (su3dSeparableKernel d L_s β).transferOp_pos_semidef (fun w hw_meas hw_bd => ?_) ψ
  let M : ℝ := |β| * (Fintype.card (PlaqD d L_s) : ℝ) +
    |β| * (Fintype.card (LinkD d L_s) : ℝ) / 2
  have hw_int : Integrable w (linkHaarD d L_s) := by
    have hneg : Real.exp (-M) * Real.exp M = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine (hw_bd.const_mul (Real.exp (-M))).mono' hw_meas (ae_of_all _ fun u => ?_)
    dsimp [su3dSeparableKernel, M]
    rw [← mul_assoc, hneg, one_mul]
  exact su3dTransferKernel_integral_pos (linkHaarD d L_s) hβ id measurable_id w hw_int

theorem su3dTransferOp_comp_gaugeAct (d : ℕ) (L_s : Fin d → ℕ) (β : ℝ)
    (g : GaugeTransformD d L_s) (ψ : Lp ℂ 2 (linkHaarD d L_s)) :
    su3dTransferOp d L_s β (Lp.compMeasurePreserving (gaugeActD g)
      (measurePreserving_gaugeActD g) ψ) =
      Lp.compMeasurePreserving (gaugeActD g) (measurePreserving_gaugeActD g)
        (su3dTransferOp d L_s β ψ) :=
  (su3dSeparableKernel d L_s β).transferOp_compMeasurePreserving
    (measurePreserving_gaugeActD g) (fun x y => su3dTransferKernel_gauge β g g x y) ψ

/-! ### Abstract OS Log-Convexity and Monotone Effective Mass -/

/-- Osterwalder–Schrader Euclidean two-point correlator `G_ψ(t) = Re ⟨ψ, T^t ψ⟩`. -/
noncomputable def osCorrelator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (ψ : H) (t : ℕ) : ℝ :=
  (⟪ψ, (T ^ t) ψ⟫_ℂ).re

/-- Effective mass `m_eff(t) = -log(G_ψ(t + 1) / G_ψ(t))` over one Euclidean time step. -/
noncomputable def osEffectiveMass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (ψ : H) (t : ℕ) : ℝ :=
  -Real.log (osCorrelator T ψ (t + 1) / osCorrelator T ψ t)

private theorem pow_clm_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (m n : ℕ) (x : H) :
    (T ^ m) ((T ^ n) x) = (T ^ (m + n)) x := by
  rw [pow_add]
  rfl

private theorem pow_clm_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) :
    (T ^ 1) x = T x := by
  rw [pow_one]

private theorem isSelfAdjoint_pow_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (m : ℕ) (u v : H) :
    ⟪(T ^ m) u, v⟫_ℂ = ⟪u, (T ^ m) v⟫_ℂ := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
    have hsym : T.toLinearMap.IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    calc
      ⟪(T ^ (m + 1)) u, v⟫_ℂ
          = ⟪(T ^ m) (T u), v⟫_ℂ := by rw [← pow_clm_add T m 1 u, pow_clm_one]
      _ = ⟪T u, (T ^ m) v⟫_ℂ := ih (T u) v
      _ = ⟪u, T ((T ^ m) v)⟫_ℂ := hsym u ((T ^ m) v)
      _ = ⟪u, (T ^ (m + 1)) v⟫_ℂ := by
          rw [← pow_clm_one T ((T ^ m) v), pow_clm_add T 1 m v, add_comm]

theorem osCorrelator_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (hpos : ∀ φ : H, 0 ≤ (⟪φ, T φ⟫_ℂ).re ∧ (⟪φ, T φ⟫_ℂ).im = 0)
    (ψ : H) (t : ℕ) :
    0 ≤ osCorrelator T ψ t := by
  unfold osCorrelator
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : (T ^ (k + k)) ψ = (T ^ k) ((T ^ k) ψ) := (pow_clm_add T k k ψ).symm
    rw [hpow, (isSelfAdjoint_pow_apply hsa k ψ ((T ^ k) ψ)).symm]
    exact inner_self_nonneg (𝕜 := ℂ) (x := (T ^ k) ψ)
  · have hpow : (T ^ (2 * k + 1)) ψ = (T ^ k) (T ((T ^ k) ψ)) := by
      have hk : k + (1 + k) = 2 * k + 1 := by omega
      rw [← pow_clm_one T ((T ^ k) ψ), pow_clm_add T 1 k ψ, pow_clm_add T k (1 + k) ψ, hk]
    rw [hpow, (isSelfAdjoint_pow_apply hsa k ψ (T ((T ^ k) ψ))).symm]
    exact (hpos ((T ^ k) ψ)).1

theorem osCorrelator_log_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (hpos : ∀ φ : H, 0 ≤ (⟪φ, T φ⟫_ℂ).re ∧ (⟪φ, T φ⟫_ℂ).im = 0)
    (ψ : H) (t : ℕ) :
    osCorrelator T ψ (t + 1) ^ 2 ≤ osCorrelator T ψ t * osCorrelator T ψ (t + 2) := by
  unfold osCorrelator
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · let u := (T ^ k) ψ
    let v := (T ^ (k + 1)) ψ
    have hu : ⟪u, u⟫_ℂ = ⟪ψ, (T ^ (k + k)) ψ⟫_ℂ := by
      dsimp [u]; rw [isSelfAdjoint_pow_apply hsa k, pow_clm_add]
    have huv : ⟪u, v⟫_ℂ = ⟪ψ, (T ^ (k + k + 1)) ψ⟫_ℂ := by
      dsimp [u, v]
      have hk : k + (k + 1) = k + k + 1 := by omega
      rw [isSelfAdjoint_pow_apply hsa k, pow_clm_add, hk]
    have hv : ⟪v, v⟫_ℂ = ⟪ψ, (T ^ (k + k + 2)) ψ⟫_ℂ := by
      dsimp [v]
      have hk : k + 1 + (k + 1) = k + k + 2 := by omega
      rw [isSelfAdjoint_pow_apply hsa (k + 1), pow_clm_add, hk]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
    have hsq : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
    have hre : (⟪u, v⟫_ℂ).re ^ 2 ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (⟪u, v⟫_ℂ).im]
    rw [← huv, ← hu, ← hv]
    have hre_u : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
      have hsq' := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u)
      rw [hsq']; norm_cast
    have hre_v : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      have hsq' := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v)
      rw [hsq']; norm_cast
    rw [hre_u, hre_v]
    exact hre.trans hsq
  · let a := (⟪ψ, (T ^ (2 * k + 1)) ψ⟫_ℂ).re
    let b := (⟪ψ, (T ^ (2 * k + 1 + 1)) ψ⟫_ℂ).re
    let c := (⟪ψ, (T ^ (2 * k + 1 + 2)) ψ⟫_ℂ).re
    have hquad : ∀ s : ℝ, 0 ≤ a - 2 * s * b + s ^ 2 * c := fun s => by
      let z : ℂ := (s : ℂ)
      let φ : H := (T ^ k) ψ - z • (T ^ (k + 1)) ψ
      have h0 := (hpos φ).1
      have hT : T φ = T ((T ^ k) ψ) - z • T ((T ^ (k + 1)) ψ) := by
        dsimp [φ]; rw [map_sub, map_smul]
      have hid : ⟪φ, T φ⟫_ℂ = ⟪(T ^ k) ψ, T ((T ^ k) ψ)⟫_ℂ -
          z * ⟪(T ^ k) ψ, T ((T ^ (k + 1)) ψ)⟫_ℂ -
          z * ⟪(T ^ (k + 1)) ψ, T ((T ^ k) ψ)⟫_ℂ +
          (z * z) * ⟪(T ^ (k + 1)) ψ, T ((T ^ (k + 1)) ψ)⟫_ℂ := by
        rw [hT]
        dsimp [φ]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right]
        have hz : starRingEnd ℂ z = z := Complex.conj_ofReal s
        rw [hz]
        ring
      have ha_eq : ⟪(T ^ k) ψ, T ((T ^ k) ψ)⟫_ℂ = ⟪ψ, (T ^ (2 * k + 1)) ψ⟫_ℂ := by
        have hk : k + (1 + k) = 2 * k + 1 := by omega
        rw [isSelfAdjoint_pow_apply hsa k, ← pow_clm_one T ((T ^ k) ψ), pow_clm_add T 1 k ψ,
          pow_clm_add T k (1 + k) ψ, hk]
      have hb1_eq : ⟪(T ^ k) ψ, T ((T ^ (k + 1)) ψ)⟫_ℂ = ⟪ψ, (T ^ (2 * k + 1 + 1)) ψ⟫_ℂ := by
        have hk : k + (1 + (k + 1)) = 2 * k + 1 + 1 := by omega
        rw [isSelfAdjoint_pow_apply hsa k, ← pow_clm_one T ((T ^ (k + 1)) ψ),
          pow_clm_add T 1 (k + 1) ψ, pow_clm_add T k (1 + (k + 1)) ψ, hk]
      have hb2_eq : ⟪(T ^ (k + 1)) ψ, T ((T ^ k) ψ)⟫_ℂ = ⟪ψ, (T ^ (2 * k + 1 + 1)) ψ⟫_ℂ := by
        have hk : k + 1 + (1 + k) = 2 * k + 1 + 1 := by omega
        rw [isSelfAdjoint_pow_apply hsa (k + 1), ← pow_clm_one T ((T ^ k) ψ),
          pow_clm_add T 1 k ψ, pow_clm_add T (k + 1) (1 + k) ψ, hk]
      have hc_eq : ⟪(T ^ (k + 1)) ψ, T ((T ^ (k + 1)) ψ)⟫_ℂ =
          ⟪ψ, (T ^ (2 * k + 1 + 2)) ψ⟫_ℂ := by
        have hk : k + 1 + (1 + (k + 1)) = 2 * k + 1 + 2 := by omega
        rw [isSelfAdjoint_pow_apply hsa (k + 1), ← pow_clm_one T ((T ^ (k + 1)) ψ),
          pow_clm_add T 1 (k + 1) ψ, pow_clm_add T (k + 1) (1 + (k + 1)) ψ, hk]
      rw [hid, ha_eq, hb1_eq, hb2_eq, hc_eq] at h0
      have hre : (⟪ψ, (T ^ (2 * k + 1)) ψ⟫_ℂ -
          (s : ℂ) * ⟪ψ, (T ^ (2 * k + 1 + 1)) ψ⟫_ℂ -
          (s : ℂ) * ⟪ψ, (T ^ (2 * k + 1 + 1)) ψ⟫_ℂ +
          ((s : ℂ) * (s : ℂ)) * ⟪ψ, (T ^ (2 * k + 1 + 2)) ψ⟫_ℂ).re =
          a - 2 * s * b + s ^ 2 * c := by
        simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, a, b, c]
        rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
        ring
      linarith
    have ha_nn : 0 ≤ a := osCorrelator_nonneg hsa hpos ψ (2 * k + 1)
    have hc_nn : 0 ≤ c := osCorrelator_nonneg hsa hpos ψ (2 * k + 1 + 2)
    change b ^ 2 ≤ a * c
    rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
    · have hb0 : b = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h := hquad ((a + 1) / (2 * b))
          rw [← hc0, mul_zero, add_zero] at h
          have h2 : 2 * ((a + 1) / (2 * b)) * b = a + 1 := by field_simp
          linarith
        · have h := hquad ((a + 1) / (2 * b))
          rw [← hc0, mul_zero, add_zero] at h
          have h2 : 2 * ((a + 1) / (2 * b)) * b = a + 1 := by field_simp
          linarith
      rw [hb0, ← hc0]; simp
    · have h := hquad (b / c)
      have hsimp : a - 2 * (b / c) * b + (b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
        field_simp; ring
      rw [hsimp, div_nonneg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith

theorem osEffectiveMass_antitone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (hpos : ∀ φ : H, 0 ≤ (⟪φ, T φ⟫_ℂ).re ∧ (⟪φ, T φ⟫_ℂ).im = 0)
    (ψ : H) (t : ℕ) (h0 : 0 < osCorrelator T ψ t) (h1 : 0 < osCorrelator T ψ (t + 1)) :
    osEffectiveMass T ψ (t + 1) ≤ osEffectiveMass T ψ t := by
  unfold osEffectiveMass
  have hlc := osCorrelator_log_convex hsa hpos ψ t
  have hratio : osCorrelator T ψ (t + 1) / osCorrelator T ψ t ≤
      osCorrelator T ψ (t + 1 + 1) / osCorrelator T ψ (t + 1) := by
    rw [div_le_div_iff₀ h0 h1]
    nlinarith
  exact neg_le_neg (Real.log_le_log (div_pos h1 h0) hratio)

end

end BotgeAnalysisLean
