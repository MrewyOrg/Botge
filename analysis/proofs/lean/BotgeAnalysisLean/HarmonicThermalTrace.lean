/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.HarmonicHermite
public import BotgeAnalysisLean.HarmonicRates

/-!
# Multi-Slice Feynman–Kac Kernel, Periodic Thermal Trace, and Effective-Mass Monotonicity

Establishes the Part I thermal-trace and transfer-operator elevation matching Part II:
1. **Multi-slice Feynman–Kac kernel**: defines `harmonicIterKernel a ω k x y` by `k` intermediate
   integrals of `transferKernel a ω`, proves `harmonicIterKernel a ω k x y = partitionZ k a ω x y`
   for all `k : ℕ`, and proves the iterated operator identity `harmonicTransferOp_pow_apply_ae`.
2. **Periodic thermal circle trace (`M = m + 1 ≥ 1`)**: defines `periodicHarmonicAction`,
   `periodicPrecisionMat`, and `periodicPartitionZ`, proves `Z^{per}_M = ∫ K_M(x, x) dx =
   (2 sinh(M κ a / 2))⁻¹ = ∑' n, λ_n^M = Tr(T_{a,ω}^M)`, and proves continuum convergence
   `Z^{per}_M(β / M, ω) → (2 sinh(ω β / 2))⁻¹`.
3. **Effective-mass monotonicity and plateau convergence**: proves operator-level Cauchy–Schwarz
   log-convexity for all `ψ ∈ L²(ℝ)` (`⟪ψ, T^{k+1} ψ⟫² ≤ ⟪ψ, T^k ψ⟫ ⟪ψ, T^{k+2} ψ⟫`),
   monotone non-increasing effective energy/mass gap for positive spectral correlators, and
   asymptotic convergence to `κ(a, ω)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter Matrix MeasureTheory Topology
open scoped InnerProductSpace

/-! ### Multi-Slice Iterated Kernel and Feynman–Kac Representation -/

/-- Recursive `(k + 1)`-step open-chain product of a two-point kernel `K`. -/
noncomputable def openChain {X : Type*} (K : X → X → ℝ) :
    (k : ℕ) → X → (Fin k → X) → X → ℝ
  | 0 => fun a _ b => K a b
  | k + 1 => fun a v b =>
      openChain K k a (Fin.init v) (v (Fin.last k)) * K (v (Fin.last k)) b

private theorem continuous_transferKernel_pair (a ω : ℝ) :
    Continuous (fun p : ℝ × ℝ => transferKernel a ω p.1 p.2) := by
  unfold transferKernel
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  exact ((((continuous_fst.sub continuous_snd).pow 2).div_const (2 * a)).add
    (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).neg

private theorem openChain_transferKernel_eq_action (k : ℕ) {a : ℝ} (ha : 0 < a)
    (ω x : ℝ) (v : Fin k → ℝ) (y : ℝ) :
    openChain (transferKernel a ω) k x v y =
      (2 * Real.pi * a) ^ (-(((k : ℝ) + 1) / 2)) *
        Real.exp (-harmonicAction k a ω x y v) := by
  have hbase : 0 < 2 * Real.pi * a := by positivity
  induction k generalizing y with
  | zero =>
    unfold openChain harmonicAction transferKernel
    have hsum0 : (∑ k : Fin 1,
        (extField 0 x y v (k.1 + 1) - extField 0 x y v k.1) ^ 2 / (2 * a)) =
        (x - y) ^ 2 / (2 * a) := by
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, zero_add, extField_zero, extField_last]
      ring
    have hempty : (∑ k : Fin 0, v k ^ 2) = 0 := Finset.sum_empty
    rw [hsum0, hempty, mul_zero, add_zero]
    congr 1
    congr 1
    norm_num
  | succ k ih =>
    unfold openChain
    rw [ih (Fin.init v) (v (Fin.last k))]
    have hpre : (2 * Real.pi * a) ^ (-(((k : ℝ) + 1) / 2)) *
          (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) =
        (2 * Real.pi * a) ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) := by
      rw [← Real.rpow_add hbase]
      congr 1
      push_cast
      ring
    have hexp :
        Real.exp (-harmonicAction k a ω x (v (Fin.last k)) (Fin.init v)) *
          Real.exp (-((v (Fin.last k) - y) ^ 2 / (2 * a) +
            a * ω ^ 2 / 4 * (v (Fin.last k) ^ 2 + y ^ 2))) =
          Real.exp (-harmonicAction (k + 1) a ω x y v) := by
      rw [← Real.exp_add]
      congr 1
      unfold harmonicAction
      have hkin :
          (∑ j : Fin ((k + 1) + 1),
            (extField (k + 1) x y v (j.1 + 1) - extField (k + 1) x y v j.1) ^ 2 / (2 * a)) =
          (∑ j : Fin (k + 1),
            (extField k x (v (Fin.last k)) (Fin.init v) (j.1 + 1) -
              extField k x (v (Fin.last k)) (Fin.init v) j.1) ^ 2 / (2 * a)) +
            (v (Fin.last k) - y) ^ 2 / (2 * a) := by
        rw [Fin.sum_univ_castSucc]
        have hhead :
            (∑ j : Fin (k + 1),
              (extField (k + 1) x y v (j.castSucc.1 + 1) -
                extField (k + 1) x y v j.castSucc.1) ^ 2 / (2 * a)) =
            ∑ j : Fin (k + 1),
              (extField k x (v (Fin.last k)) (Fin.init v) (j.1 + 1) -
                extField k x (v (Fin.last k)) (Fin.init v) j.1) ^ 2 / (2 * a) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have heq_ext : ∀ i : ℕ, i ≤ k + 1 →
              extField (k + 1) x y v i = extField k x (v (Fin.last k)) (Fin.init v) i := by
            intro i hi
            by_cases hi0 : i = 0
            · subst hi0; simp [extField]
            · by_cases hik : i ≤ k
              · have h1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
                simp only [extField, hi0, ↓reduceIte, h1, hik, Nat.le_succ_of_le hik, and_self,
                  ↓reduceDIte]
                rfl
              · have hik_eq : i = k + 1 := by omega
                subst hik_eq
                have h1 : 1 ≤ k + 1 := by omega
                simp only [extField, Nat.succ_ne_zero, ↓reduceIte, h1, le_rfl, and_self,
                  ↓reduceDIte, hik, and_false, Fin.last]
                congr 1
          change (extField (k + 1) x y v (j.1 + 1) - extField (k + 1) x y v j.1) ^ 2 / (2 * a) = _
          rw [heq_ext (j.1 + 1) (by omega), heq_ext j.1 (by omega)]
        have htail :
            (extField (k + 1) x y v ((Fin.last (k + 1)).1 + 1) -
              extField (k + 1) x y v (Fin.last (k + 1)).1) ^ 2 / (2 * a) =
            (v (Fin.last k) - y) ^ 2 / (2 * a) := by
          have hlast1 : (Fin.last (k + 1)).1 + 1 = (k + 1) + 1 := rfl
          have hlast2 : (Fin.last (k + 1)).1 = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).1 + 1 :=
            rfl
          rw [hlast1, extField_last, hlast2, extField_succ]
          have heq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
          rw [heq]
          ring
        rw [hhead, htail]
      have hpot : (∑ j : Fin (k + 1), v j ^ 2) =
          (∑ j : Fin k, Fin.init v j ^ 2) + v (Fin.last k) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        simp [Fin.init]
      rw [hkin, hpot]
      ring
    unfold transferKernel
    calc
      (2 * Real.pi * a) ^ (-(((k : ℝ) + 1) / 2)) *
          Real.exp (-harmonicAction k a ω x (v (Fin.last k)) (Fin.init v)) *
          ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((v (Fin.last k) - y) ^ 2 / (2 * a) +
              a * ω ^ 2 / 4 * (v (Fin.last k) ^ 2 + y ^ 2)))) =
        ((2 * Real.pi * a) ^ (-(((k : ℝ) + 1) / 2)) *
            (2 * Real.pi * a) ^ (-(1 / 2 : ℝ))) *
          (Real.exp (-harmonicAction k a ω x (v (Fin.last k)) (Fin.init v)) *
            Real.exp (-((v (Fin.last k) - y) ^ 2 / (2 * a) +
              a * ω ^ 2 / 4 * (v (Fin.last k) ^ 2 + y ^ 2)))) := by ring
      _ = (2 * Real.pi * a) ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) *
          Real.exp (-harmonicAction (k + 1) a ω x y v) := by
        rw [hpre, hexp]

private theorem integrable_openChain_transferKernel (k : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (x y : ℝ) :
    Integrable (fun v : Fin k → ℝ => openChain (transferKernel a ω) k x v y) := by
  let φcl := discreteGreenMat k a ω *ᵥ boundaryRhs k a x y
  have hcl : precisionMat k a ω *ᵥ φcl = boundaryRhs k a x y := by
    change precisionMat k a ω *ᵥ (discreteGreenMat k a ω *ᵥ boundaryRhs k a x y) = _
    rw [Matrix.mulVec_mulVec, precisionMat_mul_discreteGreen k ha hω, Matrix.one_mulVec]
  simp_rw [openChain_transferKernel_eq_action k ha ω x _ y]
  exact (gibbs_integrable k ha ω x y φcl hcl).const_mul _

/-- Iterated `k + 1`-step Feynman–Kac harmonic transfer kernel integrated over `k` slices. -/
noncomputable def harmonicIterKernel (a ω : ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  ∫ v : Fin k → ℝ, openChain (transferKernel a ω) k x v y

private theorem harmonicIterKernel_zero (a ω x y : ℝ) :
    harmonicIterKernel a ω 0 x y = transferKernel a ω x y := by
  unfold harmonicIterKernel openChain
  rw [integral_const, Measure.real, volume_pi, Measure.pi_univ,
    Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one, one_smul]

/-- Exact Feynman–Kac identity: `K_{a,ω}^{k+1}(x, y) = Z_k(x, y)` for all `k : ℕ`. -/
theorem harmonicIterKernel_eq_partitionZ (k : ℕ) {a : ℝ} (ha : 0 < a) (ω x y : ℝ) :
    harmonicIterKernel a ω k x y = partitionZ k a ω x y := by
  unfold harmonicIterKernel partitionZ
  simp_rw [openChain_transferKernel_eq_action k ha ω x _ y, integral_const_mul]

theorem harmonicIterKernel_pos (k : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (x y : ℝ) :
    0 < harmonicIterKernel a ω k x y := by
  rw [harmonicIterKernel_eq_partitionZ k ha ω x y]
  let φcl := discreteGreenMat k a ω *ᵥ boundaryRhs k a x y
  have hcl : precisionMat k a ω *ᵥ φcl = boundaryRhs k a x y := by
    change precisionMat k a ω *ᵥ (discreteGreenMat k a ω *ᵥ boundaryRhs k a x y) = _
    rw [Matrix.mulVec_mulVec, precisionMat_mul_discreteGreen k ha hω, Matrix.one_mulVec]
  exact partitionZ_pos k ha hω x y φcl hcl

theorem harmonicIterKernel_succ (k : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (x y : ℝ) :
    harmonicIterKernel a ω (k + 1) x y =
      ∫ z : ℝ, harmonicIterKernel a ω k x z * transferKernel a ω z y := by
  unfold harmonicIterKernel
  let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have hmp : MeasurePreserving e (volume : Measure (Fin (k + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) := by
    rw [volume_pi, volume_pi]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ))
      (Fin.last k)
  have hinit_eq : ∀ v : Fin (k + 1) → ℝ, Fin.init v = (e v).2 := fun v => by
    ext i
    change v i.castSucc = v ((Fin.last k).succAbove i)
    rw [Fin.succAbove_last]
  have hrew : ∀ v : Fin (k + 1) → ℝ,
      openChain (transferKernel a ω) (k + 1) x v y =
        openChain (transferKernel a ω) k x (e v).2 (e v).1 * transferKernel a ω (e v).1 y := by
    intro v
    change openChain (transferKernel a ω) k x (Fin.init v) (v (Fin.last k)) *
        transferKernel a ω (v (Fin.last k)) y = _
    rw [hinit_eq v]
    rfl
  rw [show (∫ v : Fin (k + 1) → ℝ, openChain (transferKernel a ω) (k + 1) x v y) =
      ∫ v : Fin (k + 1) → ℝ,
        openChain (transferKernel a ω) k x (e v).2 (e v).1 * transferKernel a ω (e v).1 y from
    integral_congr_ae (ae_of_all _ hrew)]
  have hint_e : Integrable (fun p : ℝ × (Fin k → ℝ) =>
      openChain (transferKernel a ω) k x p.2 p.1 * transferKernel a ω p.1 y)
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) := by
    have hv := integrable_openChain_transferKernel (k + 1) ha hω x y
    have hv' : Integrable (fun v : Fin (k + 1) → ℝ =>
        openChain (transferKernel a ω) k x (e v).2 (e v).1 * transferKernel a ω (e v).1 y) := by
      simpa only [← hrew] using hv
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hv'
  have hcomp := hmp.integral_comp e.measurableEmbedding (g := fun p : ℝ × (Fin k → ℝ) =>
    openChain (transferKernel a ω) k x p.2 p.1 * transferKernel a ω p.1 y)
  rw [hcomp, integral_prod _ hint_e]
  have hpi : ∀ z : ℝ,
      (∫ v : Fin k → ℝ, openChain (transferKernel a ω) k x v z * transferKernel a ω z y
        ∂(Measure.pi fun _ : Fin k => (volume : Measure ℝ))) =
      (∫ v : Fin k → ℝ, openChain (transferKernel a ω) k x v z) * transferKernel a ω z y := by
    intro z
    rw [← volume_pi]
    exact integral_mul_const _ _
  exact integral_congr_ae (ae_of_all _ hpi)

private theorem continuous_harmonicIterKernel_pair (k : ℕ) {a ω : ℝ} (ha : 0 < a)
    (hω : 0 < ω) :
    Continuous (fun p : ℝ × ℝ => harmonicIterKernel a ω k p.1 p.2) := by
  simp_rw [harmonicIterKernel_eq_partitionZ k ha ω]
  have hpre_eq : ∀ p : ℝ × ℝ,
      partitionZ k a ω p.1 p.2 =
        discretePrefactor k a ω *
          Real.exp (-(Real.sinh (latticeDispersion a ω * a) / a *
            (((p.1 ^ 2 + p.2 ^ 2) *
                Real.cosh (latticeDispersion a ω * ((k : ℝ) + 1) * a) - 2 * p.1 * p.2) /
              (2 * Real.sinh (latticeDispersion a ω * ((k : ℝ) + 1) * a))))) := fun p => by
    rw [partitionZ_eq_discretePrefactor k ha hω p.1 p.2 (classicalSaddle k a ω p.1 p.2)
      (precisionMat_mulVec_classicalSaddle k ha hω p.1 p.2),
      harmonicAction_classicalSaddle_eq k ha hω p.1 p.2]
  simp_rw [hpre_eq]
  exact continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).mul
      continuous_const |>.sub ((continuous_const.mul continuous_fst).mul continuous_snd)).div_const
      _)).neg))

/-- Separable Gaussian envelope `B(x) = (2πa)^(-1/4) exp(-(a ω² / 4) x²)` for `K_{a,ω}`. -/
noncomputable def harmonicKernelBound (a ω x : ℝ) : ℝ :=
  (2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) * Real.exp (-(a * ω ^ 2 / 4) * x ^ 2)

private theorem harmonicKernelBound_nonneg {a : ℝ} (ha : 0 < a) (ω x : ℝ) :
    0 ≤ harmonicKernelBound a ω x := by
  unfold harmonicKernelBound; positivity

private theorem transferKernel_le_bound {a : ℝ} (ha : 0 < a) (ω x y : ℝ) :
    transferKernel a ω x y ≤ harmonicKernelBound a ω x * harmonicKernelBound a ω y := by
  unfold transferKernel harmonicKernelBound
  have hrpow : (2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) * (2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) =
      (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hexp :
      Real.exp (-((x - y) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x ^ 2 + y ^ 2))) ≤
        Real.exp (-(a * ω ^ 2 / 4) * x ^ 2) * Real.exp (-(a * ω ^ 2 / 4) * y ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (x - y) ^ 2 / (2 * a) := by positivity
    linarith
  calc
    (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((x - y) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x ^ 2 + y ^ 2)))
        ≤ (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(a * ω ^ 2 / 4) * x ^ 2) * Real.exp (-(a * ω ^ 2 / 4) * y ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = harmonicKernelBound a ω x * harmonicKernelBound a ω y := by
          unfold harmonicKernelBound; rw [← hrpow]; ring

private theorem harmonicKernelBound_sq_integrable {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    Integrable (fun z : ℝ => harmonicKernelBound a ω z ^ 2) := by
  have hc : 0 < a * ω ^ 2 / 2 := by positivity
  have hfn : (fun z : ℝ => harmonicKernelBound a ω z ^ 2) =
      fun z => ((2 * Real.pi * a) ^ (-(1 / 4 : ℝ))) ^ 2 *
        Real.exp (-(a * ω ^ 2 / 2) * z ^ 2) := by
    ext z
    unfold harmonicKernelBound
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1
    exact congrArg Real.exp (by push_cast; ring)
  rw [hfn]
  exact (integrable_exp_neg_mul_sq hc).const_mul _

theorem harmonicIterKernel_le (k : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    ∀ x y : ℝ, harmonicIterKernel a ω k x y ≤
      (∫ z : ℝ, harmonicKernelBound a ω z ^ 2) ^ k *
        harmonicKernelBound a ω x * harmonicKernelBound a ω y := by
  let I : ℝ := ∫ z : ℝ, harmonicKernelBound a ω z ^ 2
  have hI_int : Integrable (fun z : ℝ => harmonicKernelBound a ω z ^ 2) :=
    harmonicKernelBound_sq_integrable ha hω
  have hI_nonneg : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  induction k with
  | zero =>
    intro x y
    rw [harmonicIterKernel_zero, pow_zero, one_mul]
    exact transferKernel_le_bound ha ω x y
  | succ k ih =>
    intro x y
    rw [harmonicIterKernel_succ k ha hω x y]
    have hx_nonneg : 0 ≤ harmonicKernelBound a ω x := harmonicKernelBound_nonneg ha ω x
    have hy_nonneg : 0 ≤ harmonicKernelBound a ω y := harmonicKernelBound_nonneg ha ω y
    have hpt : ∀ z : ℝ, harmonicIterKernel a ω k x z * transferKernel a ω z y ≤
        (I ^ k * harmonicKernelBound a ω x * harmonicKernelBound a ω y) *
          harmonicKernelBound a ω z ^ 2 := fun z => by
      have h1 := ih x z
      have h2 := transferKernel_le_bound ha ω z y
      have hpos2 : 0 ≤ transferKernel a ω z y := (transferKernel_pos ha ω z y).le
      calc
        harmonicIterKernel a ω k x z * transferKernel a ω z y
            ≤ (I ^ k * harmonicKernelBound a ω x * harmonicKernelBound a ω z) *
                (harmonicKernelBound a ω z * harmonicKernelBound a ω y) :=
              mul_le_mul h1 h2 hpos2
                (mul_nonneg (mul_nonneg (pow_nonneg hI_nonneg _) hx_nonneg)
                  (harmonicKernelBound_nonneg ha ω z))
        _ = (I ^ k * harmonicKernelBound a ω x * harmonicKernelBound a ω y) *
              harmonicKernelBound a ω z ^ 2 := by ring
    have hintL : Integrable (fun z : ℝ =>
        harmonicIterKernel a ω k x z * transferKernel a ω z y) := by
      have hcont : Continuous (fun z : ℝ =>
          harmonicIterKernel a ω k x z * transferKernel a ω z y) :=
        ((continuous_harmonicIterKernel_pair k ha hω).comp
          (continuous_const.prodMk continuous_id)).mul
          ((continuous_transferKernel_pair a ω).comp (continuous_id.prodMk continuous_const))
      refine ((hI_int.const_mul
          (I ^ k * harmonicKernelBound a ω x * harmonicKernelBound a ω y))).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (harmonicIterKernel_pos k ha hω x z).le
        (transferKernel_pos ha ω z y).le)]
      exact hpt z
    have hle := integral_mono hintL (hI_int.const_mul _) hpt
    rw [integral_const_mul] at hle
    calc
      (∫ z : ℝ, harmonicIterKernel a ω k x z * transferKernel a ω z y)
          ≤ (I ^ k * harmonicKernelBound a ω x * harmonicKernelBound a ω y) * I := hle
      _ = (∫ z : ℝ, harmonicKernelBound a ω z ^ 2) ^ (k + 1) *
            harmonicKernelBound a ω x * harmonicKernelBound a ω y := by
          dsimp [I]
          rw [pow_succ]
          ring

/-- Iterated transfer-operator representation:
`((T_{a,ω})^{k+1} ψ)(x) = ∫ K_{a,ω}^{k+1}(x, y) ψ(y) dy`. -/
theorem harmonicTransferOp_pow_apply_ae {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (k : ℕ)
    (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ((harmonicTransferOp ha hω ^ (k + 1)) ψ) =ᵐ[volume]
      fun x : ℝ => ∫ y : ℝ, (harmonicIterKernel a ω k x y : ℂ) * ψ y := by
  induction k generalizing ψ with
  | zero =>
    rw [pow_one]
    refine (harmonicTransferOp_apply_ae ha hω ψ).trans (ae_of_all _ fun x => ?_)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [harmonicIterKernel_zero]
  | succ k ih =>
    have hpow : (harmonicTransferOp ha hω ^ (k + 2)) ψ =
        (harmonicTransferOp ha hω ^ (k + 1)) (harmonicTransferOp ha hω ψ) := by
      rw [show k + 2 = (k + 1) + 1 by rfl, pow_succ]
      rfl
    rw [hpow]
    have houter := ih (harmonicTransferOp ha hω ψ)
    have hinner := harmonicTransferOp_apply_ae ha hω ψ
    filter_upwards [houter] with x hx
    rw [hx]
    have hae_z : (fun z : ℝ => (harmonicIterKernel a ω k x z : ℂ) *
          (harmonicTransferOp ha hω ψ) z) =ᵐ[volume]
        fun z => ∫ y : ℝ, (harmonicIterKernel a ω k x z : ℂ) *
          ((transferKernel a ω z y : ℂ) * ψ y) := by
      filter_upwards [hinner] with z hz
      rw [hz, integral_const_mul]
    rw [integral_congr_ae hae_z]
    let I : ℝ := ∫ z : ℝ, harmonicKernelBound a ω z ^ 2
    have hI_nonneg : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
    have hx_nonneg : 0 ≤ harmonicKernelBound a ω x := harmonicKernelBound_nonneg ha ω x
    have hBsq_int : Integrable (fun z : ℝ => harmonicKernelBound a ω z ^ 2) :=
      harmonicKernelBound_sq_integrable ha hω
    have hBψ_int : Integrable (fun y : ℝ => harmonicKernelBound a ω y * ‖ψ y‖) :=
      (harmonicSeparableKernel ha hω).integrable_bound_mul_norm ψ
    have hF_meas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        (harmonicIterKernel a ω k x p.1 : ℂ) * ((transferKernel a ω p.1 p.2 : ℂ) * ψ p.2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have hk1 : Continuous (fun p : ℝ × ℝ => (harmonicIterKernel a ω k x p.1 : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((continuous_harmonicIterKernel_pair k ha hω).comp
            (continuous_const.prodMk continuous_fst))
      have hk2 : Continuous (fun p : ℝ × ℝ => (transferKernel a ω p.1 p.2 : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_transferKernel_pair a ω)
      exact hk1.aestronglyMeasurable.mul
        (hk2.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ).comp_snd)
    have hF_int : Integrable (fun p : ℝ × ℝ =>
        (harmonicIterKernel a ω k x p.1 : ℂ) * ((transferKernel a ω p.1 p.2 : ℂ) * ψ p.2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      refine ((hBsq_int.mul_prod hBψ_int).const_mul (I ^ k * harmonicKernelBound a ω x)).mono'
        hF_meas (ae_of_all _ fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (harmonicIterKernel_pos k ha hω x p.1),
        abs_of_pos (transferKernel_pos ha ω p.1 p.2)]
      have h1 := harmonicIterKernel_le k ha hω x p.1
      have h2 := transferKernel_le_bound ha ω p.1 p.2
      calc
        harmonicIterKernel a ω k x p.1 * (transferKernel a ω p.1 p.2 * ‖ψ p.2‖)
            ≤ (I ^ k * harmonicKernelBound a ω x * harmonicKernelBound a ω p.1) *
                ((harmonicKernelBound a ω p.1 * harmonicKernelBound a ω p.2) * ‖ψ p.2‖) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
                (mul_nonneg (transferKernel_pos ha ω p.1 p.2).le (norm_nonneg _))
                (mul_nonneg (mul_nonneg (pow_nonneg hI_nonneg _) hx_nonneg)
                  (harmonicKernelBound_nonneg ha ω p.1))
        _ = (I ^ k * harmonicKernelBound a ω x) *
              (harmonicKernelBound a ω p.1 ^ 2 * (harmonicKernelBound a ω p.2 * ‖ψ p.2‖)) := by
            ring
    rw [integral_integral_swap hF_int]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hfn : ∀ z : ℝ, (harmonicIterKernel a ω k x z : ℂ) *
          ((transferKernel a ω z y : ℂ) * ψ y) =
        ((harmonicIterKernel a ω k x z * transferKernel a ω z y : ℝ) : ℂ) * ψ y := fun z => by
      push_cast; ring
    dsimp only
    have hof : (∫ z : ℝ, ((harmonicIterKernel a ω k x z * transferKernel a ω z y : ℝ) : ℂ)) =
        ((∫ z : ℝ, harmonicIterKernel a ω k x z * transferKernel a ω z y : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_congr_ae (ae_of_all _ hfn), integral_mul_const, hof,
      ← harmonicIterKernel_succ k ha hω x y]

/-! ### Periodic Thermal Circle Trace (`Z^{per}_{m+1} = Tr(T^{m+1})`) -/

/-- Cyclic successor index `(t + 1) mod (m + 1)` on the thermal circle. -/
def finWrapNext (m : ℕ) (t : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(t.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- Periodic harmonic Euclidean action over a thermal circle of `m + 1` time slices. -/
noncomputable def periodicHarmonicAction (m : ℕ) (a ω : ℝ) (φ : Fin (m + 1) → ℝ) : ℝ :=
  ∑ t : Fin (m + 1),
    ((φ t - φ (finWrapNext m t)) ^ 2 / (2 * a) +
      (a * ω ^ 2 / 4) * (φ t ^ 2 + φ (finWrapNext m t) ^ 2))

/-- Cyclic tridiagonal precision matrix on `m + 1` thermal slices. -/
noncomputable def periodicPrecisionMat (m : ℕ) (a ω : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun j k =>
    (if j = k then 2 / a + a * ω ^ 2 else 0) -
      (if finWrapNext m j = k then 1 / a else 0) -
      (if finWrapNext m k = j then 1 / a else 0)

private theorem sum_finWrapNext (m : ℕ) (f : Fin (m + 1) → ℝ) :
    ∑ t : Fin (m + 1), f (finWrapNext m t) = ∑ t : Fin (m + 1), f t := by
  refine Fintype.sum_bijective (finWrapNext m) ?_ (fun t => f (finWrapNext m t)) f fun _ => rfl
  refine Finite.injective_iff_bijective.mp fun j k hjk => Fin.ext ?_
  have hmod : (j.1 + 1) % (m + 1) = (k.1 + 1) % (m + 1) := congrArg Fin.val hjk
  by_cases hj : j.1 + 1 < m + 1 <;> by_cases hk : k.1 + 1 < m + 1
  · rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at hmod; omega
  · have hkeq : k.1 = m := by omega
    rw [Nat.mod_eq_of_lt hj, hkeq, Nat.mod_self] at hmod; omega
  · have hjeq : j.1 = m := by omega
    rw [hjeq, Nat.mod_self, Nat.mod_eq_of_lt hk] at hmod; omega
  · omega

theorem periodicHarmonicAction_eq_quadForm (m : ℕ) {a : ℝ} (ha : a ≠ 0) (ω : ℝ)
    (φ : Fin (m + 1) → ℝ) :
    periodicHarmonicAction m a ω φ =
      (1 / 2) * dotProduct φ (periodicPrecisionMat m a ω *ᵥ φ) := by
  unfold periodicHarmonicAction periodicPrecisionMat dotProduct mulVec
  dsimp only [of_apply]
  have hsum_sq : ∑ t : Fin (m + 1), (φ t ^ 2 + φ (finWrapNext m t) ^ 2) =
      2 * ∑ t : Fin (m + 1), φ t ^ 2 := by
    rw [Finset.sum_add_distrib, sum_finWrapNext m (fun t => φ t ^ 2)]
    ring
  have hkin : ∑ t : Fin (m + 1), (φ t - φ (finWrapNext m t)) ^ 2 / (2 * a) =
      (1 / a) * (∑ t : Fin (m + 1), φ t ^ 2) -
        (1 / a) * ∑ t : Fin (m + 1), φ t * φ (finWrapNext m t) := by
    have hsplit : ∀ t : Fin (m + 1), (φ t - φ (finWrapNext m t)) ^ 2 / (2 * a) =
        (φ t ^ 2 + φ (finWrapNext m t) ^ 2) / (2 * a) -
          φ t * φ (finWrapNext m t) / a := fun t => by
      field_simp [ha]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, hsum_sq]
    field_simp [ha]
  have hlhs :
      ∑ t : Fin (m + 1),
          ((φ t - φ (finWrapNext m t)) ^ 2 / (2 * a) +
            (a * ω ^ 2 / 4) * (φ t ^ 2 + φ (finWrapNext m t) ^ 2)) =
        (1 / a + a * ω ^ 2 / 2) * (∑ t : Fin (m + 1), φ t ^ 2) -
          (1 / a) * ∑ t : Fin (m + 1), φ t * φ (finWrapNext m t) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sq, hkin]
    ring
  have hrhs_diag : (∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
      φ j * ((if j = k then 2 / a + a * ω ^ 2 else 0) * φ k)) =
      (2 / a + a * ω ^ 2) * ∑ j : Fin (m + 1), φ j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring
  have hrhs_fwd : (∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
      φ j * ((if finWrapNext m j = k then 1 / a else 0) * φ k)) =
      (1 / a) * ∑ j : Fin (m + 1), φ j * φ (finWrapNext m j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring
  have hrhs_bwd : (∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
      φ j * ((if finWrapNext m k = j then 1 / a else 0) * φ k)) =
      (1 / a) * ∑ k : Fin (m + 1), φ k * φ (finWrapNext m k) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hid : ∀ j : Fin (m + 1),
        φ j * ((if finWrapNext m k = j then 1 / a else 0) * φ k) =
          if j = finWrapNext m k then φ (finWrapNext m k) * ((1 / a) * φ k) else 0 := by
      intro j
      by_cases h1 : j = finWrapNext m k
      · subst h1; simp
      · have h2 : finWrapNext m k ≠ j := fun h => h1 h.symm
        simp [h1, h2]
    simp only [hid, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hrhs : (∑ j : Fin (m + 1), φ j * ∑ k : Fin (m + 1),
      ((if j = k then 2 / a + a * ω ^ 2 else 0) -
        (if finWrapNext m j = k then 1 / a else 0) -
        (if finWrapNext m k = j then 1 / a else 0)) * φ k) =
      (2 / a + a * ω ^ 2) * (∑ j : Fin (m + 1), φ j ^ 2) -
        2 * ((1 / a) * ∑ j : Fin (m + 1), φ j * φ (finWrapNext m j)) := by
    have hexpand : ∀ j : Fin (m + 1),
        φ j * (∑ k : Fin (m + 1),
          ((if j = k then 2 / a + a * ω ^ 2 else 0) -
            (if finWrapNext m j = k then 1 / a else 0) -
            (if finWrapNext m k = j then 1 / a else 0)) * φ k) =
        (∑ k : Fin (m + 1), φ j * ((if j = k then 2 / a + a * ω ^ 2 else 0) * φ k)) -
          (∑ k : Fin (m + 1), φ j * ((if finWrapNext m j = k then 1 / a else 0) * φ k)) -
          (∑ k : Fin (m + 1), φ j * ((if finWrapNext m k = j then 1 / a else 0) * φ k)) := by
      intro j
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hexpand, Finset.sum_sub_distrib]
    rw [hrhs_diag, hrhs_fwd, hrhs_bwd]
    ring
  have hdp : ∀ j : Fin (m + 1),
      ((fun k : Fin (m + 1) =>
        (if j = k then 2 / a + a * ω ^ 2 else 0) -
          (if finWrapNext m j = k then 1 / a else 0) -
          (if finWrapNext m k = j then 1 / a else 0)) ⬝ᵥ φ) =
        ∑ k : Fin (m + 1),
          ((if j = k then 2 / a + a * ω ^ 2 else 0) -
            (if finWrapNext m j = k then 1 / a else 0) -
            (if finWrapNext m k = j then 1 / a else 0)) * φ k := fun _ => rfl
  rw [hlhs]
  simp_rw [hdp]
  rw [hrhs]
  field_simp [ha]

/-- Periodic thermal circle partition function `Z^{per}_{m+1}` on `m + 1` time slices. -/
noncomputable def periodicPartitionZ (m : ℕ) (a ω : ℝ) : ℝ :=
  (2 * Real.pi * a) ^ (-(((m : ℝ) + 1) / 2)) *
    ∫ φ : Fin (m + 1) → ℝ, Real.exp (-periodicHarmonicAction m a ω φ)

private theorem periodicPartitionZ_integrand_eq (m : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ)
    (φ : Fin (m + 1) → ℝ) :
    (2 * Real.pi * a) ^ (-(((m : ℝ) + 1) / 2)) * Real.exp (-periodicHarmonicAction m a ω φ) =
      ∏ t : Fin (m + 1), transferKernel a ω (φ t) (φ (finWrapNext m t)) := by
  unfold transferKernel periodicHarmonicAction
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ))),
    ← Real.rpow_mul (by positivity), ← Real.exp_sum, ← Finset.sum_neg_distrib]
  congr 1
  · congr 1
    push_cast
    ring

private theorem integrable_exp_neg_periodicHarmonicAction (m : ℕ) {a ω : ℝ} (ha : 0 < a)
    (hω : 0 < ω) :
    Integrable (fun φ : Fin (m + 1) → ℝ => Real.exp (-periodicHarmonicAction m a ω φ)) := by
  have hc : 0 < a * ω ^ 2 / 2 := by positivity
  have hdom : Integrable (fun φ : Fin (m + 1) → ℝ =>
      ∏ t : Fin (m + 1), Real.exp (-(a * ω ^ 2 / 2) * φ t ^ 2)) :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hc
  have hcont : Continuous (fun φ : Fin (m + 1) → ℝ =>
      Real.exp (-periodicHarmonicAction m a ω φ)) := by
    refine Real.continuous_exp.comp (Continuous.neg ?_)
    unfold periodicHarmonicAction
    refine continuous_finsetSum Finset.univ fun t _ => ?_
    have ht1 : Continuous (fun φ : Fin (m + 1) → ℝ => φ t ^ 2) :=
      (continuous_apply t : Continuous (fun φ : Fin (m + 1) → ℝ => φ t)).pow 2
    have ht2 : Continuous (fun φ : Fin (m + 1) → ℝ => φ (finWrapNext m t) ^ 2) :=
      (continuous_apply (finWrapNext m t) :
        Continuous (fun φ : Fin (m + 1) → ℝ => φ (finWrapNext m t))).pow 2
    exact ((((continuous_apply t).sub (continuous_apply (finWrapNext m t))).pow 2).div_const
      (2 * a)).add (continuous_const.mul (ht1.add ht2))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  unfold periodicHarmonicAction
  have hkin_nonneg : 0 ≤ ∑ t : Fin (m + 1), (φ t - φ (finWrapNext m t)) ^ 2 / (2 * a) :=
    Finset.sum_nonneg fun t _ => by positivity
  have hsum_sq : ∑ t : Fin (m + 1), (φ t ^ 2 + φ (finWrapNext m t) ^ 2) =
      2 * ∑ t : Fin (m + 1), φ t ^ 2 := by
    rw [Finset.sum_add_distrib, sum_finWrapNext m (fun t => φ t ^ 2)]
    ring
  calc
    -(∑ t : Fin (m + 1),
        ((φ t - φ (finWrapNext m t)) ^ 2 / (2 * a) +
          (a * ω ^ 2 / 4) * (φ t ^ 2 + φ (finWrapNext m t) ^ 2)))
        = -(∑ t : Fin (m + 1), (φ t - φ (finWrapNext m t)) ^ 2 / (2 * a) +
            (a * ω ^ 2 / 2) * ∑ t : Fin (m + 1), φ t ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sq]
          ring
    _ ≤ -((a * ω ^ 2 / 2) * ∑ t : Fin (m + 1), φ t ^ 2) := by linarith
    _ = ∑ t : Fin (m + 1), -(a * ω ^ 2 / 2) * φ t ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring

private theorem prod_finWrapNext_eq_openChain (m : ℕ) (K : ℝ → ℝ → ℝ) (φ : Fin (m + 1) → ℝ) :
    (∏ t : Fin (m + 1), K (φ t) (φ (finWrapNext m t))) =
      openChain K m (φ 0) (fun i : Fin m => φ i.succ) (φ 0) := by
  cases m with
  | zero =>
    have h0 : finWrapNext 0 0 = 0 := Fin.ext (by simp [finWrapNext])
    simp [openChain, h0]
  | succ m =>
    have hprefix : ∀ (r : ℕ) (hr : r ≤ m),
        openChain K r (φ 0) (fun i : Fin r => φ ⟨i.1 + 1, by omega⟩) (φ ⟨r + 1, by omega⟩) =
          ∏ i : Fin (r + 1), K (φ ⟨i.1, by omega⟩) (φ ⟨i.1 + 1, by omega⟩) := by
      intro r hr
      induction r with
      | zero => simp [openChain]
      | succ r ih =>
        unfold openChain
        have hinit : Fin.init (fun i : Fin (r + 1) => φ ⟨i.1 + 1, by omega⟩) =
            fun i : Fin r => φ ⟨i.1 + 1, by omega⟩ := rfl
        have hlast : (fun i : Fin (r + 1) => φ ⟨i.1 + 1, by omega⟩) (Fin.last r) =
            φ ⟨r + 1, by omega⟩ := rfl
        rw [hinit, hlast, ih (by omega)]
        conv_rhs => rw [Fin.prod_univ_castSucc]
        rfl
    have htop := hprefix m le_rfl
    have hhead :
        (∏ i : Fin (m + 1), K (φ ⟨i.1, by omega⟩) (φ ⟨i.1 + 1, by omega⟩)) =
          ∏ i : Fin (m + 1),
            K (φ i.castSucc) (φ (finWrapNext (m + 1) i.castSucc)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : i.1 < m + 1 := i.isLt
      have hcast_i : i.castSucc.1 = i.1 := rfl
      have hn : finWrapNext (m + 1) i.castSucc = ⟨i.1 + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by rw [hcast_i]; omega))
      rw [hn]
      rfl
    have hlast_wrap : finWrapNext (m + 1) (Fin.last (m + 1)) = 0 :=
      Fin.ext (by simp [finWrapNext])
    rw [Fin.prod_univ_castSucc, ← hhead, ← htop, hlast_wrap]
    rfl

theorem periodicPartitionZ_eq_integral_diag (m : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    periodicPartitionZ m a ω = ∫ x : ℝ, harmonicIterKernel a ω m x x := by
  unfold periodicPartitionZ harmonicIterKernel
  rw [← integral_const_mul]
  simp_rw [periodicPartitionZ_integrand_eq m ha ω, prod_finWrapNext_eq_openChain m]
  let e0 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp0 : MeasurePreserving e0 (volume : Measure (Fin (m + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
    rw [volume_pi, volume_pi]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
  have hrew : ∀ φ : Fin (m + 1) → ℝ,
      openChain (transferKernel a ω) m (φ 0) (fun i : Fin m => φ i.succ) (φ 0) =
        openChain (transferKernel a ω) m (e0 φ).1 (e0 φ).2 (e0 φ).1 := fun _ => rfl
  have hint : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      openChain (transferKernel a ω) m p.1 p.2 p.1)
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
    have horig : Integrable (fun φ : Fin (m + 1) → ℝ =>
        (2 * Real.pi * a) ^ (-(((m : ℝ) + 1) / 2)) *
          Real.exp (-periodicHarmonicAction m a ω φ)) :=
      (integrable_exp_neg_periodicHarmonicAction m ha hω).const_mul _
    simp_rw [periodicPartitionZ_integrand_eq m ha ω, prod_finWrapNext_eq_openChain m] at horig
    exact (hmp0.integrable_comp_emb e0.measurableEmbedding).mp horig
  have hcomp := hmp0.integral_comp e0.measurableEmbedding (g := fun p : ℝ × (Fin m → ℝ) =>
    openChain (transferKernel a ω) m p.1 p.2 p.1)
  rw [show (∫ φ : Fin (m + 1) → ℝ,
        openChain (transferKernel a ω) m (φ 0) (fun i : Fin m => φ i.succ) (φ 0)) =
      ∫ φ : Fin (m + 1) → ℝ,
        openChain (transferKernel a ω) m (e0 φ).1 (e0 φ).2 (e0 φ).1 from
    integral_congr_ae (ae_of_all _ hrew), hcomp]
  exact integral_prod _ hint

theorem periodicPartitionZ_eq_closedForm (m : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    periodicPartitionZ m a ω =
      (2 * Real.sinh (((m : ℝ) + 1) * latticeDispersion a ω * a / 2))⁻¹ := by
  rw [periodicPartitionZ_eq_integral_diag m ha hω]
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  set u := κ * ((m : ℝ) + 1) * a
  have hu : 0 < u := by positivity
  have hsh_u2 : 0 < Real.sinh (u / 2) := sinh_pos_of_pos (by positivity)
  have hch_u2 : 0 < Real.cosh (u / 2) := Real.cosh_pos _
  have hth_u2 : 0 < Real.tanh (u / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh_u2 hch_u2
  have hsh_a : 0 < Real.sinh (κ * a) := sinh_pos_of_pos (mul_pos hκ ha)
  set α := (Real.sinh (κ * a) / a) * Real.tanh (u / 2)
  have hα : 0 < α := mul_pos (div_pos hsh_a ha) hth_u2
  have hdiag : ∀ x : ℝ, harmonicIterKernel a ω m x x =
      discretePrefactor m a ω * Real.exp (-α * x ^ 2) := fun x => by
    rw [harmonicIterKernel_eq_partitionZ m ha ω x x]
    rw [partitionZ_eq_discretePrefactor m ha hω x x (classicalSaddle m a ω x x)
      (precisionMat_mulVec_classicalSaddle m ha hω x x)]
    congr 2
    rw [harmonicAction_classicalSaddle_eq m ha hω x x]
    have hch_sub : Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := by
      have hc := Real.cosh_two_mul (u / 2)
      rw [show 2 * (u / 2) = u by ring] at hc
      linarith [Real.cosh_sq_sub_sinh_sq (u / 2)]
    have hsh_u : Real.sinh u = 2 * Real.sinh (u / 2) * Real.cosh (u / 2) := by
      have hs := Real.sinh_two_mul (u / 2)
      rwa [show 2 * (u / 2) = u by ring] at hs
    have hquo : ((x ^ 2 + x ^ 2) * Real.cosh u - 2 * x * x) / (2 * Real.sinh u) =
        Real.tanh (u / 2) * x ^ 2 := by
      rw [show (x ^ 2 + x ^ 2) * Real.cosh u - 2 * x * x = 2 * x ^ 2 * (Real.cosh u - 1) by ring,
        hch_sub, hsh_u, Real.tanh_eq_sinh_div_cosh]
      field_simp [hsh_u2.ne', hch_u2.ne']
    have hu_eq : latticeDispersion a ω * ((m : ℝ) + 1) * a = u := rfl
    rw [show latticeDispersion a ω * a = κ * a from rfl, hu_eq, hquo]
    dsimp [α]
    ring
  simp_rw [hdiag, integral_const_mul, integral_gaussian]
  have hsh_u : Real.sinh u = 2 * Real.sinh (u / 2) * Real.cosh (u / 2) := by
    have hs := Real.sinh_two_mul (u / 2)
    rwa [show 2 * (u / 2) = u by ring] at hs
  have hpre_pos : 0 < discretePrefactor m a ω := by
    unfold discretePrefactor
    exact Real.sqrt_pos.mpr (div_pos hsh_a (mul_pos (by positivity) (sinh_pos_of_pos hu)))
  have hrt_pos : 0 < Real.sqrt (Real.pi / α) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)
  have hrhs_pos : 0 < (2 * Real.sinh (((m : ℝ) + 1) * κ * a / 2))⁻¹ := by
    rw [show ((m : ℝ) + 1) * κ * a / 2 = u / 2 by dsimp [u]; ring]
    exact inv_pos.mpr (mul_pos two_pos hsh_u2)
  have hsq : (discretePrefactor m a ω * Real.sqrt (Real.pi / α)) ^ 2 =
      ((2 * Real.sinh (((m : ℝ) + 1) * κ * a / 2))⁻¹) ^ 2 := by
    rw [mul_pow, show discretePrefactor m a ω ^ 2 =
        Real.sinh (κ * a) / (2 * Real.pi * a * Real.sinh u) from
      Real.sq_sqrt (by positivity), Real.sq_sqrt (div_pos Real.pi_pos hα).le]
    dsimp [α]
    rw [show ((m : ℝ) + 1) * κ * a / 2 = u / 2 by dsimp [u]; ring, hsh_u,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [ha.ne', Real.pi_pos.ne', hsh_a.ne', hsh_u2.ne', hch_u2.ne']
  nlinarith [mul_pos hpre_pos hrt_pos]

theorem tsum_harmonicEigenval_pow (m : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    (∑' n : ℕ, harmonicEigenval a ω n ^ (m + 1)) =
      (2 * Real.sinh (((m : ℝ) + 1) * latticeDispersion a ω * a / 2))⁻¹ := by
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  set x := ((m : ℝ) + 1) * κ * a / 2
  have hx : 0 < x := by positivity
  set r := Real.exp (-(2 * x))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ n : ℕ, harmonicEigenval a ω n ^ (m + 1) = Real.exp (-x) * r ^ n := fun n => by
    unfold harmonicEigenval
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    dsimp [x]
    push_cast
    ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hsub : 1 - r = Real.exp (-x) * (2 * Real.sinh x) := by
    dsimp [r]
    rw [Real.sinh_eq]
    have hid : Real.exp (-x) * (2 * ((Real.exp x - Real.exp (-x)) / 2)) =
        Real.exp (-x) * Real.exp x - Real.exp (-x) * Real.exp (-x) := by ring
    rw [hid, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    congr 2
    ring
  have hexp_ne : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
  rw [hsub]
  field_simp [hexp_ne, (sinh_pos_of_pos hx).ne']

/-- Exact periodic thermal circle trace identity:
`Z^{per}_{m+1} = ∫ K_{a,ω}^{m+1}(x, x) dx = ∑' n, λ_n^{m+1}`. -/
theorem periodicPartitionZ_eq_tsum_eigenval (m : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    periodicPartitionZ m a ω = ∑' n : ℕ, harmonicEigenval a ω n ^ (m + 1) :=
  (periodicPartitionZ_eq_closedForm m ha hω).trans (tsum_harmonicEigenval_pow m ha hω).symm

/-- Continuum thermal limit: `Z^{per}_M(β / M, ω) → (2 sinh(ω β / 2))⁻¹` at fixed `β > 0`. -/
theorem tendsto_periodicPartitionZ {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    Tendsto (fun m : ℕ => periodicPartitionZ m (β / ((m : ℝ) + 1)) ω) atTop
      (𝓝 ((2 * Real.sinh (ω * β / 2))⁻¹)) := by
  have hfn : (fun m : ℕ => periodicPartitionZ m (β / ((m : ℝ) + 1)) ω) =
      fun m : ℕ => (2 * Real.sinh (latticeDispersion (β / ((m : ℝ) + 1)) ω * β / 2))⁻¹ := by
    ext m
    have ha : 0 < β / ((m : ℝ) + 1) := by positivity
    rw [periodicPartitionZ_eq_closedForm m ha hω]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [show ((m : ℝ) + 1) * latticeDispersion (β / ((m : ℝ) + 1)) ω * (β / ((m : ℝ) + 1)) / 2 =
        latticeDispersion (β / ((m : ℝ) + 1)) ω * β / 2 by field_simp [hm1]]
  rw [hfn]
  have hκ := tendsto_latticeDispersion hβ hω
  have harg : Tendsto (fun m : ℕ => latticeDispersion (β / ((m : ℝ) + 1)) ω * β / 2) atTop
      (𝓝 (ω * β / 2)) :=
    (hκ.mul_const β).div_const 2
  have hden : Tendsto (fun m : ℕ => 2 * Real.sinh (latticeDispersion (β / ((m : ℝ) + 1)) ω * β / 2))
      atTop (𝓝 (2 * Real.sinh (ω * β / 2))) :=
    (Real.continuous_sinh.continuousAt.tendsto.comp harg).const_mul 2
  exact hden.inv₀ (mul_pos two_pos (sinh_pos_of_pos (by positivity))).ne'

/-! ### Effective-Mass Monotonicity and Plateau Convergence -/

private theorem continuousLinearMap_pow_selfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hsa : IsSelfAdjoint T)
    (k : ℕ) (u v : E) :
    ⟪(T ^ k) u, v⟫_ℂ = ⟪u, (T ^ k) v⟫_ℂ := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  induction k generalizing u v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have hsym_step : ⟪T ((T ^ k) u), v⟫_ℂ = ⟪(T ^ k) u, T v⟫_ℂ := hsym ((T ^ k) u) v
    have hcomm : (T ^ k) (T v) = T ((T ^ k) v) := by
      change (T ^ k * T) v = (T * T ^ k) v
      rw [← pow_succ, ← pow_succ']
    change ⟪T ((T ^ k) u), v⟫_ℂ = ⟪u, T ((T ^ k) v)⟫_ℂ
    rw [hsym_step, ih u (T v), hcomm]

/-- Operator-level Cauchy–Schwarz log-convexity for any `ψ ∈ L²(ℝ)` and `k : ℕ`. -/
theorem harmonic_correlator_log_convex {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (ψ : Lp ℂ 2 (volume : Measure ℝ)) (k : ℕ) :
    (⟪ψ, (harmonicTransferOp ha hω ^ (k + 1)) ψ⟫_ℂ).re ^ 2 ≤
      (⟪ψ, (harmonicTransferOp ha hω ^ k) ψ⟫_ℂ).re *
        (⟪ψ, (harmonicTransferOp ha hω ^ (k + 2)) ψ⟫_ℂ).re := by
  set T := harmonicTransferOp ha hω
  have hsa : IsSelfAdjoint T := harmonicTransferOp_isSelfAdjoint ha hω
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · set u := (T ^ m) ψ
    set v := (T ^ (m + 1)) ψ
    have hev0 : ⟪ψ, (T ^ (m + m)) ψ⟫_ℂ = ⟪u, u⟫_ℂ := by
      have hk : (T ^ (m + m)) ψ = (T ^ m) u := by
        rw [pow_add]; rfl
      rw [hk]
      exact (continuousLinearMap_pow_selfAdjoint hsa m ψ u).symm
    have hev1 : ⟪ψ, (T ^ (m + m + 1)) ψ⟫_ℂ = ⟪u, v⟫_ℂ := by
      have hk : (T ^ (m + m + 1)) ψ = (T ^ m) v := by
        rw [show m + m + 1 = m + (m + 1) by ring, pow_add]; rfl
      rw [hk]
      exact (continuousLinearMap_pow_selfAdjoint hsa m ψ v).symm
    have hev2 : ⟪ψ, (T ^ (m + m + 2)) ψ⟫_ℂ = ⟪v, v⟫_ℂ := by
      have hk : (T ^ (m + m + 2)) ψ = (T ^ (m + 1)) v := by
        rw [show m + m + 2 = (m + 1) + (m + 1) by ring, pow_add]; rfl
      rw [hk]
      exact (continuousLinearMap_pow_selfAdjoint hsa (m + 1) ψ v).symm
    rw [hev0, hev1, hev2]
    have hre_sq : (⟪u, v⟫_ℂ).re ^ 2 ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := by
      have h := Complex.abs_re_le_norm ⟪u, v⟫_ℂ
      rw [← sq_abs (⟪u, v⟫_ℂ).re]
      nlinarith [abs_nonneg (⟪u, v⟫_ℂ).re, norm_nonneg ⟪u, v⟫_ℂ]
    have hcs : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      have h := norm_inner_le_norm (𝕜 := ℂ) u v
      nlinarith [norm_nonneg ⟪u, v⟫_ℂ, norm_nonneg u, norm_nonneg v]
    have huu : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [huu, hvv]
    exact hre_sq.trans hcs
  · set u := (T ^ m) ψ
    have hTm : (T ^ (m + 1)) ψ = T u := by rw [pow_succ']; rfl
    have h1 : ⟪ψ, (T ^ (2 * m + 1)) ψ⟫_ℂ = ⟪u, T u⟫_ℂ := by
      have hk : (T ^ (2 * m + 1)) ψ = (T ^ m) (T u) := by
        rw [show 2 * m + 1 = m + (1 + m) by ring, pow_add, pow_add, pow_one]; rfl
      rw [hk]
      exact (continuousLinearMap_pow_selfAdjoint hsa m ψ (T u)).symm
    have h2 : ⟪ψ, (T ^ (2 * m + 1 + 1)) ψ⟫_ℂ = ⟪T u, T u⟫_ℂ := by
      rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by ring, pow_add]
      change ⟪ψ, (T ^ (m + 1)) ((T ^ (m + 1)) ψ)⟫_ℂ = ⟪T u, T u⟫_ℂ
      rw [← continuousLinearMap_pow_selfAdjoint hsa (m + 1) ψ, hTm]
    have h3 : ⟪ψ, (T ^ (2 * m + 1 + 2)) ψ⟫_ℂ = ⟪T u, T (T u)⟫_ℂ := by
      rw [show 2 * m + 1 + 2 = (m + 1) + ((m + 1) + 1) by ring, pow_add]
      change ⟪ψ, (T ^ (m + 1)) ((T ^ ((m + 1) + 1)) ψ)⟫_ℂ = ⟪T u, T (T u)⟫_ℂ
      have hsucc : (T ^ ((m + 1) + 1)) ψ = T ((T ^ (m + 1)) ψ) := by rw [pow_succ']; rfl
      rw [hsucc, ← continuousLinearMap_pow_selfAdjoint hsa (m + 1) ψ, hTm]
    rw [h1, h2, h3]
    set A := (⟪u, T u⟫_ℂ).re
    set B := (⟪T u, T u⟫_ℂ).re
    set C := (⟪T u, T (T u)⟫_ℂ).re
    have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := fun t => by
      have hpos := (harmonicTransferOp_pos_semidef ha hω (u + (t : ℂ) • T u)).1
      have hsym : ⟪u, T (T u)⟫_ℂ = ⟪T u, T u⟫_ℂ :=
        (continuousLinearMap_pow_selfAdjoint hsa 1 u (T u)).symm.trans (by simp [pow_one])
      have hlin : ⟪u + (t : ℂ) • T u, T (u + (t : ℂ) • T u)⟫_ℂ =
          ⟪u, T u⟫_ℂ + ((2 * t : ℝ) : ℂ) * ⟪T u, T u⟫_ℂ +
            ((t ^ 2 : ℝ) : ℂ) * ⟪T u, T (T u)⟫_ℂ := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, hsym]
        push_cast
        ring
      rw [hlin] at hpos
      have hre : (⟪u, T u⟫_ℂ + ((2 * t : ℝ) : ℂ) * ⟪T u, T u⟫_ℂ +
          ((t ^ 2 : ℝ) : ℂ) * ⟪T u, T (T u)⟫_ℂ).re =
          A + 2 * t * B + t ^ 2 * C := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, A, B, C]
      linarith
    have hA : 0 ≤ A := by simpa using hquad 0
    by_cases hC : C = 0
    · by_contra hgt
      have hB : B ≠ 0 := fun h0 => by apply hgt; rw [h0, hC]; simp
      have hbad := hquad (-(A + 1) / (2 * B))
      rw [hC, mul_zero, add_zero] at hbad
      have hid : A + 2 * (-(A + 1) / (2 * B)) * B = -1 := by
        field_simp [hB]
        ring
      linarith
    · have hCpos : 0 < C := (harmonicTransferOp_pos_semidef ha hω (T u)).1.lt_of_ne' hC
      have hmin := hquad (-B / C)
      have hid : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp [hCpos.ne']
        ring
      rw [hid] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hCpos.le
      rw [sub_mul, div_mul_cancel₀ _ hCpos.ne', zero_mul] at hmul
      linarith

/-- Spectral Euclidean correlator `C_w(k) = ∑' n, w_n λ_n^k` for nonnegative weights `w`. -/
noncomputable def spectralCorrelator (a ω : ℝ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, w n * harmonicEigenval a ω n ^ k

theorem spectralCorrelator_summable {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {w : ℕ → ℝ} (hw_nn : ∀ n, 0 ≤ w n) (hw_sum : Summable w) (k : ℕ) :
    Summable (fun n : ℕ => w n * harmonicEigenval a ω n ^ k) := by
  have hκ : 0 < latticeDispersion a ω := latticeDispersion_pos ha hω
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hw_nn n)
    (pow_nonneg (harmonicEigenval_pos a ω n).le _)) (fun n => ?_) hw_sum
  have hle : harmonicEigenval a ω n ^ k ≤ 1 := by
    refine pow_le_one₀ (harmonicEigenval_pos a ω n).le ?_
    unfold harmonicEigenval
    refine Real.exp_le_one_iff.mpr ?_
    have hn_nonneg : (0 : ℝ) ≤ ((n : ℝ) + 1 / 2) * latticeDispersion a ω * a := by positivity
    linarith
  exact mul_le_of_le_one_right (hw_nn n) hle

theorem spectralCorrelator_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {w : ℕ → ℝ} (hw_nn : ∀ n, 0 ≤ w n) (hw_sum : Summable w)
    {n0 : ℕ} (hn0 : 0 < w n0) (k : ℕ) :
    0 < spectralCorrelator a ω w k := by
  have hsumm := spectralCorrelator_summable ha hω hw_nn hw_sum k
  have hterm : 0 < w n0 * harmonicEigenval a ω n0 ^ k :=
    mul_pos hn0 (pow_pos (harmonicEigenval_pos a ω n0) k)
  exact lt_of_lt_of_le hterm (Summable.le_tsum hsumm n0 fun m _ =>
    mul_nonneg (hw_nn m) (pow_nonneg (harmonicEigenval_pos a ω m).le _))

theorem spectralCorrelator_log_convex {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {w : ℕ → ℝ} (hw_nn : ∀ n, 0 ≤ w n) (hw_sum : Summable w) (k : ℕ) :
    spectralCorrelator a ω w (k + 1) ^ 2 ≤
      spectralCorrelator a ω w k * spectralCorrelator a ω w (k + 2) := by
  have hs0 := spectralCorrelator_summable ha hω hw_nn hw_sum k
  have hs1 := spectralCorrelator_summable ha hω hw_nn hw_sum (k + 1)
  have hs2 := spectralCorrelator_summable ha hω hw_nn hw_sum (k + 2)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * spectralCorrelator a ω w k +
      2 * t * spectralCorrelator a ω w (k + 1) + spectralCorrelator a ω w (k + 2) := by
    intro t
    have h0 := hs0.mul_left (t ^ 2)
    have h1 := hs1.mul_left (2 * t)
    have hsum_all := (h0.add h1).add hs2
    have hpt : ∀ n : ℕ, 0 ≤ (t ^ 2 * (w n * harmonicEigenval a ω n ^ k) +
        2 * t * (w n * harmonicEigenval a ω n ^ (k + 1))) +
        w n * harmonicEigenval a ω n ^ (k + 2) := fun n => by
      have hid : (t ^ 2 * (w n * harmonicEigenval a ω n ^ k) +
            2 * t * (w n * harmonicEigenval a ω n ^ (k + 1))) +
            w n * harmonicEigenval a ω n ^ (k + 2) =
          w n * harmonicEigenval a ω n ^ k * (t + harmonicEigenval a ω n) ^ 2 := by
        rw [pow_succ, pow_succ]
        ring
      rw [hid]
      exact mul_nonneg (mul_nonneg (hw_nn n)
        (pow_nonneg (harmonicEigenval_pos a ω n).le _)) (sq_nonneg _)
    have hnonneg : 0 ≤ ∑' n : ℕ, ((t ^ 2 * (w n * harmonicEigenval a ω n ^ k) +
        2 * t * (w n * harmonicEigenval a ω n ^ (k + 1))) +
        w n * harmonicEigenval a ω n ^ (k + 2)) :=
      tsum_nonneg hpt
    rw [(h0.add h1).tsum_add hs2, h0.tsum_add h1, tsum_mul_left, tsum_mul_left] at hnonneg
    exact hnonneg
  by_cases hC : spectralCorrelator a ω w k = 0
  · by_contra hgt
    have hB : spectralCorrelator a ω w (k + 1) ≠ 0 := fun h0 => by
      apply hgt; rw [h0, hC]; simp
    have hbad := hquad (-(spectralCorrelator a ω w (k + 2) + 1) /
      (2 * spectralCorrelator a ω w (k + 1)))
    rw [hC, mul_zero, zero_add] at hbad
    have hid : 2 * (-(spectralCorrelator a ω w (k + 2) + 1) /
          (2 * spectralCorrelator a ω w (k + 1))) * spectralCorrelator a ω w (k + 1) +
        spectralCorrelator a ω w (k + 2) = -1 := by
      field_simp [hB]
      ring
    linarith
  · have hC_nonneg : 0 ≤ spectralCorrelator a ω w k :=
      tsum_nonneg fun n => mul_nonneg (hw_nn n) (pow_nonneg (harmonicEigenval_pos a ω n).le _)
    have hCpos : 0 < spectralCorrelator a ω w k := hC_nonneg.lt_of_ne' hC
    have hmin := hquad (-spectralCorrelator a ω w (k + 1) / spectralCorrelator a ω w k)
    have hid :
        (-spectralCorrelator a ω w (k + 1) / spectralCorrelator a ω w k) ^ 2 *
            spectralCorrelator a ω w k +
          2 * (-spectralCorrelator a ω w (k + 1) / spectralCorrelator a ω w k) *
            spectralCorrelator a ω w (k + 1) +
          spectralCorrelator a ω w (k + 2) =
        spectralCorrelator a ω w (k + 2) -
          spectralCorrelator a ω w (k + 1) ^ 2 / spectralCorrelator a ω w k := by
      field_simp [hCpos.ne']
      ring
    rw [hid] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin hCpos.le
    rw [sub_mul, div_mul_cancel₀ _ hCpos.ne', zero_mul] at hmul
    linarith

/-- Parity-odd effective mass gap `m_eff(k) = (1/a) log(C_w(k)/C_w(k+1)) - κ(a,ω)/2`. -/
noncomputable def effectiveMassGap (a ω : ℝ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / a) * Real.log (spectralCorrelator a ω w k / spectralCorrelator a ω w (k + 1)) -
    latticeDispersion a ω / 2

theorem effectiveMassGap_antitone {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {w : ℕ → ℝ} (hw_nn : ∀ n, 0 ≤ w n) (hw_sum : Summable w)
    {n0 : ℕ} (hn0 : 0 < w n0) (k : ℕ) :
    effectiveMassGap a ω w (k + 1) ≤ effectiveMassGap a ω w k := by
  have hk0 := spectralCorrelator_pos ha hω hw_nn hw_sum hn0 k
  have hk1 := spectralCorrelator_pos ha hω hw_nn hw_sum hn0 (k + 1)
  have hk2 := spectralCorrelator_pos ha hω hw_nn hw_sum hn0 (k + 2)
  have hcs := spectralCorrelator_log_convex ha hω hw_nn hw_sum k
  have hratio : spectralCorrelator a ω w (k + 1) / spectralCorrelator a ω w (k + 2) ≤
      spectralCorrelator a ω w k / spectralCorrelator a ω w (k + 1) := by
    rw [div_le_div_iff₀ hk2 hk1]
    linarith
  have hlog : Real.log (spectralCorrelator a ω w (k + 1) / spectralCorrelator a ω w (k + 2)) ≤
      Real.log (spectralCorrelator a ω w k / spectralCorrelator a ω w (k + 1)) :=
    Real.log_le_log (div_pos hk1 hk2) hratio
  unfold effectiveMassGap
  have hdiv := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr ha.le)
  linarith

theorem effectiveMassGap_ge_and_tendsto {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {w : ℕ → ℝ} (hw_nn : ∀ n, 0 ≤ w n) (hw_sum : Summable w)
    (hw0 : w 0 = 0) (hw1 : 0 < w 1) :
    (∀ k : ℕ, latticeDispersion a ω ≤ effectiveMassGap a ω w k) ∧
      Tendsto (effectiveMassGap a ω w) atTop (𝓝 (latticeDispersion a ω)) := by
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  have hlam1_pos : 0 < harmonicEigenval a ω 1 := harmonicEigenval_pos a ω 1
  have hlam_le : ∀ n : ℕ, 1 ≤ n → harmonicEigenval a ω n ≤ harmonicEigenval a ω 1 := by
    intro n hn
    unfold harmonicEigenval
    refine Real.exp_le_exp.mpr ?_
    have hn_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul : ((1 : ℝ) + 1 / 2) * κ * a ≤ ((n : ℝ) + 1 / 2) * κ * a := by
      nlinarith [mul_pos hκ ha]
    linarith
  have hbound_ge : ∀ k : ℕ, κ ≤ effectiveMassGap a ω w k := by
    intro k
    have hk0 := spectralCorrelator_pos ha hω hw_nn hw_sum hw1 k
    have hk1 := spectralCorrelator_pos ha hω hw_nn hw_sum hw1 (k + 1)
    have hsumm0 := spectralCorrelator_summable ha hω hw_nn hw_sum k
    have hsumm1 := spectralCorrelator_summable ha hω hw_nn hw_sum (k + 1)
    have hle_sum : spectralCorrelator a ω w (k + 1) ≤
        harmonicEigenval a ω 1 * spectralCorrelator a ω w k := by
      unfold spectralCorrelator
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n => ?_) hsumm1 (hsumm0.mul_left _)
      by_cases hn : n = 0
      · subst hn; simp [hw0]
      · have hge1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hn_pos : 0 ≤ w n * harmonicEigenval a ω n ^ k :=
          mul_nonneg (hw_nn n) (pow_nonneg (harmonicEigenval_pos a ω n).le _)
        rw [pow_succ']
        calc
          w n * (harmonicEigenval a ω n * harmonicEigenval a ω n ^ k)
              = (w n * harmonicEigenval a ω n ^ k) * harmonicEigenval a ω n := by ring
          _ ≤ (w n * harmonicEigenval a ω n ^ k) * harmonicEigenval a ω 1 :=
              mul_le_mul_of_nonneg_left (hlam_le n hge1) hn_pos
          _ = harmonicEigenval a ω 1 * (w n * harmonicEigenval a ω n ^ k) := by ring
    have hratio : (harmonicEigenval a ω 1)⁻¹ ≤
        spectralCorrelator a ω w k / spectralCorrelator a ω w (k + 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hlam1_pos hk1]
      linarith
    have hlog := Real.log_le_log (inv_pos.mpr hlam1_pos) hratio
    have hlog1 : Real.log (harmonicEigenval a ω 1)⁻¹ = (3 / 2) * κ * a := by
      unfold harmonicEigenval
      rw [Real.log_inv, Real.log_exp]
      push_cast
      ring
    rw [hlog1] at hlog
    unfold effectiveMassGap
    have hmul := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr ha.le)
    have hid : (1 / a) * ((3 / 2) * κ * a) - κ / 2 = κ := by
      field_simp [ha.ne']
      ring
    linarith
  refine ⟨hbound_ge, ?_⟩
  let W : ℝ := ∑' n : ℕ, w n
  have hratio_tend : Tendsto (fun k : ℕ =>
      spectralCorrelator a ω w k / (w 1 * harmonicEigenval a ω 1 ^ k)) atTop (𝓝 1) := by
    have hge1 : ∀ k : ℕ, 1 ≤
        spectralCorrelator a ω w k / (w 1 * harmonicEigenval a ω 1 ^ k) := fun k => by
      have hden : 0 < w 1 * harmonicEigenval a ω 1 ^ k := mul_pos hw1 (pow_pos hlam1_pos k)
      rw [one_le_div hden]
      exact Summable.le_tsum (spectralCorrelator_summable ha hω hw_nn hw_sum k) 1 fun n _ =>
        mul_nonneg (hw_nn n) (pow_nonneg (harmonicEigenval_pos a ω n).le _)
    have hle1 : ∀ k : ℕ, spectralCorrelator a ω w k / (w 1 * harmonicEigenval a ω 1 ^ k) ≤
        1 + (W / w 1) * Real.exp (-κ * a) ^ k := fun k => by
      have hden : 0 < w 1 * harmonicEigenval a ω 1 ^ k := mul_pos hw1 (pow_pos hlam1_pos k)
      have htail : spectralCorrelator a ω w k - w 1 * harmonicEigenval a ω 1 ^ k ≤
          W * harmonicEigenval a ω 1 ^ k * Real.exp (-κ * a) ^ k := by
        let g : ℕ → ℝ := fun n => w n * harmonicEigenval a ω n ^ k
        have hg_sum := spectralCorrelator_summable ha hω hw_nn hw_sum k
        have hg_split := hg_sum.sum_add_tsum_nat_add 2
        have hsum2 : ∑ i ∈ Finset.range 2, g i = w 1 * harmonicEigenval a ω 1 ^ k := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp [g, hw0]
        unfold spectralCorrelator
        rw [← hg_split, hsum2, add_sub_cancel_left]
        have hr_eq : ∀ m : ℕ, g (m + 2) ≤
            (harmonicEigenval a ω 1 ^ k * Real.exp (-κ * a) ^ k) * w (m + 2) := fun m => by
          dsimp [g]
          have hlam_eq : harmonicEigenval a ω (m + 2) =
              harmonicEigenval a ω 1 * Real.exp (-((m : ℝ) + 1) * κ * a) := by
            unfold harmonicEigenval
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
          have hle_exp : harmonicEigenval a ω (m + 2) ≤
              harmonicEigenval a ω 1 * Real.exp (-κ * a) := by
            rw [hlam_eq]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hlam1_pos.le
            have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
            nlinarith [mul_pos hκ ha]
          have hpow := pow_le_pow_left₀ (harmonicEigenval_pos a ω (m + 2)).le hle_exp k
          rw [mul_pow] at hpow
          calc
            w (m + 2) * harmonicEigenval a ω (m + 2) ^ k
                ≤ w (m + 2) * (harmonicEigenval a ω 1 ^ k * Real.exp (-κ * a) ^ k) :=
                  mul_le_mul_of_nonneg_left hpow (hw_nn _)
            _ = (harmonicEigenval a ω 1 ^ k * Real.exp (-κ * a) ^ k) * w (m + 2) := by ring
        have hs_shift : Summable (fun m : ℕ => w (m + 2)) :=
          (summable_nat_add_iff 2).mpr hw_sum
        have hW_tail : (∑' m : ℕ, w (m + 2)) ≤ W := by
          have hsplitW := hw_sum.sum_add_tsum_nat_add 2
          have hnn : 0 ≤ ∑ i ∈ Finset.range 2, w i := Finset.sum_nonneg fun i _ => hw_nn i
          dsimp [W]
          linarith
        have h1 := Summable.tsum_le_tsum hr_eq ((summable_nat_add_iff 2).mpr hg_sum)
          (hs_shift.mul_left _)
        rw [tsum_mul_left] at h1
        have hc_nn : 0 ≤ harmonicEigenval a ω 1 ^ k * Real.exp (-κ * a) ^ k := by positivity
        calc
          (∑' m : ℕ, g (m + 2)) ≤
              (harmonicEigenval a ω 1 ^ k * Real.exp (-κ * a) ^ k) * ∑' m : ℕ, w (m + 2) := h1
          _ ≤ (harmonicEigenval a ω 1 ^ k * Real.exp (-κ * a) ^ k) * W :=
              mul_le_mul_of_nonneg_left hW_tail hc_nn
          _ = W * harmonicEigenval a ω 1 ^ k * Real.exp (-κ * a) ^ k := by ring
      rw [div_le_iff₀ hden]
      have hid : (1 + (W / w 1) * Real.exp (-κ * a) ^ k) * (w 1 * harmonicEigenval a ω 1 ^ k) =
          w 1 * harmonicEigenval a ω 1 ^ k +
            W * harmonicEigenval a ω 1 ^ k * Real.exp (-κ * a) ^ k := by
        field_simp [hw1.ne']
      linarith
    have hpow_tend : Tendsto (fun k : ℕ => 1 + (W / w 1) * Real.exp (-κ * a) ^ k) atTop
        (𝓝 1) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-κ * a)).le
        (Real.exp_lt_one_iff.mpr (show -κ * a < 0 by nlinarith [hκ, ha]))
      simpa using tendsto_const_nhds.add (h0.const_mul (W / w 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tend hge1 hle1
  have hratio_shift : Tendsto (fun k : ℕ =>
      spectralCorrelator a ω w (k + 1) / (w 1 * harmonicEigenval a ω 1 ^ (k + 1))) atTop (𝓝 1) :=
    hratio_tend.comp (tendsto_add_atTop_nat 1)
  have hdiv_tend : Tendsto (fun k : ℕ =>
      (spectralCorrelator a ω w k / (w 1 * harmonicEigenval a ω 1 ^ k)) /
        (spectralCorrelator a ω w (k + 1) / (w 1 * harmonicEigenval a ω 1 ^ (k + 1))) *
        (harmonicEigenval a ω 1)⁻¹) atTop (𝓝 ((1 / 1) * (harmonicEigenval a ω 1)⁻¹)) :=
    (hratio_tend.div hratio_shift one_ne_zero).mul_const _
  have hdiv_eq : (fun k : ℕ =>
      spectralCorrelator a ω w k / spectralCorrelator a ω w (k + 1)) =
      fun k => (spectralCorrelator a ω w k / (w 1 * harmonicEigenval a ω 1 ^ k)) /
        (spectralCorrelator a ω w (k + 1) / (w 1 * harmonicEigenval a ω 1 ^ (k + 1))) *
        (harmonicEigenval a ω 1)⁻¹ := by
    ext k
    have hk1 := (spectralCorrelator_pos ha hω hw_nn hw_sum hw1 (k + 1)).ne'
    have hden1 : w 1 * harmonicEigenval a ω 1 ^ k ≠ 0 := by positivity
    have hden2 : w 1 * harmonicEigenval a ω 1 ^ (k + 1) ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [hw1.ne', hlam1_pos.ne', hk1]
  have hlog_tend : Tendsto (fun k : ℕ =>
      Real.log (spectralCorrelator a ω w k / spectralCorrelator a ω w (k + 1))) atTop
      (𝓝 (Real.log (harmonicEigenval a ω 1)⁻¹)) := by
    simp_rw [congrFun hdiv_eq]
    have hlim : (1 / 1 : ℝ) * (harmonicEigenval a ω 1)⁻¹ = (harmonicEigenval a ω 1)⁻¹ := by ring
    rw [hlim] at hdiv_tend
    exact (Real.continuousAt_log (inv_pos.mpr hlam1_pos).ne').tendsto.comp hdiv_tend
  have hlog1 : Real.log (harmonicEigenval a ω 1)⁻¹ = (3 / 2) * κ * a := by
    unfold harmonicEigenval
    rw [Real.log_inv, Real.log_exp]
    push_cast
    ring
  rw [hlog1] at hlog_tend
  have hfinal := (hlog_tend.const_mul (1 / a)).sub (tendsto_const_nhds (x := κ / 2))
  have hlim_eq : (1 / a) * ((3 / 2) * κ * a) - κ / 2 = κ := by
    field_simp [ha.ne']
    ring
  rw [hlim_eq] at hfinal
  exact hfinal

/-- Combined Part I Feynman–Kac, thermal circle trace, and effective-mass monotonicity bundle. -/
theorem thm_harmonic_thermal_trace (k m : ℕ) {a ω β : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (hβ : 0 < β) (x y : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    harmonicIterKernel a ω k x y = partitionZ k a ω x y ∧
      ((harmonicTransferOp ha hω ^ (k + 1)) ψ) =ᵐ[volume]
        (fun u : ℝ => ∫ v : ℝ, (harmonicIterKernel a ω k u v : ℂ) * ψ v) ∧
      periodicPartitionZ m a ω = ∑' n : ℕ, harmonicEigenval a ω n ^ (m + 1) ∧
      Tendsto (fun M : ℕ => periodicPartitionZ M (β / ((M : ℝ) + 1)) ω) atTop
        (𝓝 ((2 * Real.sinh (ω * β / 2))⁻¹)) ∧
      (⟪ψ, (harmonicTransferOp ha hω ^ (k + 1)) ψ⟫_ℂ).re ^ 2 ≤
        (⟪ψ, (harmonicTransferOp ha hω ^ k) ψ⟫_ℂ).re *
          (⟪ψ, (harmonicTransferOp ha hω ^ (k + 2)) ψ⟫_ℂ).re :=
  ⟨harmonicIterKernel_eq_partitionZ k ha ω x y,
    harmonicTransferOp_pow_apply_ae ha hω k ψ,
    periodicPartitionZ_eq_tsum_eigenval m ha hω,
    tendsto_periodicPartitionZ hβ hω,
    harmonic_correlator_log_convex ha hω ψ k⟩

end

end BotgeAnalysisLean
