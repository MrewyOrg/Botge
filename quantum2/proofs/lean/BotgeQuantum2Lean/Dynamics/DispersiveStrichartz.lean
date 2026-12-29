/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Dynamics.FreeSchrodinger
public import BotgeQuantum2Lean.Dynamics.HLS1D
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Dispersive `L^{r'} → L^r` Estimates, 1D HLS, and Strichartz Estimates

Establishes the full dispersive package for the free Schrödinger group `U(t) = e^{i t Δ}`
on `L²(ℝⁿ)` (`n ≥ 1`):

* `freeSchrodinger_bilinear_disp_simple` and `freeSchrodinger_bilinear_disp`:
  Riesz–Thorin interpolation via Hadamard's three-line lemma
  (`Complex.norm_le_interp_of_mem_verticalClosedStrip₀₁'`) between Plancherel (`r = 2`) and
  `freeSchrodinger_disp_L1_Linf` (`r = ∞`), giving
  `‖⟨g, U(t) f⟩‖ ≤ (4 π |t|)^{-n(1/2 - 1/r)} ‖f‖_{r'} ‖g‖_{r'}`.
* `freeSchrodinger_disp_Lr`: strong `eLpNorm` dispersive bound
  `‖U(t) f‖_r ≤ (4 π |t|)^{-n(1/2 - 1/r)} ‖f‖_{r'}` for `f ∈ L²(ℝⁿ) ∩ L^{r'}(ℝⁿ)`.
* `hls_1d_symmetric`: symmetric 1D Hardy–Littlewood–Sobolev inequality (`0 < α < 1`,
  `q = 2 / α > 2`, `q' = q / (q - 1)`) via dyadic level-set bucketing.
* `strichartz_dual`, `strichartz_homogeneous`, `strichartz_inhomogeneous`: non-endpoint
  Strichartz estimates for Schrödinger-admissible pairs `2 < q`, `2 ≤ r`, `2/q + n/r = n/2`
  via the `T T^*` argument.
* `thm_free_schrodinger_strichartz`: Lecture 7 capstone (`thm:q2-free-schrodinger-strichartz`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real Complex.HadamardThreeLines

namespace BotgeQuantum2Lean.Dynamics

open BotgeQuantum2Lean.PhaseSpace

/-! ### Schrödinger admissibility and exponent helpers -/

section Admissible

/-- A pair `(q, r)` is non-endpoint Schrödinger-admissible in dimension `n` if
`2 < q`, `2 ≤ r`, and `2 / q + n / r = n / 2`. -/
def IsSchrodingerAdmissible (n : ℕ) (q r : ℝ) : Prop :=
  2 < q ∧ 2 ≤ r ∧ 2 / q + (n : ℝ) / r = (n : ℝ) / 2


lemma admissible_alpha {n : ℕ} {q r : ℝ} (h : IsSchrodingerAdmissible n q r) :
    (n : ℝ) * (1 / 2 - 1 / r) = 2 / q := by
  have h2 := h.2.2
  have hmul : (n : ℝ) * (1 / 2 - 1 / r) = (n : ℝ) / 2 - (n : ℝ) / r := by ring
  rw [hmul]; linarith

lemma admissible_alpha_pos {n : ℕ} {q r : ℝ} (h : IsSchrodingerAdmissible n q r) :
    0 < 2 / q := div_pos (by norm_num) (by linarith [h.1])

lemma admissible_alpha_lt_one {n : ℕ} {q r : ℝ} (h : IsSchrodingerAdmissible n q r) :
    2 / q < 1 := by
  rw [div_lt_one (by linarith [h.1])]; exact h.1

/-- Real-valued `L^p` norm `(∫ ‖f x‖^p)^{1/p}` for `f : α → ℂ`. -/
def lpNormR {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ) (f : α → ℂ) : ℝ :=
  (eLpNorm f (ENNReal.ofReal p) μ).toReal

/-- Helper: `L²` norm equals `lpNormR volume 2`. -/
private lemma lpNormR_two_eq_norm {n : ℕ} (f : L2 (Rn n)) :
    lpNormR volume 2 (f : Rn n → ℂ) = ‖f‖ := by
  unfold lpNormR
  rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num, Lp.norm_def]

/-- Helper: `eLpNorm` of a disjoint sum of indicators of measurable sets. -/
private lemma eLpNorm_indicator_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (A : ι → Set α)
    (hA_m : ∀ i ∈ s, MeasurableSet (A i))
    (hA_disj : Set.PairwiseDisjoint (s : Set ι) A)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => ∑ i ∈ s, (A i).indicator (fun _ => c i) x) (ENNReal.ofReal p) μ =
      (∑ i ∈ s, ENNReal.ofReal (‖c i‖ ^ p) * μ (A i)) ^ (1 / p) := by
  classical
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top
    (Finset.measurable_sum s fun i hi =>
      measurable_const.indicator (hA_m i hi)).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  have hpt : ∀ x : α,
      ‖∑ i ∈ s, (A i).indicator (fun _ => c i) x‖ₑ ^ p =
        ∑ i ∈ s, (A i).indicator (fun _ => ENNReal.ofReal (‖c i‖ ^ p)) x := fun x => by
    by_cases hx : ∃ i ∈ s, x ∈ A i
    · obtain ⟨i₀, hi₀, hx₀⟩ := hx
      have h1 : ∑ i ∈ s, (A i).indicator (fun _ => c i) x = c i₀ :=
        (Finset.sum_eq_single i₀
          (fun i hi hne => Set.indicator_of_notMem
            (fun hxi => (hA_disj hi₀ hi hne.symm).le_bot ⟨hx₀, hxi⟩) _)
          (fun h => absurd hi₀ h)).trans (Set.indicator_of_mem hx₀ _)
      have h2 : ∑ i ∈ s, (A i).indicator (fun _ => ENNReal.ofReal (‖c i‖ ^ p)) x =
          ENNReal.ofReal (‖c i₀‖ ^ p) :=
        (Finset.sum_eq_single i₀
          (fun i hi hne => Set.indicator_of_notMem
            (fun hxi => (hA_disj hi₀ hi hne.symm).le_bot ⟨hx₀, hxi⟩) _)
          (fun h => absurd hi₀ h)).trans (Set.indicator_of_mem hx₀ _)
      rw [h1, h2, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    · push Not at hx
      have h1 : ∑ i ∈ s, (A i).indicator (fun _ => c i) x = 0 :=
        Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hx i hi) _
      have h2 : ∑ i ∈ s, (A i).indicator (fun _ => ENNReal.ofReal (‖c i‖ ^ p)) x = 0 :=
        Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hx i hi) _
      rw [h1, h2, eNorm_zero, ENNReal.zero_rpow_of_pos hp]
  simp_rw [hpt]
  rw [lintegral_finsetSum s fun i hi => measurable_const.indicator (hA_m i hi)]
  exact Finset.sum_congr rfl fun i hi => by rw [lintegral_indicator (hA_m i hi), setLIntegral_const]

/-- Helper: `L²` membership of a disjoint finite sum of finite-measure indicators. -/
lemma memLp_two_indicator_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (A : ι → Set (Rn n))
    (hA_m : ∀ i ∈ s, MeasurableSet (A i))
    (hA_fin : ∀ i ∈ s, volume (A i) < ∞) :
    MemLp (fun x => ∑ i ∈ s, (A i).indicator (fun _ => c i) x) 2 volume :=
  memLp_finsetSum s fun i hi =>
    memLp_indicator_const 2 (hA_m i hi).nullMeasurableSet (c i) (Or.inr (hA_fin i hi).ne)

/-- Helper: `L^p` norm of a disjoint finite sum of finite-measure indicators (as a real). -/
private lemma lpNormR_indicator_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (A : ι → Set (Rn n))
    (hA_m : ∀ i ∈ s, MeasurableSet (A i))
    (hA_fin : ∀ i ∈ s, volume (A i) < ∞)
    (hA_disj : Set.PairwiseDisjoint (s : Set ι) A)
    {p : ℝ} (hp : 0 < p) :
    lpNormR volume p (fun x => ∑ i ∈ s, (A i).indicator (fun _ => c i) x) =
      (∑ i ∈ s, ‖c i‖ ^ p * (volume (A i)).toReal) ^ (1 / p) := by
  unfold lpNormR
  rw [eLpNorm_indicator_sum s c A hA_m hA_disj hp]
  have heq : ∑ i ∈ s, ENNReal.ofReal (‖c i‖ ^ p) * volume (A i) =
      ENNReal.ofReal (∑ i ∈ s, ‖c i‖ ^ p * (volume (A i)).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hA_fin i hi).ne]
  rw [heq, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)]

private lemma indicator_sum_eq_zero_of_lpNormR_eq_zero {n : ℕ} {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (A : ι → Set (Rn n))
    (hA_m : ∀ i ∈ s, MeasurableSet (A i))
    (hA_fin : ∀ i ∈ s, volume (A i) < ∞)
    (hA_disj : Set.PairwiseDisjoint (s : Set ι) A)
    {p : ℝ} (hp : 0 < p)
    (h0 : lpNormR volume p (fun x => ∑ i ∈ s, (A i).indicator (fun _ => c i) x) = 0) :
    (memLp_two_indicator_sum s c A hA_m hA_fin).toLp _ = 0 := by
  classical
  let s' : Finset ι := s.filter fun i => c i ≠ 0
  have hfeq : (fun x => ∑ i ∈ s, (A i).indicator (fun _ => c i) x) =
      fun x => ∑ i ∈ s', (A i).indicator (fun _ => c i) x := by
    funext x; refine (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni => ?_).symm
    have hc0 : c i = 0 := by simpa [s', hi] using hni
    simp [hc0]
  have hsum0 : ∑ i ∈ s', ‖c i‖ ^ p * (volume (A i)).toReal = 0 := by
    have hpow := lpNormR_indicator_sum s' c A
      (fun i hi => hA_m i (Finset.filter_subset _ s hi))
      (fun i hi => hA_fin i (Finset.filter_subset _ s hi))
      (hA_disj.subset (Finset.filter_subset _ s)) hp
    rw [← hfeq] at hpow
    by_contra hne
    have hpos : 0 < ∑ i ∈ s', ‖c i‖ ^ p * (volume (A i)).toReal :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos (1 / p)).ne' (hpow.symm.trans h0)
  have hnull : ∀ i ∈ s', volume (A i) = 0 := fun i hi => by
    have hti : ‖c i‖ ^ p * (volume (A i)).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp hsum0 i hi
    have hcpos : 0 < ‖c i‖ ^ p :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (Finset.mem_filter.mp hi).2) p
    exact (ENNReal.toReal_eq_zero_iff _).mp
      ((mul_eq_zero.mp hti).resolve_left hcpos.ne') |>.resolve_right
      (hA_fin i (Finset.filter_subset _ s hi)).ne
  have hnot_all : ∀ᵐ x ∂volume, ∀ i ∈ s', x ∉ A i :=
    (ae_all_iff.mpr fun i : {i // i ∈ s'} => by
      change ∀ᵐ x ∂volume, x ∉ A i.1
      rw [ae_iff]; push Not; exact hnull i.1 i.2).mono fun x hx i hi => hx ⟨i, hi⟩
  apply L2_ext_ae
  filter_upwards [(memLp_two_indicator_sum s c A hA_m hA_fin).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 volume, hnot_all] with x hx1 hx2 hnx
  rw [hx1, hx2, Pi.zero_apply, congrFun hfeq x]
  exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hnx i hi) _

end Admissible

/-! ### Riesz–Thorin `L^{r'} → L^r` dispersive estimate via Hadamard three-line lemma -/

section DispersiveLr

/-- Helper: a.e. pointwise evaluation of a finite linear combination of indicator `L²` vectors. -/
private lemma coeFn_sum_smul_ind {n : ℕ} {α : Type*} [DecidableEq α] (u0 : Finset α)
    (W : α → Set (Rn n)) (v : {a // a ∈ u0} → ℂ) (ind : {a // a ∈ u0} → L2 (Rn n))
    (hind : ∀ a, (ind a : Rn n → ℂ) =ᵐ[volume] (W a.1).indicator (fun _ => (1 : ℂ))) :
    ((∑ a : {a // a ∈ u0}, v a • ind a : L2 (Rn n)) : Rn n → ℂ) =ᵐ[volume]
      fun x => ∑ a ∈ u0, (W a).indicator (fun _ =>
        if h : a ∈ u0 then v ⟨a, h⟩ else 0) x := by
  have h1 : ∀ a : {a // a ∈ u0},
      ((v a • ind a : L2 (Rn n)) : Rn n → ℂ) =ᵐ[volume]
        fun x => (W a.1).indicator (fun _ => v a) x := fun a => by
    filter_upwards [Lp.coeFn_smul (v a) (ind a), hind a] with x hsm hi
    rw [hsm, Pi.smul_apply, smul_eq_mul, hi]
    by_cases hx : x ∈ W a.1 <;> simp [hx]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun a : {a // a ∈ u0} => v a • ind a),
    ae_all_iff.mpr h1] with x hs ha
  rw [hs, Finset.sum_apply, ← Finset.sum_attach u0 (fun a => (W a).indicator (fun _ =>
    if h : a ∈ u0 then v ⟨a, h⟩ else 0) x)]
  exact Finset.sum_congr rfl fun a _ => by simpa [a.2] using ha a

/-- **Bilinear Riesz–Thorin dispersive estimate** on finite-measure simple functions. -/
theorem freeSchrodinger_bilinear_disp_simple (n : ℕ) {t r : ℝ} (ht : t ≠ 0) (hr : 2 ≤ r)
    {ι κ : Type*}
    (s : Finset ι) (c : ι → ℂ) (A : ι → Set (Rn n))
    (hA_m : ∀ i ∈ s, MeasurableSet (A i))
    (hA_fin : ∀ i ∈ s, volume (A i) < ∞)
    (hA_disj : Set.PairwiseDisjoint (s : Set ι) A)
    (u : Finset κ) (d : κ → ℂ) (B : κ → Set (Rn n))
    (hB_m : ∀ j ∈ u, MeasurableSet (B j))
    (hB_fin : ∀ j ∈ u, volume (B j) < ∞)
    (hB_disj : Set.PairwiseDisjoint (u : Set κ) B) :
    ‖⟪(memLp_two_indicator_sum u d B hB_m hB_fin).toLp _,
      freeSchrodinger n t ((memLp_two_indicator_sum s c A hA_m hA_fin).toLp _)⟫_ℂ‖ ≤
      (4 * Real.pi * |t|) ^ (-(n : ℝ) * (1 / 2 - 1 / r)) *
        lpNormR volume (conjExpR r) (fun x => ∑ i ∈ s, (A i).indicator (fun _ => c i) x) *
        lpNormR volume (conjExpR r) (fun x => ∑ j ∈ u, (B j).indicator (fun _ => d j) x) := by
  classical
  set r' : ℝ := conjExpR r
  have hr'_pos : 0 < r' := conjExpR_pos (by linarith)
  set Nf : ℝ := lpNormR volume r' (fun x => ∑ i ∈ s, (A i).indicator (fun _ => c i) x)
  set Ng : ℝ := lpNormR volume r' (fun x => ∑ j ∈ u, (B j).indicator (fun _ => d j) x)
  by_cases hzero : Nf = 0 ∨ Ng = 0
  · rcases hzero with hNf0 | hNg0
    · rw [indicator_sum_eq_zero_of_lpNormR_eq_zero s c A hA_m hA_fin hA_disj hr'_pos hNf0,
        map_zero, inner_zero_right, norm_zero, hNf0]; simp
    · rw [indicator_sum_eq_zero_of_lpNormR_eq_zero u d B hB_m hB_fin hB_disj hr'_pos hNg0,
        inner_zero_left, norm_zero, hNg0]; simp
  push Not at hzero
  have hNf_pos : 0 < Nf := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hzero.1)
  have hNg_pos : 0 < Ng := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hzero.2)
  let s' : Finset ι := s.filter fun i => c i ≠ 0
  let u' : Finset κ := u.filter fun j => d j ≠ 0
  have hA_m' : ∀ i ∈ s', MeasurableSet (A i) := fun i hi => hA_m i (Finset.filter_subset _ s hi)
  have hA_fin' : ∀ i ∈ s', volume (A i) < ∞ := fun i hi => hA_fin i (Finset.filter_subset _ s hi)
  have hA_disj' : Set.PairwiseDisjoint (s' : Set ι) A := hA_disj.subset (Finset.filter_subset _ s)
  have hB_m' : ∀ j ∈ u', MeasurableSet (B j) := fun j hj => hB_m j (Finset.filter_subset _ u hj)
  have hB_fin' : ∀ j ∈ u', volume (B j) < ∞ := fun j hj => hB_fin j (Finset.filter_subset _ u hj)
  have hB_disj' : Set.PairwiseDisjoint (u' : Set κ) B := hB_disj.subset (Finset.filter_subset _ u)
  have hsumA : ∑ i ∈ s', (‖c i‖ / Nf) ^ r' * (volume (A i)).toReal = 1 := by
    have hpow := lpNormR_indicator_sum s' c A hA_m' hA_fin' hA_disj' hr'_pos
    have hfeq : (fun x => ∑ i ∈ s, (A i).indicator (fun _ => c i) x) =
        fun x => ∑ i ∈ s', (A i).indicator (fun _ => c i) x := by
      funext x; refine (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni => ?_).symm
      have hc0 : c i = 0 := by simpa [s', hi] using hni
      simp [hc0]
    rw [← hfeq] at hpow
    have htot : ∑ i ∈ s', ‖c i‖ ^ r' * (volume (A i)).toReal = Nf ^ r' := by
      dsimp only [Nf]
      rw [hpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
        one_div_mul_cancel hr'_pos.ne', Real.rpow_one]
    calc _ = (∑ i ∈ s', ‖c i‖ ^ r' * (volume (A i)).toReal) / Nf ^ r' := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.div_rpow (norm_nonneg _) hNf_pos.le]; ring
      _ = 1 := by rw [htot, div_self (Real.rpow_pos_of_pos hNf_pos r').ne']
  have hsumB : ∑ j ∈ u', (‖d j‖ / Ng) ^ r' * (volume (B j)).toReal = 1 := by
    have hpow := lpNormR_indicator_sum u' d B hB_m' hB_fin' hB_disj' hr'_pos
    have hgeq : (fun x => ∑ j ∈ u, (B j).indicator (fun _ => d j) x) =
        fun x => ∑ j ∈ u', (B j).indicator (fun _ => d j) x := by
      funext x; refine (Finset.sum_subset (Finset.filter_subset _ u) fun j hj hnj => ?_).symm
      have hd0 : d j = 0 := by simpa [u', hj] using hnj
      simp [hd0]
    rw [← hgeq] at hpow
    have htot : ∑ j ∈ u', ‖d j‖ ^ r' * (volume (B j)).toReal = Ng ^ r' := by
      dsimp only [Ng]
      rw [hpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
        one_div_mul_cancel hr'_pos.ne', Real.rpow_one]
    calc _ = (∑ j ∈ u', ‖d j‖ ^ r' * (volume (B j)).toReal) / Ng ^ r' := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.div_rpow (norm_nonneg _) hNg_pos.le]; ring
      _ = 1 := by rw [htot, div_self (Real.rpow_pos_of_pos hNg_pos r').ne']
  set θ : ℝ := 1 - 2 / r
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]; linarith [(div_le_one (by linarith : 0 < r)).mpr hr]
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < r)]
  have hinv_r : 1 / r + 1 / r' = 1 := inv_add_inv_conjExpR (by linarith)
  let pz (z : ℂ) : ℂ := (1 - z) / 2 + z
  have hpz_re : ∀ z : ℂ, (pz z).re = (1 - z.re) / 2 + z.re := fun z => by
    dsimp only [pz]; simp [div_ofNat_re]
  let cα (i : ι) (z : ℂ) : ℂ :=
    Complex.exp (((r' * Real.log (‖c i‖ / Nf) : ℝ) : ℂ) * pz z) * (c i / (‖c i‖ : ℂ))
  let dβ (j : κ) (z : ℂ) : ℂ :=
    Complex.exp (((r' * Real.log (‖d j‖ / Ng) : ℝ) : ℂ) * pz z) * (star (d j) / (‖d j‖ : ℂ))
  have hcα_norm : ∀ i ∈ s', ∀ z : ℂ,
      ‖cα i z‖ = (‖c i‖ / Nf) ^ (r' * (pz z).re) := fun i hi z => by
    have hpos : 0 < ‖c i‖ / Nf := div_pos (norm_pos_iff.mpr (Finset.mem_filter.mp hi).2) hNf_pos
    dsimp only [cα]
    rw [norm_mul, Complex.norm_exp, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (Finset.mem_filter.mp hi).2), mul_one,
      Real.rpow_def_of_pos hpos]
    congr 1; simp [mul_re]; ring
  have hdβ_norm : ∀ j ∈ u', ∀ z : ℂ,
      ‖dβ j z‖ = (‖d j‖ / Ng) ^ (r' * (pz z).re) := fun j hj z => by
    have hpos : 0 < ‖d j‖ / Ng := div_pos (norm_pos_iff.mpr (Finset.mem_filter.mp hj).2) hNg_pos
    dsimp only [dβ]
    rw [norm_mul, Complex.norm_exp, norm_div, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (Finset.mem_filter.mp hj).2), mul_one,
      Real.rpow_def_of_pos hpos]
    congr 1; simp [mul_re]; ring
  let indA (i : {i // i ∈ s'}) : L2 (Rn n) :=
    (memLp_indicator_const 2 (hA_m' i.1 i.2).nullMeasurableSet (1 : ℂ)
      (Or.inr (hA_fin' i.1 i.2).ne)).toLp _
  let indB (j : {j // j ∈ u'}) : L2 (Rn n) :=
    (memLp_indicator_const 2 (hB_m' j.1 j.2).nullMeasurableSet (1 : ℂ)
      (Or.inr (hB_fin' j.1 j.2).ne)).toLp _
  let F (z : ℂ) : ℂ :=
    ∑ i : {i // i ∈ s'}, ∑ j : {j // j ∈ u'},
      dβ j.1 z * cα i.1 z * ⟪indB j, freeSchrodinger n t (indA i)⟫_ℂ
  have hF_repr : ∀ z : ℂ,
      let fz : L2 (Rn n) := ∑ i : {i // i ∈ s'}, cα i.1 z • indA i
      let gz : L2 (Rn n) := ∑ j : {j // j ∈ u'}, star (dβ j.1 z) • indB j
      F z = ⟪gz, freeSchrodinger n t fz⟫_ℂ := fun z => by
    dsimp only [F]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_right, inner_smul_left, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hF_diff : Differentiable ℂ F := by
    have hterm : ∀ (i : {i // i ∈ s'}) (j : {j // j ∈ u'}),
        Differentiable ℂ
          (fun z => dβ j.1 z * cα i.1 z * ⟪indB j, freeSchrodinger n t (indA i)⟫_ℂ) :=
      fun i j => by
        have hp_d : Differentiable ℂ pz := by
          dsimp only [pz]; fun_prop
        have hc_d : Differentiable ℂ (cα i.1) :=
          ((hp_d.const_mul _).cexp).mul_const _
        have hd_d : Differentiable ℂ (dβ j.1) :=
          ((hp_d.const_mul _).cexp).mul_const _
        exact (hd_d.mul hc_d).mul_const _
    change Differentiable ℂ fun z => ∑ i : {i // i ∈ s'}, ∑ j : {j // j ∈ u'},
      dβ j.1 z * cα i.1 z * ⟪indB j, freeSchrodinger n t (indA i)⟫_ℂ
    refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => hterm i j
  have hF_bdd : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    let M : ℝ := ∑ i : {i // i ∈ s'}, ∑ j : {j // j ∈ u'},
      max 1 ((‖d j.1‖ / Ng) ^ r') * max 1 ((‖c i.1‖ / Nf) ^ r') *
        ‖⟪indB j, freeSchrodinger n t (indA i)⟫_ℂ‖
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [Function.comp_apply, F]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_mul, norm_mul, hcα_norm i.1 i.2 z, hdβ_norm j.1 j.2 z]
    have hp_nn : 0 ≤ (pz z).re := by rw [hpz_re]; linarith [hz.1, hz.2]
    have hp_le1 : (pz z).re ≤ 1 := by rw [hpz_re]; linarith [hz.1, hz.2]
    have hbd_rpow : ∀ {x : ℝ}, 0 < x → x ^ (r' * (pz z).re) ≤ max 1 (x ^ r') := fun {x} hx => by
      rcases le_or_gt x 1 with hx1 | hx1
      · exact (Real.rpow_le_one hx.le hx1 (by positivity)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by nlinarith)).trans (le_max_right _ _)
    have hc_bd := hbd_rpow (div_pos (norm_pos_iff.mpr (Finset.mem_filter.mp i.2).2) hNf_pos)
    have hd_bd := hbd_rpow (div_pos (norm_pos_iff.mpr (Finset.mem_filter.mp j.2).2) hNg_pos)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hd_bd hc_bd (by positivity) (by positivity)) (norm_nonneg _)
  have hindA_ae : ∀ i : {i // i ∈ s'},
      (indA i : Rn n → ℂ) =ᵐ[volume] (A i.1).indicator (fun _ => (1 : ℂ)) := fun i =>
    (memLp_indicator_const 2 (hA_m' i.1 i.2).nullMeasurableSet (1 : ℂ)
      (Or.inr (hA_fin' i.1 i.2).ne)).coeFn_toLp
  have hindB_ae : ∀ j : {j // j ∈ u'},
      (indB j : Rn n → ℂ) =ᵐ[volume] (B j.1).indicator (fun _ => (1 : ℂ)) := fun j =>
    (memLp_indicator_const 2 (hB_m' j.1 j.2).nullMeasurableSet (1 : ℂ)
      (Or.inr (hB_fin' j.1 j.2).ne)).coeFn_toLp
  have hF_0 : ∀ z ∈ re ⁻¹' {0}, ‖F z‖ ≤ 1 := fun z hz => by
    have hre0 : z.re = 0 := hz
    have hp_half : (pz z).re = 1 / 2 := by rw [hpz_re, hre0]; ring
    rw [hF_repr z]
    set fz : L2 (Rn n) := ∑ i : {i // i ∈ s'}, cα i.1 z • indA i
    set gz : L2 (Rn n) := ∑ j : {j // j ∈ u'}, star (dβ j.1 z) • indB j
    have hfz_ae : (fz : Rn n → ℂ) =ᵐ[volume]
        fun x => ∑ i ∈ s', (A i).indicator (fun _ => cα i z) x :=
      (coeFn_sum_smul_ind s' A (fun i => cα i.1 z) indA hindA_ae).trans
        (Eventually.of_forall fun x =>
          Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceDIte])
    have hgz_ae : (gz : Rn n → ℂ) =ᵐ[volume]
        fun x => ∑ j ∈ u', (B j).indicator (fun _ => star (dβ j z)) x :=
      (coeFn_sum_smul_ind u' B (fun j => star (dβ j.1 z)) indB hindB_ae).trans
        (Eventually.of_forall fun x =>
          Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceDIte])
    have hfz_norm : ‖fz‖ = 1 := by
      have hsq : ‖fz‖ ^ 2 = 1 := by
        rw [← lpNormR_two_eq_norm, show lpNormR volume 2 fz =
            lpNormR volume 2 (fun x => ∑ i ∈ s', (A i).indicator (fun _ => cα i z) x) by
          unfold lpNormR; rw [eLpNorm_congr_ae hfz_ae]]
        rw [lpNormR_indicator_sum s' (fun i => cα i z) A hA_m' hA_fin' hA_disj' (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
          show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
        calc _ = ∑ i ∈ s', (‖c i‖ / Nf) ^ r' * (volume (A i)).toReal :=
              Finset.sum_congr rfl fun i hi => by
                rw [hcα_norm i hi z, hp_half, ← Real.rpow_mul (by positivity)]
                congr 2; ring
          _ = 1 := hsumA
      nlinarith [norm_nonneg fz]
    have hgz_norm : ‖gz‖ = 1 := by
      have hsq : ‖gz‖ ^ 2 = 1 := by
        rw [← lpNormR_two_eq_norm, show lpNormR volume 2 gz =
            lpNormR volume 2 (fun x => ∑ j ∈ u', (B j).indicator (fun _ => star (dβ j z)) x) by
          unfold lpNormR; rw [eLpNorm_congr_ae hgz_ae]]
        rw [lpNormR_indicator_sum u' (fun j => star (dβ j z)) B hB_m' hB_fin' hB_disj'
            (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
          show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
        calc _ = ∑ j ∈ u', (‖d j‖ / Ng) ^ r' * (volume (B j)).toReal :=
              Finset.sum_congr rfl fun j hj => by
                rw [norm_star, hdβ_norm j hj z, hp_half, ← Real.rpow_mul (by positivity)]
                congr 2; ring
          _ = 1 := hsumB
      nlinarith [norm_nonneg gz]
    calc ‖⟪gz, freeSchrodinger n t fz⟫_ℂ‖
        ≤ ‖gz‖ * ‖freeSchrodinger n t fz‖ := norm_inner_le_norm _ _
      _ = ‖gz‖ * ‖fz‖ := by rw [(freeSchrodinger n t).norm_map]
      _ = 1 := by rw [hgz_norm, hfz_norm, mul_one]
  have hF_1 : ∀ z ∈ re ⁻¹' {1}, ‖F z‖ ≤ (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) := fun z hz => by
    have hre1 : z.re = 1 := hz
    have hp_one : (pz z).re = 1 := by rw [hpz_re, hre1]; ring
    rw [hF_repr z]
    set fz : L2 (Rn n) := ∑ i : {i // i ∈ s'}, cα i.1 z • indA i
    set gz : L2 (Rn n) := ∑ j : {j // j ∈ u'}, star (dβ j.1 z) • indB j
    have hfz_ae : (fz : Rn n → ℂ) =ᵐ[volume]
        fun x => ∑ i ∈ s', (A i).indicator (fun _ => cα i z) x :=
      (coeFn_sum_smul_ind s' A (fun i => cα i.1 z) indA hindA_ae).trans
        (Eventually.of_forall fun x =>
          Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceDIte])
    have hgz_ae : (gz : Rn n → ℂ) =ᵐ[volume]
        fun x => ∑ j ∈ u', (B j).indicator (fun _ => star (dβ j z)) x :=
      (coeFn_sum_smul_ind u' B (fun j => star (dβ j.1 z)) indB hindB_ae).trans
        (Eventually.of_forall fun x =>
          Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceDIte])
    have hfz_L1 : Integrable (fz : Rn n → ℂ) volume :=
      (integrable_finsetSum s' fun i hi =>
        (integrableOn_const (hs := (hA_fin' i hi).ne)).integrable_indicator
          (hA_m' i hi)).congr hfz_ae.symm
    have hgz_L1 : Integrable (gz : Rn n → ℂ) volume :=
      (integrable_finsetSum u' fun j hj =>
        (integrableOn_const (hs := (hB_fin' j hj).ne)).integrable_indicator
          (hB_m' j hj)).congr hgz_ae.symm
    have hfz_n1 : ∫ x : Rn n, ‖fz x‖ = 1 := by
      have h := lpNormR_indicator_sum s' (fun i => cα i z) A hA_m' hA_fin' hA_disj' zero_lt_one
      have heq1 : ∫ x : Rn n, ‖fz x‖ =
          lpNormR volume 1 (fun x => ∑ i ∈ s', (A i).indicator (fun _ => cα i z) x) := by
        unfold lpNormR
        rw [← eLpNorm_congr_ae hfz_ae, ENNReal.ofReal_one,
          eLpNorm_one_eq_lintegral_eNorm hfz_L1.aestronglyMeasurable,
          ← integral_norm_eq_lintegral_eNorm hfz_L1.aestronglyMeasurable]
      rw [heq1, h, one_div_one, Real.rpow_one]
      calc _ = ∑ i ∈ s', (‖c i‖ / Nf) ^ r' * (volume (A i)).toReal :=
            Finset.sum_congr rfl fun i hi => by rw [Real.rpow_one, hcα_norm i hi z, hp_one, mul_one]
        _ = 1 := hsumA
    have hgz_n1 : ∫ x : Rn n, ‖gz x‖ = 1 := by
      have h := lpNormR_indicator_sum u' (fun j => star (dβ j z)) B hB_m' hB_fin' hB_disj'
        zero_lt_one
      have heq1 : ∫ x : Rn n, ‖gz x‖ =
          lpNormR volume 1 (fun x => ∑ j ∈ u', (B j).indicator (fun _ => star (dβ j z)) x) := by
        unfold lpNormR
        rw [← eLpNorm_congr_ae hgz_ae, ENNReal.ofReal_one,
          eLpNorm_one_eq_lintegral_eNorm hgz_L1.aestronglyMeasurable,
          ← integral_norm_eq_lintegral_eNorm hgz_L1.aestronglyMeasurable]
      rw [heq1, h, one_div_one, Real.rpow_one]
      calc _ = ∑ j ∈ u', (‖d j‖ / Ng) ^ r' * (volume (B j)).toReal :=
            Finset.sum_congr rfl fun j hj => by
              rw [Real.rpow_one, norm_star, hdβ_norm j hj z, hp_one, mul_one]
        _ = 1 := hsumB
    have hpt := freeSchrodinger_disp_L1_Linf n ht fz hfz_L1
    rw [hfz_n1, mul_one] at hpt
    rw [L2_inner_eq_integral_mul]
    calc ‖∫ x : Rn n, star (gz x) * freeSchrodinger n t fz x‖
        ≤ ∫ x : Rn n, ‖star (gz x) * freeSchrodinger n t fz x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : Rn n, (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ‖gz x‖ := by
          refine integral_mono_ae ((Lp.memLp gz).star.integrable_mul (Lp.memLp _)).norm
            (hgz_L1.norm.const_mul _) (hpt.mono fun x hx => ?_)
          dsimp only
          rw [norm_mul, norm_star, mul_comm]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ x : Rn n, ‖gz x‖ := integral_const_mul _ _
      _ = (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) := by rw [hgz_n1, mul_one]
  -- Apply Hadamard three-line lemma at `z = θ ∈ [0, 1]`.
  have hhad := norm_le_interp_of_mem_verticalClosedStrip₀₁' F
    (z := (θ : ℂ)) ⟨by simp [hθ_nn], by simp [hθ_le1]⟩ hF_diff.diffContOnCl hF_bdd hF_0 hF_1
  simp only [Complex.ofReal_re, Real.one_rpow, one_mul] at hhad
  have hexp_eq : ((4 * Real.pi * |t|) ^ (-(n : ℝ) / 2)) ^ θ =
      (4 * Real.pi * |t|) ^ (-(n : ℝ) * (1 / 2 - 1 / r)) := by
    rw [← Real.rpow_mul (by positivity : 0 ≤ 4 * Real.pi * |t|)]
    congr 1; dsimp only [θ]; ring
  rw [hexp_eq] at hhad
  -- Identify `F θ = ⟪gL2, U(t) fL2⟫ / (Nf * Ng)`.
  have hθ_p : r' * (pz (θ : ℂ)).re = 1 := by
    rw [hpz_re, Complex.ofReal_re]
    have h1 : (1 - θ) / 2 + θ = 1 - 1 / r := by dsimp only [θ]; ring
    rw [h1, show 1 - 1 / r = 1 / r' by linarith]
    field_simp [hr'_pos.ne']
  have hFθ_val : F (θ : ℂ) =
      ((Nf * Ng : ℝ) : ℂ)⁻¹ *
        ⟪(memLp_two_indicator_sum u d B hB_m hB_fin).toLp _,
          freeSchrodinger n t ((memLp_two_indicator_sum s c A hA_m hA_fin).toLp _)⟫_ℂ := by
    rw [hF_repr (θ : ℂ)]
    have hc_val : ∀ i ∈ s', cα i (θ : ℂ) = ((Nf : ℝ) : ℂ)⁻¹ * c i := fun i hi => by
      have hpos : 0 < ‖c i‖ / Nf := div_pos (norm_pos_iff.mpr (Finset.mem_filter.mp hi).2) hNf_pos
      dsimp only [cα, pz]
      rw [show (1 - (θ : ℂ)) / 2 + (θ : ℂ) = (((1 - θ) / 2 + θ : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_mul,
        show r' * Real.log (‖c i‖ / Nf) * ((1 - θ) / 2 + θ) = Real.log (‖c i‖ / Nf) by
          have := hθ_p; rw [hpz_re, Complex.ofReal_re] at this
          rw [show r' * Real.log (‖c i‖ / Nf) * ((1 - θ) / 2 + θ) =
            r' * ((1 - θ) / 2 + θ) * Real.log (‖c i‖ / Nf) by ring, this, one_mul],
        ← Complex.ofReal_exp, Real.exp_log hpos]
      have hc_ne : ((‖c i‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Finset.mem_filter.mp hi).2)
      push_cast; field_simp [hc_ne, Complex.ofReal_ne_zero.mpr hNf_pos.ne']
    have hd_val : ∀ j ∈ u', star (dβ j (θ : ℂ)) = ((Ng : ℝ) : ℂ)⁻¹ * d j := fun j hj => by
      have hpos : 0 < ‖d j‖ / Ng := div_pos (norm_pos_iff.mpr (Finset.mem_filter.mp hj).2) hNg_pos
      dsimp only [dβ, pz]
      rw [show (1 - (θ : ℂ)) / 2 + (θ : ℂ) = (((1 - θ) / 2 + θ : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_mul,
        show r' * Real.log (‖d j‖ / Ng) * ((1 - θ) / 2 + θ) = Real.log (‖d j‖ / Ng) by
          have := hθ_p; rw [hpz_re, Complex.ofReal_re] at this
          rw [show r' * Real.log (‖d j‖ / Ng) * ((1 - θ) / 2 + θ) =
            r' * ((1 - θ) / 2 + θ) * Real.log (‖d j‖ / Ng) by ring, this, one_mul],
        ← Complex.ofReal_exp, Real.exp_log hpos, star_mul, star_div₀, star_star,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
      have hd_ne : ((‖d j‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Finset.mem_filter.mp hj).2)
      push_cast; field_simp [hd_ne, Complex.ofReal_ne_zero.mpr hNg_pos.ne']
    have hfz_eq : (∑ i : {i // i ∈ s'}, cα i.1 (θ : ℂ) • indA i) =
        ((Nf : ℝ) : ℂ)⁻¹ • (memLp_two_indicator_sum s c A hA_m hA_fin).toLp _ := by
      apply L2_ext_ae
      filter_upwards [coeFn_sum_smul_ind s' A (fun i => cα i.1 (θ : ℂ)) indA hindA_ae,
        Lp.coeFn_smul ((Nf : ℝ) : ℂ)⁻¹ ((memLp_two_indicator_sum s c A hA_m hA_fin).toLp _),
        (memLp_two_indicator_sum s c A hA_m hA_fin).coeFn_toLp] with x ha hsm hf
      rw [ha, hsm, Pi.smul_apply, smul_eq_mul, hf]
      have hfeq : ∑ i ∈ s, (A i).indicator (fun _ => c i) x =
          ∑ i ∈ s', (A i).indicator (fun _ => c i) x := by
        refine (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni => ?_).symm
        have hc0 : c i = 0 := by simpa [s', hi] using hni
        simp [hc0]
      rw [hfeq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hi, ↓reduceDIte, hc_val i hi]
      by_cases hx : x ∈ A i <;> simp [hx]
    have hgz_eq : (∑ j : {j // j ∈ u'}, star (dβ j.1 (θ : ℂ)) • indB j) =
        ((Ng : ℝ) : ℂ)⁻¹ • (memLp_two_indicator_sum u d B hB_m hB_fin).toLp _ := by
      apply L2_ext_ae
      filter_upwards [coeFn_sum_smul_ind u' B (fun j => star (dβ j.1 (θ : ℂ))) indB hindB_ae,
        Lp.coeFn_smul ((Ng : ℝ) : ℂ)⁻¹ ((memLp_two_indicator_sum u d B hB_m hB_fin).toLp _),
        (memLp_two_indicator_sum u d B hB_m hB_fin).coeFn_toLp] with x ha hsm hg
      rw [ha, hsm, Pi.smul_apply, smul_eq_mul, hg]
      have hgeq : ∑ j ∈ u, (B j).indicator (fun _ => d j) x =
          ∑ j ∈ u', (B j).indicator (fun _ => d j) x := by
        refine (Finset.sum_subset (Finset.filter_subset _ u) fun j hj hnj => ?_).symm
        have hd0 : d j = 0 := by simpa [u', hj] using hnj
        simp [hd0]
      rw [hgeq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [hj, ↓reduceDIte, hd_val j hj]
      by_cases hx : x ∈ B j <;> simp [hx]
    rw [hfz_eq, hgz_eq, map_smul, inner_smul_right, inner_smul_left, map_inv₀, Complex.conj_ofReal]
    push_cast; ring
  rw [hFθ_val, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos hNf_pos hNg_pos).le] at hhad
  have hmul := mul_le_mul_of_nonneg_left hhad (mul_pos hNf_pos hNg_pos).le
  have hcancel : (Nf * Ng) * ((Nf * Ng)⁻¹ *
      ‖⟪(memLp_two_indicator_sum u d B hB_m hB_fin).toLp _,
        freeSchrodinger n t ((memLp_two_indicator_sum s c A hA_m hA_fin).toLp _)⟫_ℂ‖) =
      ‖⟪(memLp_two_indicator_sum u d B hB_m hB_fin).toLp _,
        freeSchrodinger n t ((memLp_two_indicator_sum s c A hA_m hA_fin).toLp _)⟫_ℂ‖ := by
    field_simp [hNf_pos.ne', hNg_pos.ne']
  rw [hcancel] at hmul
  linarith [hmul]

/-- Helper: 2D dyadic grid quantization of `ℂ` with step `2^{-k}`. -/
private def gridQuant (k : ℕ) (w : ℂ) : ℂ :=
  ((⌊w.re * (2 : ℝ) ^ k⌋ / (2 : ℝ) ^ k : ℝ) : ℂ) +
    Complex.I * ((⌊w.im * (2 : ℝ) ^ k⌋ / (2 : ℝ) ^ k : ℝ) : ℂ)

private lemma norm_sub_gridQuant_le (k : ℕ) (w : ℂ) :
    ‖w - gridQuant k w‖ ≤ 2 / (2 : ℝ) ^ k := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfl : ∀ a : ℝ, |a - (⌊a * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k| ≤ 1 / (2 : ℝ) ^ k := fun a => by
    have h1 := Int.floor_le (a * (2 : ℝ) ^ k)
    have h2 := Int.lt_floor_add_one (a * (2 : ℝ) ^ k)
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : (⌊a * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k - 1 / (2 : ℝ) ^ k ≤ a := by
        rw [← sub_div, div_le_iff₀ hp]; linarith
      linarith
    · have : a ≤ (⌊a * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := by
        rw [← add_div, le_div_iff₀ hp]; linarith
      linarith
  have hsub_re : (w - gridQuant k w).re = w.re - ⌊w.re * (2 : ℝ) ^ k⌋ / (2 : ℝ) ^ k := by
    simp only [gridQuant, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero]
  have hsub_im : (w - gridQuant k w).im = w.im - ⌊w.im * (2 : ℝ) ^ k⌋ / (2 : ℝ) ^ k := by
    simp only [gridQuant, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]
  calc ‖w - gridQuant k w‖
      ≤ |(w - gridQuant k w).re| + |(w - gridQuant k w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |w.re - ⌊w.re * (2 : ℝ) ^ k⌋ / (2 : ℝ) ^ k| +
          |w.im - ⌊w.im * (2 : ℝ) ^ k⌋ / (2 : ℝ) ^ k| := by rw [hsub_re, hsub_im]
    _ ≤ 1 / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := add_le_add (hfl w.re) (hfl w.im)
    _ = 2 / (2 : ℝ) ^ k := by ring

/-- Simultaneous `L² ∩ L^p` approximation of any `f ∈ L²(ℝⁿ) ∩ L^p(ℝⁿ)` (`1 ≤ p ≤ 2`)
by disjoint finite sums of finite-measure indicators. -/
private lemma exists_simple_approx_L2_Lp (n : ℕ) {p : ℝ} (hp1 : 1 ≤ p)
    (f : L2 (Rn n)) (hfp : MemLp (f : Rn n → ℂ) (ENNReal.ofReal p) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (A : ℤ × ℤ → Set (Rn n))
      (hA_m : ∀ i ∈ s, MeasurableSet (A i))
      (hA_fin : ∀ i ∈ s, volume (A i) < ∞)
      (_ : Set.PairwiseDisjoint (s : Set (ℤ × ℤ)) A),
      ‖(memLp_two_indicator_sum s c A hA_m hA_fin).toLp _ - f‖ < ε ∧
      lpNormR volume p (fun x => ∑ i ∈ s, (A i).indicator (fun _ => c i) x) ≤
        lpNormR volume p f + ε := by
  have hp_pos : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  -- Step 1: truncate `f` to `EM M = {x | ‖x‖ ≤ M ∧ ‖f0 x‖ ≤ M}`.
  let f0 : Rn n → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf0_m : Measurable f0 := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf0_ae : (f : Rn n → ℂ) =ᵐ[volume] f0 := (Lp.aestronglyMeasurable f).ae_eq_mk
  let EM (M : ℕ) : Set (Rn n) := {x | ‖x‖ ≤ (M : ℝ) ∧ ‖f0 x‖ ≤ (M : ℝ)}
  have hEM_m : ∀ M, MeasurableSet (EM M) := fun M =>
    (isClosed_le continuous_norm continuous_const).measurableSet.inter
      (measurableSet_le hf0_m.norm measurable_const)
  have hEM_fin : ∀ M, volume (EM M) < ∞ := fun M =>
    lt_of_le_of_lt (measure_mono fun _ hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1)
      (ProperSpace.isCompact_closedBall (0 : Rn n) (M : ℝ)).measure_lt_top
  let fM (M : ℕ) (x : Rn n) : ℂ := (EM M).indicator f0 x
  have hfM_mem : ∀ M, MemLp (fM M) 2 volume := fun M =>
    ((Lp.memLp f).ae_eq hf0_ae).indicator (hEM_m M).nullMeasurableSet
  have hfM_L2 : Tendsto (fun M => ‖(hfM_mem M).toLp _ - f‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun M => ∫ x : Rn n, ‖fM M x - f0 x‖ ^ 2) atTop (𝓝 0) := by
      refine (tendsto_integral_of_dominated_convergence (fun x => ‖f0 x‖ ^ 2)
        (F := fun M x => ‖fM M x - f0 x‖ ^ 2) (f := fun _ => (0 : ℝ))
        (fun M => ((hf0_m.indicator (hEM_m M)).sub hf0_m).norm.pow_const 2 |>.aestronglyMeasurable)
        (((Lp.memLp f).ae_eq hf0_ae).integrable_norm_pow (by norm_num))
        (fun M => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : x ∈ EM M <;> simp [fM, hx])
        (Eventually.of_forall fun x => by
          obtain ⟨M0, hM0⟩ := exists_nat_ge (max ‖x‖ ‖f0 x‖)
          exact tendsto_atTop_of_eventually_const (i₀ := M0) fun M hM => by
            have hx : x ∈ EM M := ⟨(le_max_left _ _).trans (hM0.trans (by exact_mod_cast hM)),
              (le_max_right _ _).trans (hM0.trans (by exact_mod_cast hM))⟩
            simp [fM, hx])).trans_eq (by simp)
    have hsqrt : Tendsto (fun M => √(∫ x : Rn n, ‖fM M x - f0 x‖ ^ 2)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at h
      exact h
    refine hsqrt.congr' (Eventually.of_forall fun M => ?_)
    have heq : ‖(hfM_mem M).toLp _ - f‖ ^ 2 = ∫ x : Rn n, ‖fM M x - f0 x‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub _ f, (hfM_mem M).coeFn_toLp, hf0_ae] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [← heq, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨M, hM_L2⟩ := Metric.tendsto_atTop.mp hfM_L2 (ε / 2) (half_pos hε)
  have hM_bd : ‖(hfM_mem M).toLp _ - f‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hM_L2 M le_rfl
  have hfM_Lp : lpNormR volume p (fM M) ≤ lpNormR volume p f := by
    unfold lpNormR
    refine ENNReal.toReal_mono hfp.eLpNorm_lt_top.ne ?_
    rw [eLpNorm_congr_ae hf0_ae]
    exact eLpNorm_mono (hf0_m.indicator (hEM_m M)).aestronglyMeasurable
      fun x => by by_cases hx : x ∈ EM M <;> simp [fM, hx]
  -- Step 2: quantize `fM M` on a finite 2D grid of mesh `2^{-k}`.
  have hV_nn : 0 ≤ (volume (EM M)).toReal := ENNReal.toReal_nonneg
  have hδ_pos : 0 < ε / (2 * (max 1 ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) +
      max 1 ((volume (EM M)).toReal ^ (1 / p)))) := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hδ_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hmesh : 2 / (2 : ℝ) ^ k < ε / (2 * (max 1 ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) +
      max 1 ((volume (EM M)).toReal ^ (1 / p)))) := by
    have : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by simp [one_div, inv_pow]
    rw [this] at hk
    linarith [show 2 / (2 : ℝ) ^ k = 2 * ((2 : ℝ) ^ k)⁻¹ by ring]
  let N : ℤ := (M : ℤ) * (2 : ℤ) ^ k + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  let coeff (q : ℤ × ℤ) : ℂ :=
    ((q.1 / (2 : ℝ) ^ k : ℝ) : ℂ) + Complex.I * ((q.2 / (2 : ℝ) ^ k : ℝ) : ℂ)
  let cell (q : ℤ × ℤ) : Set (Rn n) :=
    EM M ∩ {x | ⌊(f0 x).re * (2 : ℝ) ^ k⌋ = q.1 ∧ ⌊(f0 x).im * (2 : ℝ) ^ k⌋ = q.2}
  have hcell_m : ∀ q ∈ box, MeasurableSet (cell q) := fun q _ =>
    (hEM_m M).inter
      ((measurableSet_eq_fun (Int.measurable_floor.comp ((Complex.continuous_re.measurable.comp
        hf0_m).mul_const _)) measurable_const).inter
      (measurableSet_eq_fun (Int.measurable_floor.comp ((Complex.continuous_im.measurable.comp
        hf0_m).mul_const _)) measurable_const))
  have hcell_fin : ∀ q ∈ box, volume (cell q) < ∞ := fun q _ =>
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) (hEM_fin M)
  have hcell_disj : Set.PairwiseDisjoint (box : Set (ℤ × ℤ)) cell := fun q1 _ q2 _ hne =>
    Set.disjoint_left.mpr fun x h1 h2 => hne (Prod.ext (h1.2.1.symm.trans h2.2.1)
      (h1.2.2.symm.trans h2.2.2))
  have hstep_eq : ∀ x : Rn n,
      (∑ q ∈ box, (cell q).indicator (fun _ => coeff q) x) =
        (EM M).indicator (fun y => gridQuant k (f0 y)) x := fun x => by
    by_cases hx : x ∈ EM M
    · rw [Set.indicator_of_mem hx]
      let qx : ℤ × ℤ := (⌊(f0 x).re * (2 : ℝ) ^ k⌋, ⌊(f0 x).im * (2 : ℝ) ^ k⌋)
      have hre_bd : |(f0 x).re| ≤ (M : ℝ) := (Complex.abs_re_le_norm _).trans hx.2
      have him_bd : |(f0 x).im| ≤ (M : ℝ) := (Complex.abs_im_le_norm _).trans hx.2
      have hqx_mem : qx ∈ box := by
        simp only [box, Finset.mem_product, Finset.mem_Icc, qx]
        have hfl_bd : ∀ a : ℝ, |a| ≤ (M : ℝ) →
            -N ≤ ⌊a * (2 : ℝ) ^ k⌋ ∧ ⌊a * (2 : ℝ) ^ k⌋ ≤ N := fun a ha => by
          have hp2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have ha1 : -((M : ℝ) * (2 : ℝ) ^ k) ≤ a * (2 : ℝ) ^ k := by
            have := (abs_le.mp ha).1; nlinarith
          have ha2 : a * (2 : ℝ) ^ k ≤ (M : ℝ) * (2 : ℝ) ^ k := by
            have := (abs_le.mp ha).2; nlinarith
          constructor
          · have : ((-N : ℤ) : ℝ) ≤ a * (2 : ℝ) ^ k := by
              dsimp only [N]; push_cast; linarith
            exact Int.le_floor.mpr this
          · have : a * (2 : ℝ) ^ k < (N : ℝ) := by
              dsimp only [N]; push_cast; linarith
            exact (Int.floor_lt.mpr this).le
        exact ⟨hfl_bd _ hre_bd, hfl_bd _ him_bd⟩
      rw [Finset.sum_eq_single qx
        (fun q _ hne => Set.indicator_of_notMem
          (fun hxq : x ∈ cell q => hne (Prod.ext hxq.2.1.symm hxq.2.2.symm)) _)
        (fun h => absurd hqx_mem h)]
      rw [Set.indicator_of_mem (show x ∈ cell qx from ⟨hx, rfl, rfl⟩)]; rfl
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_eq_zero fun q _ =>
        Set.indicator_of_notMem (fun h : x ∈ cell q => hx h.1) _
  let gfn (x : Rn n) : ℂ := ∑ q ∈ box, (cell q).indicator (fun _ => coeff q) x
  have hdiff_pt : ∀ x : Rn n,
      ‖gfn x - fM M x‖ ≤ (EM M).indicator (fun _ => 2 / (2 : ℝ) ^ k) x := fun x => by
    dsimp only [gfn]; rw [hstep_eq x]
    by_cases hx : x ∈ EM M
    · dsimp only [fM]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_sub_rev]
      exact norm_sub_gridQuant_le k (f0 x)
    · simp [fM, hx]
  have hdiff_L2 : ‖(memLp_two_indicator_sum box coeff cell hcell_m hcell_fin).toLp _ -
      (hfM_mem M).toLp _‖ < ε / 2 := by
    have hsq : ‖(memLp_two_indicator_sum box coeff cell hcell_m hcell_fin).toLp _ -
        (hfM_mem M).toLp _‖ ^ 2 ≤ (2 / (2 : ℝ) ^ k) ^ 2 * (volume (EM M)).toReal := by
      rw [L2_norm_sq_eq_integral]
      calc _ ≤ ∫ x : Rn n, (EM M).indicator (fun _ => (2 / (2 : ℝ) ^ k) ^ 2) x := by
            refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
              ((integrableOn_const (hs := (hEM_fin M).ne)).integrable_indicator (hEM_m M)) ?_
            filter_upwards [Lp.coeFn_sub
                ((memLp_two_indicator_sum box coeff cell hcell_m hcell_fin).toLp _)
                ((hfM_mem M).toLp _),
              (memLp_two_indicator_sum box coeff cell hcell_m hcell_fin).coeFn_toLp,
              (hfM_mem M).coeFn_toLp] with x h1 h2 h3
            change ‖(((memLp_two_indicator_sum box coeff cell hcell_m hcell_fin).toLp _ -
              (hfM_mem M).toLp _ : L2 (Rn n)) : Rn n → ℂ) x‖ ^ 2 ≤ _
            rw [h1, Pi.sub_apply, h2, h3]
            have hptx := hdiff_pt x
            by_cases hx : x ∈ EM M
            · simp only [Set.indicator_of_mem hx] at hptx ⊢
              exact pow_le_pow_left₀ (norm_nonneg _) hptx 2
            · simp only [Set.indicator_of_notMem hx] at hptx ⊢
              rw [le_antisymm hptx (norm_nonneg _)]; simp
        _ = (2 / (2 : ℝ) ^ k) ^ 2 * (volume (EM M)).toReal := by
            rw [integral_indicator (hEM_m M), setIntegral_const, smul_eq_mul, mul_comm]; rfl
    have hle : ‖(memLp_two_indicator_sum box coeff cell hcell_m hcell_fin).toLp _ -
        (hfM_mem M).toLp _‖ ≤ (2 / (2 : ℝ) ^ k) * (volume (EM M)).toReal ^ (1 / 2 : ℝ) := by
      have hsr : ((2 / (2 : ℝ) ^ k) * (volume (EM M)).toReal ^ (1 / 2 : ℝ)) ^ 2 =
          (2 / (2 : ℝ) ^ k) ^ 2 * (volume (EM M)).toReal := by
        rw [mul_pow, show ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) ^ 2 = (volume (EM M)).toReal by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hV_nn]; norm_num]
      nlinarith [norm_nonneg ((memLp_two_indicator_sum box coeff cell hcell_m hcell_fin).toLp _ -
        (hfM_mem M).toLp _),
        show 0 ≤ (2 / (2 : ℝ) ^ k) * (volume (EM M)).toReal ^ (1 / 2 : ℝ) by positivity]
    refine hle.trans_lt ?_
    have hmx : (volume (EM M)).toReal ^ (1 / 2 : ℝ) ≤
        max 1 ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) +
        max 1 ((volume (EM M)).toReal ^ (1 / p)) :=
      (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
    calc (2 / (2 : ℝ) ^ k) * (volume (EM M)).toReal ^ (1 / 2 : ℝ)
        ≤ (2 / (2 : ℝ) ^ k) * (max 1 ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) +
            max 1 ((volume (EM M)).toReal ^ (1 / p))) :=
          mul_le_mul_of_nonneg_left hmx (by positivity)
      _ < (ε / (2 * (max 1 ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) +
            max 1 ((volume (EM M)).toReal ^ (1 / p))))) *
            (max 1 ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) +
            max 1 ((volume (EM M)).toReal ^ (1 / p))) :=
          mul_lt_mul_of_pos_right hmesh (by positivity)
      _ = ε / 2 := by field_simp
  have hdiff_Lp : lpNormR volume p gfn ≤ lpNormR volume p (fM M) + ε := by
    have htri : eLpNorm gfn (ENNReal.ofReal p) volume ≤
        eLpNorm (fM M) (ENNReal.ofReal p) volume +
        eLpNorm (fun x => gfn x - fM M x) (ENNReal.ofReal p) volume := by
      have hge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        simpa using ENNReal.ofReal_le_ofReal hp1
      exact (eLpNorm_add_le (f := fM M) (g := fun x => gfn x - fM M x) hge)
        |>.trans_eq' (eLpNorm_congr_ae (Eventually.of_forall fun x => by simp))
    have hrem : eLpNorm (fun x => gfn x - fM M x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ((2 / (2 : ℝ) ^ k) * (volume (EM M)).toReal ^ (1 / p)) := by
      refine (eLpNorm_mono (g := (EM M).indicator (fun _ => (2 / (2 : ℝ) ^ k : ℝ)))
        ((memLp_two_indicator_sum box coeff cell hcell_m hcell_fin).aestronglyMeasurable.sub
          (hf0_m.indicator (hEM_m M)).aestronglyMeasurable) fun x => by
        have hptx := hdiff_pt x
        by_cases hx : x ∈ EM M
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
          exact hptx.trans_eq (Set.indicator_of_mem hx _)
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact hptx.trans_eq (Set.indicator_of_notMem hx _)).trans ?_
      rw [eLpNorm_indicator_const (hEM_m M).nullMeasurableSet hp_ne hp_top,
        ENNReal.toReal_ofReal hp_pos.le,
        ← ofReal_norm, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k),
        ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg hV_nn (by positivity),
        ENNReal.ofReal_toReal (hEM_fin M).ne]
    have hsum_bd : (2 / (2 : ℝ) ^ k) * (volume (EM M)).toReal ^ (1 / p) ≤ ε := by
      have hmx : (volume (EM M)).toReal ^ (1 / p) ≤
          max 1 ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) +
          max 1 ((volume (EM M)).toReal ^ (1 / p)) :=
        (le_max_right _ _).trans (le_add_of_nonneg_left (by positivity))
      have h1 := mul_le_mul_of_nonneg_left hmx (by positivity : 0 ≤ 2 / (2 : ℝ) ^ k)
      have h2 := mul_lt_mul_of_pos_right hmesh (by positivity :
        0 < max 1 ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) +
          max 1 ((volume (EM M)).toReal ^ (1 / p)))
      have h3 : (ε / (2 * (max 1 ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) +
          max 1 ((volume (EM M)).toReal ^ (1 / p))))) *
          (max 1 ((volume (EM M)).toReal ^ (1 / 2 : ℝ)) +
          max 1 ((volume (EM M)).toReal ^ (1 / p))) = ε / 2 := by field_simp
      linarith
    have hfM_lt : eLpNorm (fM M) (ENNReal.ofReal p) volume < ∞ := by
      refine lt_of_le_of_lt ?_ hfp.eLpNorm_lt_top
      rw [eLpNorm_congr_ae hf0_ae]
      exact eLpNorm_mono (hf0_m.indicator (hEM_m M)).aestronglyMeasurable
        fun x => by by_cases hx : x ∈ EM M <;> simp [fM, hx]
    unfold lpNormR
    have htot := htri.trans (add_le_add_right hrem _)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfM_lt.ne, ENNReal.ofReal_ne_top⟩) htot
    rw [ENNReal.toReal_add hfM_lt.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at hto
    linarith
  refine ⟨box, coeff, cell, hcell_m, hcell_fin, hcell_disj, ?_, hdiff_Lp.trans (by linarith)⟩
  have hsplit : (memLp_two_indicator_sum box coeff cell hcell_m hcell_fin).toLp _ - f =
      ((memLp_two_indicator_sum box coeff cell hcell_m hcell_fin).toLp _ - (hfM_mem M).toLp _) +
      ((hfM_mem M).toLp _ - f) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Bilinear Riesz–Thorin dispersive estimate** on `L²(ℝⁿ) ∩ L^{r'}(ℝⁿ)`. -/
theorem freeSchrodinger_bilinear_disp (n : ℕ) {t r : ℝ} (ht : t ≠ 0) (hr : 2 ≤ r)
    (f g : L2 (Rn n))
    (hf : MemLp (f : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume)
    (hg : MemLp (g : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) :
    ‖⟪g, freeSchrodinger n t f⟫_ℂ‖ ≤
      (4 * Real.pi * |t|) ^ (-(n : ℝ) * (1 / 2 - 1 / r)) *
        lpNormR volume (conjExpR r) f * lpNormR volume (conjExpR r) g := by
  set r' : ℝ := conjExpR r
  have hr'1 : 1 ≤ r' := (one_lt_conjExpR (by linarith)).le
  set Ct : ℝ := (4 * Real.pi * |t|) ^ (-(n : ℝ) * (1 / 2 - 1 / r))
  have hCt_nn : 0 ≤ Ct := by dsimp only [Ct]; positivity
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set δ : ℝ := min 1
    (ε / (4 * (‖f‖ + ‖g‖ + Ct * (lpNormR volume r' f + lpNormR volume r' g + 2) + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by
    have := ENNReal.toReal_nonneg (a := eLpNorm (f : Rn n → ℂ) (ENNReal.ofReal r') volume)
    have := ENNReal.toReal_nonneg (a := eLpNorm (g : Rn n → ℂ) (ENNReal.ofReal r') volume)
    dsimp only [lpNormR]; positivity))
  obtain ⟨s, c, A, hAm, hAf, hAd, hf_L2, hf_Lr'⟩ := exists_simple_approx_L2_Lp n hr'1 f hf hδ_pos
  obtain ⟨u, d, B, hBm, hBf, hBd, hg_L2, hg_Lr'⟩ := exists_simple_approx_L2_Lp n hr'1 g hg hδ_pos
  set f' : L2 (Rn n) := (memLp_two_indicator_sum s c A hAm hAf).toLp _
  set g' : L2 (Rn n) := (memLp_two_indicator_sum u d B hBm hBf).toLp _
  have hsimp := freeSchrodinger_bilinear_disp_simple n ht hr s c A hAm hAf hAd u d B hBm hBf hBd
  have hsplit : ⟪g, freeSchrodinger n t f⟫_ℂ =
      ⟪g - g', freeSchrodinger n t f⟫_ℂ + ⟪g', freeSchrodinger n t (f - f')⟫_ℂ +
      ⟪g', freeSchrodinger n t f'⟫_ℂ := by
    have h1 : ⟪g, freeSchrodinger n t f⟫_ℂ =
        ⟪g - g', freeSchrodinger n t f⟫_ℂ + ⟪g', freeSchrodinger n t f⟫_ℂ := by
      rw [inner_sub_left]; ring
    rw [h1, add_assoc, ← inner_add_right, ← map_add, show (f - f') + f' = f by abel]
  have h1 : ‖⟪g - g', freeSchrodinger n t f⟫_ℂ‖ ≤ δ * ‖f‖ := by
    calc _ ≤ ‖g - g'‖ * ‖freeSchrodinger n t f‖ := norm_inner_le_norm _ _
      _ = ‖g' - g‖ * ‖f‖ := by rw [norm_sub_rev, (freeSchrodinger n t).norm_map]
      _ ≤ δ * ‖f‖ := mul_le_mul_of_nonneg_right hg_L2.le (norm_nonneg _)
  have hg'_norm : ‖g'‖ ≤ ‖g‖ + 1 := by
    have := norm_add_le (g' - g) g
    rw [sub_add_cancel] at this
    linarith [min_le_left 1 (ε / (4 * (‖f‖ + ‖g‖ +
      Ct * (lpNormR volume r' f + lpNormR volume r' g + 2) + 1)))]
  have h2 : ‖⟪g', freeSchrodinger n t (f - f')⟫_ℂ‖ ≤ (‖g‖ + 1) * δ := by
    calc _ ≤ ‖g'‖ * ‖freeSchrodinger n t (f - f')‖ := norm_inner_le_norm _ _
      _ = ‖g'‖ * ‖f' - f‖ := by rw [(freeSchrodinger n t).norm_map, norm_sub_rev]
      _ ≤ (‖g‖ + 1) * δ := mul_le_mul hg'_norm hf_L2.le (norm_nonneg _) (by positivity)
  have h3 : ‖⟪g', freeSchrodinger n t f'⟫_ℂ‖ ≤
      Ct * (lpNormR volume r' f + δ) * (lpNormR volume r' g + δ) :=
    hsimp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf_Lr' hCt_nn) hg_Lr'
      ENNReal.toReal_nonneg (mul_nonneg hCt_nn (add_nonneg ENNReal.toReal_nonneg hδ_pos.le)))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_bd : δ * (‖f‖ + ‖g‖ + Ct * (lpNormR volume r' f + lpNormR volume r' g + 2) + 1) ≤
      ε / 4 := by
    have := min_le_right 1 (ε / (4 * (‖f‖ + ‖g‖ +
      Ct * (lpNormR volume r' f + lpNormR volume r' g + 2) + 1)))
    have hf_nn : 0 ≤ lpNormR volume r' f := ENNReal.toReal_nonneg
    have hg_nn : 0 ≤ lpNormR volume r' g := ENNReal.toReal_nonneg
    have hD : 0 < ‖f‖ + ‖g‖ + Ct * (lpNormR volume r' f + lpNormR volume r' g + 2) + 1 := by
      nlinarith [norm_nonneg f, norm_nonneg g, hCt_nn]
    calc δ * _ ≤ (ε / (4 * _)) * _ := mul_le_mul_of_nonneg_right this hD.le
      _ = ε / 4 := by field_simp [hD.ne']
  have htri : ‖⟪g, freeSchrodinger n t f⟫_ℂ‖ ≤
      δ * ‖f‖ + (‖g‖ + 1) * δ + Ct * (lpNormR volume r' f + δ) * (lpNormR volume r' g + δ) := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  have hexp : Ct * (lpNormR volume r' f + δ) * (lpNormR volume r' g + δ) ≤
      Ct * lpNormR volume r' f * lpNormR volume r' g +
        δ * (Ct * (lpNormR volume r' f + lpNormR volume r' g + 1)) := by
    have hdd : δ * δ ≤ δ := by nlinarith
    nlinarith [hCt_nn, ENNReal.toReal_nonneg (a := eLpNorm f (ENNReal.ofReal r') volume),
      ENNReal.toReal_nonneg (a := eLpNorm g (ENNReal.ofReal r') volume)]
  have hδCt : 0 ≤ δ * Ct := mul_nonneg hδ_pos.le hCt_nn
  linarith

/-- **Strong `L^{r'} → L^r` dispersive estimate** for the free Schrödinger group
(`t ≠ 0`, `2 ≤ r`, `r' = r / (r - 1)`):
`‖U(t) f‖_r ≤ (4 π |t|)^{-n(1/2 - 1/r)} ‖f‖_{r'}`. -/
theorem freeSchrodinger_disp_Lr (n : ℕ) {t r : ℝ} (ht : t ≠ 0) (hr : 2 ≤ r)
    (f : L2 (Rn n))
    (hf : MemLp (f : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) :
    eLpNorm (freeSchrodinger n t f : Rn n → ℂ) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal ((4 * Real.pi * |t|) ^ (-(n : ℝ) * (1 / 2 - 1 / r))) *
        eLpNorm (f : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume := by
  set h : L2 (Rn n) := freeSchrodinger n t f
  set r' : ℝ := conjExpR r
  have hr_pos : 0 < r := by linarith
  have hr'_pos : 0 < r' := conjExpR_pos (by linarith)
  have hinv : 1 / r + 1 / r' = 1 := inv_add_inv_conjExpR (by linarith)
  set Ct : ℝ := (4 * Real.pi * |t|) ^ (-(n : ℝ) * (1 / 2 - 1 / r))
  have hCt_nn : 0 ≤ Ct := by dsimp only [Ct]; positivity
  -- Truncated dual test functions `g_M = ‖h‖^{r-2} h 1_{A_M}` with `A_M = {‖x‖ ≤ M, ‖h x‖ ≤ M}`.
  let h0 : Rn n → ℂ := (Lp.aestronglyMeasurable h).mk h
  have hh0_m : Measurable h0 := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
  have hh0_ae : (h : Rn n → ℂ) =ᵐ[volume] h0 := (Lp.aestronglyMeasurable h).ae_eq_mk
  let AM (M : ℕ) : Set (Rn n) := {x | ‖x‖ ≤ (M : ℝ) ∧ ‖h0 x‖ ≤ (M : ℝ)}
  have hAM_m : ∀ M, MeasurableSet (AM M) := fun M =>
    (isClosed_le continuous_norm continuous_const).measurableSet.inter
      (measurableSet_le hh0_m.norm measurable_const)
  have hAM_fin : ∀ M, volume (AM M) < ∞ := fun M =>
    lt_of_le_of_lt (measure_mono fun _ hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1)
      (ProperSpace.isCompact_closedBall (0 : Rn n) (M : ℝ)).measure_lt_top
  let gM (M : ℕ) (x : Rn n) : ℂ :=
    (AM M).indicator (fun y => ((‖h0 y‖ ^ (r - 2) : ℝ) : ℂ) * h0 y) x
  have hgM_bd : ∀ M x, ‖gM M x‖ ≤ (M : ℝ) ^ (r - 1) := fun M x => by
    by_cases hx : x ∈ AM M
    · simp only [gM, Set.indicator_of_mem hx, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have h1 : ‖h0 x‖ ^ (r - 2) * ‖h0 x‖ = ‖h0 x‖ ^ (r - 1) := by
        by_cases h0x : ‖h0 x‖ = 0
        · rw [h0x, mul_zero, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_add_one (norm_pos_iff.mpr (norm_ne_zero_iff.mp h0x)).ne']
          congr 1; ring
      rw [h1]
      exact Real.rpow_le_rpow (norm_nonneg _) hx.2 (by linarith)
    · simp only [gM, Set.indicator_of_notMem hx, norm_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hstep_M : ∀ M : ℕ,
      ∫⁻ x : Rn n, (AM M).indicator (fun y => ENNReal.ofReal (‖h0 y‖ ^ r)) x ≤
        ENNReal.ofReal (Ct * lpNormR volume r' f) ^ r := fun M => by
    have hgM_meas : Measurable (gM M) :=
      (((Real.continuous_rpow_const (by linarith : 0 ≤ r - 2)).measurable.comp hh0_m.norm
        |> Complex.measurable_ofReal.comp).mul hh0_m).indicator (hAM_m M)
    have hgM_L2 : MemLp (gM M) 2 volume :=
      (memLp_indicator_const 2 (hAM_m M).nullMeasurableSet ((M : ℝ) ^ (r - 1))
        (Or.inr (hAM_fin M).ne)).mono hgM_meas.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ AM M
          · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]; exact hgM_bd M x
          · simp [gM, hx])
    have hgM_Lr' : MemLp (gM M) (ENNReal.ofReal r') volume :=
      (memLp_indicator_const (ENNReal.ofReal r') (hAM_m M).nullMeasurableSet ((M : ℝ) ^ (r - 1))
        (Or.inr (hAM_fin M).ne)).mono hgM_meas.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ AM M
          · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]; exact hgM_bd M x
          · simp [gM, hx])
    set IM : ℝ := ∫ x : Rn n, (AM M).indicator (fun y => ‖h0 y‖ ^ r) x
    have hIM_nn : 0 ≤ IM := integral_nonneg fun x => by
      by_cases hx : x ∈ AM M <;> simp [hx, Real.rpow_nonneg (norm_nonneg _)]
    have hIM_int : Integrable (fun x : Rn n => (AM M).indicator (fun y => ‖h0 y‖ ^ r) x) volume :=
      ((integrableOn_const (C := (M : ℝ) ^ r) (hs := (hAM_fin M).ne)).integrable_indicator
        (hAM_m M)).mono'
        (hh0_m.norm.pow_const r |>.indicator (hAM_m M)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ AM M
          · simp only [Set.indicator_of_mem hx,
              Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact Real.rpow_le_rpow (norm_nonneg _) hx.2 hr_pos.le
          · simp [hx])
    have hinner_eq : ⟪hgM_L2.toLp _, h⟫_ℂ = (IM : ℂ) := by
      rw [L2_inner_eq_integral_mul]
      have hae : (fun x : Rn n => star ((hgM_L2.toLp _) x) * h x) =ᵐ[volume]
          fun x => (((AM M).indicator (fun y => ‖h0 y‖ ^ r) x : ℝ) : ℂ) := by
        filter_upwards [hgM_L2.coeFn_toLp, hh0_ae] with x hgx hhx
        rw [hgx, hhx]
        by_cases hx : x ∈ AM M
        · simp only [gM, Set.indicator_of_mem hx, star_mul, Complex.star_def,
            Complex.conj_ofReal]
          rw [mul_comm (starRingEnd ℂ (h0 x)), mul_assoc,
            show starRingEnd ℂ (h0 x) * h0 x = ((‖h0 x‖ ^ 2 : ℝ) : ℂ) by
              rw [Complex.conj_mul']; norm_cast,
            ← Complex.ofReal_mul]
          congr 1
          by_cases h0x : ‖h0 x‖ = 0
          · rw [h0x]; simp [Real.zero_rpow hr_pos.ne']
          · rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr (norm_ne_zero_iff.mp h0x))]
            congr 1; push_cast; ring
        · simp [gM, hx]
      rw [integral_congr_ae hae]
      exact integral_ofReal
    have hgM_norm_eq : lpNormR volume r' (gM M) = IM ^ (1 / r') := by
      unfold lpNormR
      have hne : ENNReal.ofReal r' ≠ 0 := (ENNReal.ofReal_pos.mpr hr'_pos).ne'
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top
          hgM_meas.aestronglyMeasurable,
        ENNReal.toReal_ofReal hr'_pos.le]
      have hlint : ∫⁻ x : Rn n, ‖gM M x‖ₑ ^ r' = ENNReal.ofReal IM := by
        rw [ofReal_integral_eq_lintegral_ofReal hIM_int
          (Eventually.of_forall fun x => by
            by_cases hx : x ∈ AM M <;> simp [hx, Real.rpow_nonneg (norm_nonneg _)])]
        refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ AM M
        · simp only [gM, Set.indicator_of_mem hx, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'_pos.le]
          congr 1
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          by_cases h0x : ‖h0 x‖ = 0
          · rw [h0x, mul_zero, Real.zero_rpow hr'_pos.ne', Real.zero_rpow hr_pos.ne']
          · have hpos : 0 < ‖h0 x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp h0x)
            rw [← Real.rpow_add_one hpos.ne', ← Real.rpow_mul hpos.le]
            congr 1
            unfold r' conjExpR; field_simp [show r - 1 ≠ 0 by linarith]; ring
        · simp [gM, hx, ENNReal.zero_rpow_of_pos hr'_pos]
      rw [hlint, ENNReal.ofReal_rpow_of_nonneg hIM_nn (one_div_nonneg.mpr hr'_pos.le),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hIM_nn _)]
    have hdisp := freeSchrodinger_bilinear_disp n ht hr f (hgM_L2.toLp _) hf
      (hgM_Lr'.ae_eq hgM_L2.coeFn_toLp.symm)
    have hgn : lpNormR volume r' (hgM_L2.toLp _) = IM ^ (1 / r') := by
      rw [show lpNormR volume r' (hgM_L2.toLp _) = lpNormR volume r' (gM M) by
        unfold lpNormR; rw [eLpNorm_congr_ae hgM_L2.coeFn_toLp], hgM_norm_eq]
    rw [hinner_eq, Complex.norm_real, Real.norm_of_nonneg hIM_nn, hgn] at hdisp
    have hIM_le : IM ≤ (Ct * lpNormR volume r' f) ^ r := by
      by_cases hIM0 : IM = 0
      · rw [hIM0]; exact Real.rpow_nonneg (mul_nonneg hCt_nn ENNReal.toReal_nonneg) _
      · have hpos : 0 < IM := lt_of_le_of_ne hIM_nn (Ne.symm hIM0)
        have hdiv : IM ^ (1 / r) ≤ Ct * lpNormR volume r' f := by
          have hpow : IM = IM ^ (1 / r) * IM ^ (1 / r') := by
            rw [← Real.rpow_add hpos, hinv, Real.rpow_one]
          conv_lhs at hdisp => rw [hpow]
          exact le_of_mul_le_mul_right hdisp (Real.rpow_pos_of_pos hpos (1 / r'))
        calc IM = (IM ^ (1 / r)) ^ r := by
              rw [← Real.rpow_mul hIM_nn, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
          _ ≤ (Ct * lpNormR volume r' f) ^ r :=
              Real.rpow_le_rpow (Real.rpow_nonneg hIM_nn _) hdiv hr_pos.le
    have hIM_eq_lint : ENNReal.ofReal IM =
        ∫⁻ x : Rn n, (AM M).indicator (fun y => ENNReal.ofReal (‖h0 y‖ ^ r)) x := by
      rw [ofReal_integral_eq_lintegral_ofReal hIM_int
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ AM M <;> simp [hx, Real.rpow_nonneg (norm_nonneg _)])]
      refine lintegral_congr fun x => by by_cases hx : x ∈ AM M <;> simp [hx]
    rw [← hIM_eq_lint]
    exact (ENNReal.ofReal_le_ofReal hIM_le).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCt_nn ENNReal.toReal_nonneg) hr_pos.le).symm
  -- Pass `M → ∞` by Monotone Convergence Theorem.
  have hmono : Monotone (fun M : ℕ => fun x : Rn n =>
      (AM M).indicator (fun y => ENNReal.ofReal (‖h0 y‖ ^ r)) x) := fun M1 M2 hM x => by
    by_cases hx : x ∈ AM M1
    · have hx2 : x ∈ AM M2 := ⟨hx.1.trans (by exact_mod_cast hM),
        hx.2.trans (by exact_mod_cast hM)⟩
      simp [hx, hx2]
    · simp [hx]
  have hsup : (fun x : Rn n => ⨆ M : ℕ,
      (AM M).indicator (fun y => ENNReal.ofReal (‖h0 y‖ ^ r)) x) =
      fun x => ENNReal.ofReal (‖h0 x‖ ^ r) := by
    funext x
    refine le_antisymm (iSup_le fun M => by by_cases hx : x ∈ AM M <;> simp [hx]) ?_
    obtain ⟨M0, hM0⟩ := exists_nat_ge (max ‖x‖ ‖h0 x‖)
    have hx : x ∈ AM M0 := ⟨(le_max_left _ _).trans hM0, (le_max_right _ _).trans hM0⟩
    exact le_iSup_of_le M0 (by simp [hx])
  have hlint_le : ∫⁻ x : Rn n, ENNReal.ofReal (‖h0 x‖ ^ r) ≤
      ENNReal.ofReal (Ct * lpNormR volume r' f) ^ r := by
    rw [← hsup, lintegral_iSup
      (f := fun M : ℕ => fun x : Rn n =>
        (AM M).indicator (fun y => ENNReal.ofReal (‖h0 y‖ ^ r)) x)
      (fun M => (ENNReal.measurable_ofReal.comp (hh0_m.norm.pow_const r)).indicator (hAM_m M))
      hmono]
    exact iSup_le hstep_M
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable h),
    ENNReal.toReal_ofReal hr_pos.le]
  have hcongr : ∫⁻ x : Rn n, ‖h x‖ₑ ^ r = ∫⁻ x : Rn n, ENNReal.ofReal (‖h0 x‖ ^ r) :=
    lintegral_congr_ae (hh0_ae.mono fun x hx => by
      dsimp only
      rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le])
  rw [hcongr]
  calc (∫⁻ x : Rn n, ENNReal.ofReal (‖h0 x‖ ^ r)) ^ (1 / r)
      ≤ (ENNReal.ofReal (Ct * lpNormR volume r' f) ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = ENNReal.ofReal (Ct * lpNormR volume r' f) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
    _ = ENNReal.ofReal Ct * eLpNorm (f : Rn n → ℂ) (ENNReal.ofReal r') volume := by
        rw [ENNReal.ofReal_mul hCt_nn]
        congr 1; exact ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne

end DispersiveLr

/-! ### Non-endpoint Strichartz estimates via `T T^*` and 1D HLS -/

section Strichartz

/-- Explicit Strichartz constant `C_{n,q,r} = √(hlsConst (2/q) · (4 π)^{-2/q})`. -/
def strichartzConst (q : ℝ) : ℝ :=
  Real.sqrt (hlsConst (2 / q) * (4 * Real.pi) ^ (-(2 / q)))

lemma strichartzConst_pos {n : ℕ} {q r : ℝ} (h : IsSchrodingerAdmissible n q r) :
    0 < strichartzConst q :=
  Real.sqrt_pos.mpr (mul_pos (hlsConst_pos (admissible_alpha_pos h) (admissible_alpha_lt_one h))
    (by positivity))

lemma strichartzConst_sq {n : ℕ} {q r : ℝ} (h : IsSchrodingerAdmissible n q r) :
    strichartzConst q ^ 2 = hlsConst (2 / q) * (4 * Real.pi) ^ (-(2 / q)) :=
  Real.sq_sqrt (mul_nonneg (hlsConst_pos (admissible_alpha_pos h) (admissible_alpha_lt_one h)).le
    (by positivity))

/-- Space-time mixed `L^{q'}_t L^{r'}_x` norm as an `ℝ≥0∞`. -/
def mixedLpNorm {n : ℕ} (q r : ℝ) (F : ℝ → L2 (Rn n)) : ℝ≥0∞ :=
  (∫⁻ t : ℝ, (eLpNorm (F t : Rn n → ℂ) (ENNReal.ofReal r) volume) ^ q) ^ (1 / q)

/-- **Dual Strichartz `T^*` estimate**: for any Schrödinger-admissible `(q, r)` (`2 < q`,
`2 ≤ r`, `2/q + n/r = n/2`) and any Bochner-integrable `F : ℝ → L²(ℝⁿ)` with
`F ∈ L^{q'}_t L^{r'}_x`,
`‖∫_ℝ U(-s) F(s) ds‖_{L²} ≤ strichartzConst q · ‖F‖_{L^{q'}_t L^{r'}_x}`. -/
private lemma aestronglyMeasurable_freeSchrodinger_apply {n : ℕ} (F : ℝ → L2 (Rn n))
    (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun s : ℝ => freeSchrodinger n (-s) (F s)) volume := by
  let g := hF.mk F
  have hg : StronglyMeasurable g := hF.stronglyMeasurable_mk
  refine (aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun k s => freeSchrodinger n (-s) (hg.approx k s))
    (g := fun s => freeSchrodinger n (-s) (g s)) ?_ ?_).congr ?_
  · intro k
    let φ := hg.approx k
    have heq : (fun s : ℝ => freeSchrodinger n (-s) (φ s)) =
        fun s : ℝ => ∑ c ∈ φ.range,
          (φ ⁻¹' {c}).indicator (fun t => freeSchrodinger n (-t) c) s := by
      ext s
      rw [Finset.sum_eq_single (φ s)
        (fun c _ hc => Set.indicator_of_notMem (by simp [hc.symm]) _)
        (fun h => absurd (SimpleFunc.mem_range_self φ s) h),
        Set.indicator_of_mem (by simp)]
    rw [heq]
    exact (Finset.stronglyMeasurable_fun_sum φ.range fun c _ =>
      (((freeSchrodingerGroup n).continuous_apply c).comp continuous_neg).stronglyMeasurable
        |>.indicator (φ.measurableSet_fiber c)).aestronglyMeasurable
  · exact Eventually.of_forall fun s =>
      ((freeSchrodinger n (-s)).continuous.tendsto _).comp (hg.tendsto_approx s)
  · exact hF.ae_eq_mk.symm.mono fun s hs => by simp [g, hs]

theorem strichartz_dual {n : ℕ} {q r : ℝ} (hadm : IsSchrodingerAdmissible n q r)
    (F : ℝ → L2 (Rn n)) (hF_int : Integrable F volume)
    (hF_r' : ∀ s : ℝ, MemLp (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume)
    (hF_m : Measurable (fun s : ℝ =>
      eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume))
    (hF_q' : (∫⁻ s : ℝ,
      (eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) ^ conjExpR q) < ∞) :
    ENNReal.ofReal ‖∫ s : ℝ, freeSchrodinger n (-s) (F s)‖ ≤
      ENNReal.ofReal (strichartzConst q) * mixedLpNorm (conjExpR q) (conjExpR r) F := by
  set α : ℝ := 2 / q
  set r' : ℝ := conjExpR r
  set q' : ℝ := conjExpR q
  have hα0 : 0 < α := admissible_alpha_pos hadm
  have hα1 : α < 1 := admissible_alpha_lt_one hadm
  have hα_eq : (n : ℝ) * (1 / 2 - 1 / r) = α := admissible_alpha hadm
  have hq_eq : 2 / α = q := by dsimp only [α]; field_simp [show q ≠ 0 by linarith [hadm.1]]
  have hq'_pos : 0 < q' := conjExpR_pos (by linarith [hadm.1])
  have hUF_int : Integrable (fun s : ℝ => freeSchrodinger n (-s) (F s)) volume := by
    refine hF_int.norm.mono'
      (aestronglyMeasurable_freeSchrodinger_apply F hF_int.aestronglyMeasurable)
      (Eventually.of_forall fun s => by rw [(freeSchrodinger n (-s)).norm_map])
  -- Quadratic `T T^*` expansion: `‖∫ U(-s) F(s)‖² = Re ∫∫ ⟨F(t), U(t - s) F(s)⟩ ds dt`.
  set ψ : L2 (Rn n) := ∫ s : ℝ, freeSchrodinger n (-s) (F s)
  have hquad : ‖ψ‖ ^ 2 ≤
      (∫⁻ t : ℝ, ∫⁻ s : ℝ,
        eLpNorm (F t : Rn n → ℂ) (ENNReal.ofReal r') volume *
        ENNReal.ofReal ((4 * Real.pi * |t - s|) ^ (-α)) *
        eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal r') volume).toReal := by
    have hinner_eq : (‖ψ‖ ^ 2 : ℝ) =
        (∫ t : ℝ, ∫ s : ℝ, ⟪F t, freeSchrodinger n (t - s) (F s)⟫_ℂ).re := by
      have h1 : (‖ψ‖ ^ 2 : ℝ) = (⟪ψ, ψ⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [h1]
      have hL : ⟪ψ, ψ⟫_ℂ =
          ∫ t : ℝ, ⟪freeSchrodinger n (-t) (F t), ψ⟫_ℂ := by
        have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℂ ψ) hUF_int
        rw [← inner_conj_symm ψ ψ]
        change starRingEnd ℂ ((innerSL ℂ ψ) ψ) = _
        rw [← hcomm, ← integral_conj]
        exact integral_congr_ae (Eventually.of_forall fun t => by
          dsimp only; rw [innerSL_apply_apply]; exact inner_conj_symm _ _)
      rw [hL]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      have hR : ⟪freeSchrodinger n (-t) (F t), ψ⟫_ℂ =
          ∫ s : ℝ, ⟪freeSchrodinger n (-t) (F t), freeSchrodinger n (-s) (F s)⟫_ℂ := by
        have := ContinuousLinearMap.integral_comp_comm (innerSL ℂ (freeSchrodinger n (-t) (F t)))
          hUF_int
        exact this.symm
      dsimp only
      rw [hR]; refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [show ⟪freeSchrodinger n (-t) (F t), freeSchrodinger n (-s) (F s)⟫_ℂ =
          ⟪F t, freeSchrodinger n t (freeSchrodinger n (-s) (F s))⟫_ℂ by
        have := (freeSchrodinger n t).inner_map_map (freeSchrodinger n (-t) (F t))
          (freeSchrodinger n (-s) (F s))
        rw [← this, ← freeSchrodinger_add, add_neg_cancel, freeSchrodinger_zero]]
      congr 1
      rw [← freeSchrodinger_add, ← sub_eq_add_neg]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        ⟪F p.1, freeSchrodinger n (p.1 - p.2) (F p.2)⟫_ℂ) (volume.prod volume) := by
      refine (hF_int.norm.mul_prod hF_int.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (hUF_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).inner
          (hUF_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd) |>.congr (Eventually.of_forall fun p => by
          dsimp only [Function.comp_apply]
          have := (freeSchrodinger n p.1).inner_map_map (freeSchrodinger n (-p.1) (F p.1))
            (freeSchrodinger n (-p.2) (F p.2))
          rw [← this, ← freeSchrodinger_add, add_neg_cancel, freeSchrodinger_zero,
            ← freeSchrodinger_add, ← sub_eq_add_neg])
      · exact (norm_inner_le_norm _ _).trans_eq (by rw [(freeSchrodinger n _).norm_map])
    have hle_e : ENNReal.ofReal (‖ψ‖ ^ 2) ≤
        ∫⁻ t : ℝ, ∫⁻ s : ℝ,
          eLpNorm (F t : Rn n → ℂ) (ENNReal.ofReal r') volume *
          ENNReal.ofReal ((4 * Real.pi * |t - s|) ^ (-α)) *
          eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal r') volume := by
      rw [hinner_eq]
      calc ENNReal.ofReal (∫ t : ℝ, ∫ s : ℝ, ⟪F t, freeSchrodinger n (t - s) (F s)⟫_ℂ).re
          ≤ ENNReal.ofReal ‖∫ t : ℝ, ∫ s : ℝ, ⟪F t, freeSchrodinger n (t - s) (F s)⟫_ℂ‖ :=
            ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)
        _ ≤ ∫⁻ t : ℝ, ∫⁻ s : ℝ, ‖⟪F t, freeSchrodinger n (t - s) (F s)⟫_ℂ‖ₑ := by
            rw [ofReal_norm]
            refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
            exact lintegral_mono fun t => eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ t : ℝ, ∫⁻ s : ℝ,
              eLpNorm (F t : Rn n → ℂ) (ENNReal.ofReal r') volume *
              ENNReal.ofReal ((4 * Real.pi * |t - s|) ^ (-α)) *
              eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal r') volume := by
            refine lintegral_mono fun t => ?_
            have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
              rw [ae_iff]; push Not; exact measure_singleton t
            refine lintegral_mono_ae (hne.mono fun s hs => ?_)
            have hts : t - s ≠ 0 := sub_ne_zero.mpr hs.symm
            have hdisp := freeSchrodinger_bilinear_disp n hts hadm.2.1 (F s) (F t)
              (hF_r' s) (hF_r' t)
            rw [show -(n : ℝ) * (1 / 2 - 1 / r) = -α by linarith [hα_eq]] at hdisp
            rw [← ofReal_norm]
            refine (ENNReal.ofReal_le_ofReal hdisp).trans_eq ?_
            unfold lpNormR
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_toReal (hF_r' s).eLpNorm_lt_top.ne,
              ENNReal.ofReal_toReal (hF_r' t).eLpNorm_lt_top.ne]
            ring
    have hfin_rhs : ∫⁻ t : ℝ, ∫⁻ s : ℝ,
        eLpNorm (F t : Rn n → ℂ) (ENNReal.ofReal r') volume *
        ENNReal.ofReal ((4 * Real.pi * |t - s|) ^ (-α)) *
        eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal r') volume < ∞ := by
      have hhls := hls_1d_symmetric hα0 hα1 hF_m hF_m
      rw [hq_eq] at hhls
      have hconst_eq : ∀ t s : ℝ,
          ENNReal.ofReal ((4 * Real.pi * |t - s|) ^ (-α)) =
            ENNReal.ofReal ((4 * Real.pi) ^ (-α)) * ENNReal.ofReal (|t - s| ^ (-α)) := fun t s => by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (abs_nonneg _)]
      simp_rw [hconst_eq, show ∀ a b c d : ℝ≥0∞, a * (b * c) * d = b * (a * c * d) by
        intros; ring, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lt_of_le_of_lt (mul_le_mul_right hhls _)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) hF_q'.ne))
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) hF_q'.ne)))
    exact (ENNReal.ofReal_le_iff_le_toReal hfin_rhs.ne).mp hle_e
  -- Apply 1D HLS with exponent `α = 2 / q`.
  have hhls := hls_1d_symmetric hα0 hα1 hF_m hF_m
  rw [hq_eq] at hhls
  have hconst_eq : ∀ t s : ℝ,
      ENNReal.ofReal ((4 * Real.pi * |t - s|) ^ (-α)) =
        ENNReal.ofReal ((4 * Real.pi) ^ (-α)) * ENNReal.ofReal (|t - s| ^ (-α)) := fun t s => by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (abs_nonneg _)]
  have hsq_e : ENNReal.ofReal (‖ψ‖ ^ 2) ≤
      (ENNReal.ofReal (strichartzConst q) * mixedLpNorm q' r' F) ^ 2 := by
    have hRHS_fin : ∫⁻ t : ℝ, ∫⁻ s : ℝ,
        eLpNorm (F t : Rn n → ℂ) (ENNReal.ofReal r') volume *
        ENNReal.ofReal ((4 * Real.pi * |t - s|) ^ (-α)) *
        eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal r') volume ≠ ∞ := by
      simp_rw [hconst_eq, show ∀ a b c d : ℝ≥0∞, a * (b * c) * d = b * (a * c * d) by
        intros; ring, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (lt_of_le_of_lt (mul_le_mul_right hhls _)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq'_pos.le) hF_q'.ne))
            (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq'_pos.le) hF_q'.ne)))).ne
    refine (ENNReal.ofReal_le_ofReal hquad).trans ?_
    rw [ENNReal.ofReal_toReal hRHS_fin]
    simp_rw [hconst_eq, show ∀ a b c d : ℝ≥0∞, a * (b * c) * d = b * (a * c * d) by
      intros; ring, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hhls _).trans_eq ?_
    rw [mul_pow, ← ENNReal.ofReal_pow (strichartzConst_pos hadm).le, strichartzConst_sq hadm,
      ENNReal.ofReal_mul (hlsConst_pos hα0 hα1).le]
    unfold mixedLpNorm; ring
  have hsq_r : ‖ψ‖ ^ 2 ≤
      ((ENNReal.ofReal (strichartzConst q) * mixedLpNorm q' r' F).toReal) ^ 2 := by
    have hfin : ENNReal.ofReal (strichartzConst q) * mixedLpNorm q' r' F ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq'_pos.le) hF_q'.ne).ne
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg] at hsq_e
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsq_e
  have hle_r : ‖ψ‖ ≤ (ENNReal.ofReal (strichartzConst q) * mixedLpNorm q' r' F).toReal := by
    nlinarith [norm_nonneg ψ, ENNReal.toReal_nonneg
      (a := ENNReal.ofReal (strichartzConst q) * mixedLpNorm q' r' F)]
  have hfin : ENNReal.ofReal (strichartzConst q) * mixedLpNorm q' r' F ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq'_pos.le) hF_q'.ne).ne
  exact (ENNReal.ofReal_le_ofReal hle_r).trans_eq (ENNReal.ofReal_toReal hfin)

/-- **Homogeneous Strichartz duality estimate**: for any admissible `(q, r)`, `f : L²(ℝⁿ)`,
and Bochner-integrable `F ∈ L^{q'}_t L^{r'}_x`,
`‖∫_ℝ ⟨F(t), U(t) f⟩ dt‖ ≤ strichartzConst q · ‖f‖_{L²} · ‖F‖_{L^{q'}_t L^{r'}_x}`. -/
theorem strichartz_homogeneous_dual {n : ℕ} {q r : ℝ} (hadm : IsSchrodingerAdmissible n q r)
    (f : L2 (Rn n)) (F : ℝ → L2 (Rn n)) (hF_int : Integrable F volume)
    (hF_r' : ∀ s : ℝ, MemLp (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume)
    (hF_m : Measurable (fun s : ℝ =>
      eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume))
    (hF_q' : (∫⁻ s : ℝ,
      (eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) ^ conjExpR q) < ∞) :
    ENNReal.ofReal ‖∫ t : ℝ, ⟪F t, freeSchrodinger n t f⟫_ℂ‖ ≤
      ENNReal.ofReal (strichartzConst q * ‖f‖) * mixedLpNorm (conjExpR q) (conjExpR r) F := by
  have hdual := strichartz_dual hadm F hF_int hF_r' hF_m hF_q'
  have hrew : ∫ t : ℝ, ⟪F t, freeSchrodinger n t f⟫_ℂ =
      ⟪∫ t : ℝ, freeSchrodinger n (-t) (F t), f⟫_ℂ := by
    have hUF_int : Integrable (fun t : ℝ => freeSchrodinger n (-t) (F t)) volume :=
      hF_int.norm.mono'
        (aestronglyMeasurable_freeSchrodinger_apply F hF_int.aestronglyMeasurable)
        (Eventually.of_forall fun t => by rw [(freeSchrodinger n (-t)).norm_map])
    have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℂ f) hUF_int
    have hlhs : ⟪∫ t : ℝ, freeSchrodinger n (-t) (F t), f⟫_ℂ =
        ∫ t : ℝ, ⟪freeSchrodinger n (-t) (F t), f⟫_ℂ := by
      rw [← inner_conj_symm (∫ t : ℝ, freeSchrodinger n (-t) (F t)) f]
      change starRingEnd ℂ ((innerSL ℂ f) (∫ t : ℝ, freeSchrodinger n (-t) (F t))) = _
      rw [← hcomm, ← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun t => by
        dsimp only; rw [innerSL_apply_apply]; exact inner_conj_symm _ _)
    rw [hlhs]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have := (freeSchrodinger n t).inner_map_map (freeSchrodinger n (-t) (F t)) f
    rw [← this, ← freeSchrodinger_add, add_neg_cancel, freeSchrodinger_zero]
  rw [hrew]
  calc ENNReal.ofReal ‖⟪∫ t : ℝ, freeSchrodinger n (-t) (F t), f⟫_ℂ‖
      ≤ ENNReal.ofReal (‖∫ t : ℝ, freeSchrodinger n (-t) (F t)‖ * ‖f‖) :=
        ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    _ = ENNReal.ofReal ‖∫ t : ℝ, freeSchrodinger n (-t) (F t)‖ * ENNReal.ofReal ‖f‖ :=
        ENNReal.ofReal_mul (norm_nonneg _)
    _ ≤ (ENNReal.ofReal (strichartzConst q) * mixedLpNorm (conjExpR q) (conjExpR r) F) *
          ENNReal.ofReal ‖f‖ := mul_le_mul_left hdual _
    _ = ENNReal.ofReal (strichartzConst q * ‖f‖) * mixedLpNorm (conjExpR q) (conjExpR r) F := by
        rw [ENNReal.ofReal_mul (strichartzConst_pos hadm).le]; ring

/-- **Inhomogeneous (retarded) Strichartz bilinear estimate**: for any admissible `(q, r)`
and `F, G ∈ L^{q'}_t L^{r'}_x`, `‖∬_{s ∈ uIcc 0 t} ⟨G(t), U(t-s) F(s)⟩ ds dt‖ ≤ C_q² ‖G‖ ‖F‖`. -/
theorem strichartz_inhomogeneous_bilinear {n : ℕ} {q r : ℝ}
    (hadm : IsSchrodingerAdmissible n q r)
    (F G : ℝ → L2 (Rn n))
    (hF_r' : ∀ s : ℝ, MemLp (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume)
    (hG_r' : ∀ t : ℝ, MemLp (G t : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume)
    (hF_m : Measurable (fun s : ℝ =>
      eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume))
    (hG_m : Measurable (fun t : ℝ =>
      eLpNorm (G t : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume)) :
    ∫⁻ t : ℝ, ∫⁻ s in Set.uIcc (0 : ℝ) t, ‖⟪G t, freeSchrodinger n (t - s) (F s)⟫_ℂ‖ₑ ≤
      ENNReal.ofReal (strichartzConst q ^ 2) *
        mixedLpNorm (conjExpR q) (conjExpR r) G *
        mixedLpNorm (conjExpR q) (conjExpR r) F := by
  set α : ℝ := 2 / q
  set r' : ℝ := conjExpR r
  have hα0 : 0 < α := admissible_alpha_pos hadm
  have hα1 : α < 1 := admissible_alpha_lt_one hadm
  have hα_eq : (n : ℝ) * (1 / 2 - 1 / r) = α := admissible_alpha hadm
  have hq_eq : 2 / α = q := by dsimp only [α]; field_simp [show q ≠ 0 by linarith [hadm.1]]
  have hconst_eq : ∀ t s : ℝ,
      ENNReal.ofReal ((4 * Real.pi * |t - s|) ^ (-α)) =
        ENNReal.ofReal ((4 * Real.pi) ^ (-α)) * ENNReal.ofReal (|t - s| ^ (-α)) := fun t s => by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (abs_nonneg _)]
  calc _ ≤ ∫⁻ t : ℝ, ∫⁻ s : ℝ, ‖⟪G t, freeSchrodinger n (t - s) (F s)⟫_ℂ‖ₑ :=
          lintegral_mono fun t => setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ t : ℝ, ∫⁻ s : ℝ,
          eLpNorm (G t : Rn n → ℂ) (ENNReal.ofReal r') volume *
          ENNReal.ofReal ((4 * Real.pi * |t - s|) ^ (-α)) *
          eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal r') volume := by
        refine lintegral_mono fun t => ?_
        have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
          rw [ae_iff]; push Not; exact measure_singleton t
        refine lintegral_mono_ae (hne.mono fun s hs => ?_)
        have hdisp := freeSchrodinger_bilinear_disp n (sub_ne_zero.mpr hs.symm) hadm.2.1
          (F s) (G t) (hF_r' s) (hG_r' t)
        rw [show -(n : ℝ) * (1 / 2 - 1 / r) = -α by linarith [hα_eq]] at hdisp
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hdisp).trans_eq ?_
        unfold lpNormR
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal (hF_r' s).eLpNorm_lt_top.ne,
          ENNReal.ofReal_toReal (hG_r' t).eLpNorm_lt_top.ne]
        ring
    _ = ENNReal.ofReal ((4 * Real.pi) ^ (-α)) *
          ∫⁻ t : ℝ, ∫⁻ s : ℝ,
            eLpNorm (G t : Rn n → ℂ) (ENNReal.ofReal r') volume *
            ENNReal.ofReal (|t - s| ^ (-α)) *
            eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal r') volume := by
        simp_rw [hconst_eq, show ∀ a b c d : ℝ≥0∞, a * (b * c) * d = b * (a * c * d) by
          intros; ring, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-α)) *
          (ENNReal.ofReal (hlsConst α) *
            mixedLpNorm (conjExpR q) (conjExpR r) G *
            mixedLpNorm (conjExpR q) (conjExpR r) F) := by
        have hhls := hls_1d_symmetric hα0 hα1 hG_m hF_m
        rw [hq_eq] at hhls
        exact mul_le_mul_right hhls _
    _ = ENNReal.ofReal (strichartzConst q ^ 2) *
          mixedLpNorm (conjExpR q) (conjExpR r) G *
          mixedLpNorm (conjExpR q) (conjExpR r) F := by
        rw [strichartzConst_sq hadm, ENNReal.ofReal_mul (hlsConst_pos hα0 hα1).le]; ring

/-- **Free Schrödinger dispersion and non-endpoint Strichartz estimates**
(Lecture 7 capstone, `thm:q2-free-schrodinger-strichartz`). -/
theorem thm_free_schrodinger_strichartz (n : ℕ) :
    (∀ (t : ℝ) (f : L2 (Rn n)), ‖freeSchrodinger n t f‖ = ‖f‖) ∧
    (∀ {t : ℝ}, t ≠ 0 → ∀ (f : L2 (Rn n)), Integrable (f : Rn n → ℂ) volume →
      (freeSchrodinger n t f : Rn n → ℂ) =ᵐ[volume]
        fun x => ∫ y : Rn n, fresnelKernel n t (x - y) * f y) ∧
    (∀ {t r : ℝ}, t ≠ 0 → 2 ≤ r → ∀ (f : L2 (Rn n)),
      MemLp (f : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume →
      eLpNorm (freeSchrodinger n t f : Rn n → ℂ) (ENNReal.ofReal r) volume ≤
        ENNReal.ofReal ((4 * Real.pi * |t|) ^ (-(n : ℝ) * (1 / 2 - 1 / r))) *
          eLpNorm (f : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) ∧
    (∀ {q r : ℝ}, IsSchrodingerAdmissible n q r →
      (∀ (F : ℝ → L2 (Rn n)), Integrable F volume →
        (∀ s : ℝ, MemLp (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) →
        Measurable (fun s : ℝ =>
          eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) →
        (∫⁻ s : ℝ,
          (eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) ^ conjExpR q) < ∞ →
        ENNReal.ofReal ‖∫ s : ℝ, freeSchrodinger n (-s) (F s)‖ ≤
          ENNReal.ofReal (strichartzConst q) * mixedLpNorm (conjExpR q) (conjExpR r) F) ∧
      (∀ (f : L2 (Rn n)) (F : ℝ → L2 (Rn n)), Integrable F volume →
        (∀ s : ℝ, MemLp (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) →
        Measurable (fun s : ℝ =>
          eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) →
        (∫⁻ s : ℝ,
          (eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) ^ conjExpR q) < ∞ →
        ENNReal.ofReal ‖∫ t : ℝ, ⟪F t, freeSchrodinger n t f⟫_ℂ‖ ≤
          ENNReal.ofReal (strichartzConst q * ‖f‖) * mixedLpNorm (conjExpR q) (conjExpR r) F) ∧
      (∀ (F G : ℝ → L2 (Rn n)),
        (∀ s : ℝ, MemLp (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) →
        (∀ t : ℝ, MemLp (G t : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) →
        Measurable (fun s : ℝ =>
          eLpNorm (F s : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) →
        Measurable (fun t : ℝ =>
          eLpNorm (G t : Rn n → ℂ) (ENNReal.ofReal (conjExpR r)) volume) →
        ∫⁻ t : ℝ, ∫⁻ s in Set.uIcc (0 : ℝ) t, ‖⟪G t, freeSchrodinger n (t - s) (F s)⟫_ℂ‖ₑ ≤
          ENNReal.ofReal (strichartzConst q ^ 2) *
            mixedLpNorm (conjExpR q) (conjExpR r) G *
            mixedLpNorm (conjExpR q) (conjExpR r) F)) :=
  ⟨fun t f => (freeSchrodinger n t).norm_map f,
   fun ht f hf1 => freeSchrodinger_fresnel_kernel_L1 n ht f hf1,
   fun ht hr f hf => freeSchrodinger_disp_Lr n ht hr f hf,
   fun hadm => ⟨fun _ hFi hFr' hFm hFq' => strichartz_dual hadm _ hFi hFr' hFm hFq',
    fun _ _ hFi hFr' hFm hFq' => strichartz_homogeneous_dual hadm _ _ hFi hFr' hFm hFq',
    fun _ _ hFr' hGr' hFm hGm => strichartz_inhomogeneous_bilinear hadm _ _ hFr' hGr' hFm hGm⟩⟩
end Strichartz
end BotgeQuantum2Lean.Dynamics
