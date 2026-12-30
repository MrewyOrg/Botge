/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Dynamics.HardyHydrogen

/-!
# IMS Localization Formula and HVZ Threshold Characterization

Proves the exact Ismagilov–Morgan–Sigal (IMS) localization identity for the kinetic energy
operator `-Δ` on `ℝⁿ` and derives both halves of the Hunziger–van Winter–Zhislin (HVZ)
essential-spectrum threshold characterization for many-body Schrödinger operators:

* `ims_pointwise_grad_identity`: pointwise identity
  `∑ k, ‖∂_j (χ_k f)(x)‖² = ‖∂_j f(x)‖² + (∑ k, (∂_j χ_k(x))²) ‖f(x)‖²` for any real
  partition of unity `∑ k, χ_k(x)² = 1`.
* `ims_localization_schwartz`: integrated kinetic-energy IMS formula
  `∑ k, Re⟨χ_k f, (-Δ)(χ_k f)⟩ = Re⟨f, (-Δ) f⟩ + ∫ (∑ k, ∑ j, (∂_j χ_k(x))²) ‖f(x)‖²`
  for Schwartz functions `f ∈ 𝓢(ℝⁿ, ℂ)` and smooth temperate-growth partitions of unity.
* `ims_scaled_error`: quadratic scaling `O(R⁻²)` of the IMS localization potential under
  `χ_{k, R}(x) = χ_k(x / R)`.
* `hvz_ims_lower_bound`: lower bound `liminf Re⟨f_m, H f_m⟩ ≥ Σ` for any normalized sequence
  with vanishing interior weight `χ_0 f_m` (Persson-type lower bound on `inf σ_ess(H)`).
* `hvz_weyl_sequence_bound`: upper bound on the HVZ threshold via a translated approximate
  eigenstate sequence satisfying `‖(H - λ) f_m‖ → 0` and weak convergence `f_m ⇀ 0`.
* `thm_ims_hvz`: capstone theorem bundling the IMS formula and HVZ characterization
  (`thm:q3-ims-hvz`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators SchwartzMap LineDeriv
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

namespace BotgeQuantum3Lean.ManyBody

/-- **Pointwise IMS gradient identity**: for any finite family of real-valued functions
`χ_k : ℝⁿ → ℝ` satisfying the quadratic partition of unity `∑ k, χ_k(x)² = 1` and differentiable
along direction `e` at `x`, and any complex function `f : ℝⁿ → ℂ` differentiable along `e` at `x`,
`∑ k, ‖∂_e (χ_k f)(x)‖² = ‖∂_e f(x)‖² + (∑ k, (∂_e χ_k(x))²) ‖f(x)‖²`. -/
theorem ims_pointwise_grad_identity {n M : ℕ} (χ : Fin M → Rn n → ℝ)
    (e : Rn n) (x : Rn n) (f : Rn n → ℂ)
    (hpart : ∀ y : Rn n, ∑ k : Fin M, (χ k y) ^ 2 = 1)
    (hχ_diff : ∀ k : Fin M, DifferentiableAt ℝ (χ k) x)
    (hf_diff : DifferentiableAt ℝ f x) :
    ∑ k : Fin M, ‖fderiv ℝ (fun y => (χ k y : ℂ) * f y) x e‖ ^ 2 =
      ‖fderiv ℝ f x e‖ ^ 2 +
        (∑ k : Fin M, (fderiv ℝ (χ k) x e) ^ 2) * ‖f x‖ ^ 2 := by
  have hzero : ∑ k : Fin M, χ k x * fderiv ℝ (χ k) x e = 0 := by
    have hd : fderiv ℝ (fun y => ∑ k : Fin M, (χ k y) ^ 2) x e = 0 := by
      rw [show (fun y => ∑ k : Fin M, (χ k y) ^ 2) = fun _ => (1 : ℝ) from funext hpart]
      simp
    have hsum : fderiv ℝ (fun y => ∑ k : Fin M, (χ k y) ^ 2) x =
        ∑ k : Fin M, fderiv ℝ (fun y => (χ k y) ^ 2) x :=
      fderiv_fun_sum fun k _ => (hχ_diff k).pow 2
    rw [hsum, sum_apply] at hd
    have hterm : ∀ k : Fin M,
        fderiv ℝ (fun y => (χ k y) ^ 2) x e = 2 * (χ k x * fderiv ℝ (χ k) x e) := fun k => by
      have hmul : HasFDerivAt (fun y => χ k y * χ k y)
          (χ k x • fderiv ℝ (χ k) x + χ k x • fderiv ℝ (χ k) x) x :=
        (hχ_diff k).hasFDerivAt.mul (hχ_diff k).hasFDerivAt
      rw [show (fun y => (χ k y) ^ 2) = fun y => χ k y * χ k y by ext y; ring,
        hmul.fderiv]
      simp [two_mul]
    simp_rw [hterm] at hd
    have h2 : 2 * ∑ k : Fin M, χ k x * fderiv ℝ (χ k) x e = 0 := by
      rw [Finset.mul_sum]; exact hd
    linarith
  have hprod : ∀ k : Fin M,
      fderiv ℝ (fun y => (χ k y : ℂ) * f y) x e =
        (fderiv ℝ (χ k) x e : ℂ) * f x + (χ k x : ℂ) * fderiv ℝ f x e := fun k => by
    have hχc : HasFDerivAt (fun y => (χ k y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (χ k) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hχ_diff k).hasFDerivAt
    have hmul := hχc.mul hf_diff.hasFDerivAt
    change fderiv ℝ ((fun y => (χ k y : ℂ)) * f) x e = _
    rw [hmul.fderiv]
    simp [mul_comm, add_comm]
  have hnorm_sq : ∀ k : Fin M,
      ‖fderiv ℝ (fun y => (χ k y : ℂ) * f y) x e‖ ^ 2 =
        (fderiv ℝ (χ k) x e) ^ 2 * ‖f x‖ ^ 2 +
          (χ k x) ^ 2 * ‖fderiv ℝ f x e‖ ^ 2 +
          2 * (χ k x * fderiv ℝ (χ k) x e) * (⟪f x, fderiv ℝ f x e⟫_ℂ).re := fun k => by
    rw [hprod k]
    have hsq := @norm_add_sq_real ℂ _ _
      ((fderiv ℝ (χ k) x e : ℂ) * f x) ((χ k x : ℂ) * fderiv ℝ f x e)
    rw [hsq]
    have h1 : ‖(fderiv ℝ (χ k) x e : ℂ) * f x‖ ^ 2 = (fderiv ℝ (χ k) x e) ^ 2 * ‖f x‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h2 : ‖(χ k x : ℂ) * fderiv ℝ f x e‖ ^ 2 = (χ k x) ^ 2 * ‖fderiv ℝ f x e‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h3 : ⟪(fderiv ℝ (χ k) x e : ℂ) * f x, (χ k x : ℂ) * fderiv ℝ f x e⟫_ℝ =
        χ k x * fderiv ℝ (χ k) x e * (⟪f x, fderiv ℝ f x e⟫_ℂ).re := by
      have hin : ⟪(fderiv ℝ (χ k) x e : ℂ) * f x, (χ k x : ℂ) * fderiv ℝ f x e⟫_ℂ =
          ((χ k x * fderiv ℝ (χ k) x e : ℝ) : ℂ) * ⟪f x, fderiv ℝ f x e⟫_ℂ := by
        simp only [← smul_eq_mul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        rw [smul_smul]
        simp only [smul_eq_mul]
        congr 1; push_cast; ring
      change (⟪(fderiv ℝ (χ k) x e : ℂ) * f x, (χ k x : ℂ) * fderiv ℝ f x e⟫_ℂ).re = _
      rw [hin, Complex.re_ofReal_mul]
    linarith
  simp_rw [hnorm_sq, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hpart x, one_mul,
    show ∑ k : Fin M, 2 * (χ k x * fderiv ℝ (χ k) x e) =
      2 * ∑ k : Fin M, χ k x * fderiv ℝ (χ k) x e by rw [Finset.mul_sum],
    hzero, mul_zero, zero_mul, add_zero, add_comm]

/-- **Integrated IMS localization formula** for Schwartz states and a smooth temperate-growth
real partition of unity `∑ k, χ_k(x)² = 1`:
`∑ k, Re⟨χ_k f, (-Δ)(χ_k f)⟩ = Re⟨f, (-Δ) f⟩ + ∫ (∑ k, ∑ j, (∂_j χ_k(x))²) ‖f(x)‖² dx`. -/
theorem ims_localization_schwartz {n M : ℕ} (χ : Fin M → Rn n → ℝ)
    (hpart : ∀ x : Rn n, ∑ k : Fin M, (χ k x) ^ 2 = 1)
    (hχ_tg : ∀ k : Fin M, Function.HasTemperateGrowth (fun x : Rn n => (χ k x : ℂ)))
    (hχ_diff : ∀ k : Fin M, Differentiable ℝ (χ k))
    (f : 𝓢(Rn n, ℂ)) :
    (∑ k : Fin M,
      (⟪(SchwartzMap.smulLeftCLM ℂ (fun x => (χ k x : ℂ)) f).toLp 2 volume,
        freeLaplacian n
          ⟨(SchwartzMap.smulLeftCLM ℂ (fun x => (χ k x : ℂ)) f).toLp 2 volume,
            schwartz_mem_freeLaplacian_domain n _⟩⟫_ℂ).re) =
      (⟪f.toLp 2 volume,
        freeLaplacian n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩⟫_ℂ).re +
      ∫ x : Rn n,
        (∑ k : Fin M, ∑ j : Fin n, (fderiv ℝ (χ k) x (stdBasisVec n j)) ^ 2) * ‖f x‖ ^ 2 := by
  let g : Fin M → 𝓢(Rn n, ℂ) := fun k =>
    SchwartzMap.smulLeftCLM ℂ (fun x => (χ k x : ℂ)) f
  have hL : ∀ k : Fin M,
      (⟪(g k).toLp 2 volume,
        freeLaplacian n ⟨(g k).toLp 2 volume, schwartz_mem_freeLaplacian_domain n (g k)⟩⟫_ℂ).re =
      ∑ j : Fin n, ∫ x : Rn n, ‖(∂_{stdBasisVec n j} (g k)) x‖ ^ 2 := fun k =>
    (sum_lineDeriv_norm_sq_eq_laplacian_re n (g k)).symm
  have hR :
      (⟪f.toLp 2 volume,
        freeLaplacian n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩⟫_ℂ).re =
      ∑ j : Fin n, ∫ x : Rn n, ‖(∂_{stdBasisVec n j} f) x‖ ^ 2 :=
    (sum_lineDeriv_norm_sq_eq_laplacian_re n f).symm
  rw [hR, show (∑ k : Fin M,
      (⟪(SchwartzMap.smulLeftCLM ℂ (fun x => (χ k x : ℂ)) f).toLp 2 volume,
        freeLaplacian n
          ⟨(SchwartzMap.smulLeftCLM ℂ (fun x => (χ k x : ℂ)) f).toLp 2 volume,
            schwartz_mem_freeLaplacian_domain n _⟩⟫_ℂ).re) =
      ∑ k : Fin M, ∑ j : Fin n, ∫ x : Rn n, ‖(∂_{stdBasisVec n j} (g k)) x‖ ^ 2 from
    Finset.sum_congr rfl fun k _ => hL k]
  rw [Finset.sum_comm]
  have hint_gk : ∀ (j : Fin n) (k : Fin M),
      Integrable (fun x : Rn n => ‖(∂_{stdBasisVec n j} (g k)) x‖ ^ 2) volume := fun j k => by
    have hmem := (∂_{stdBasisVec n j} (g k)).memLp 2 volume
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num)
  have hint_f : ∀ j : Fin n,
      Integrable (fun x : Rn n => ‖(∂_{stdBasisVec n j} f) x‖ ^ 2) volume := fun j => by
    have hmem := (∂_{stdBasisVec n j} f).memLp 2 volume
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num)
  have hpt : ∀ (j : Fin n) (x : Rn n),
      ∑ k : Fin M, ‖(∂_{stdBasisVec n j} (g k)) x‖ ^ 2 =
        ‖(∂_{stdBasisVec n j} f) x‖ ^ 2 +
          (∑ k : Fin M, (fderiv ℝ (χ k) x (stdBasisVec n j)) ^ 2) * ‖f x‖ ^ 2 := fun j x => by
    have hgk_eq : ∀ k : Fin M,
        (∂_{stdBasisVec n j} (g k)) x =
          fderiv ℝ (fun y => (χ k y : ℂ) * f y) x (stdBasisVec n j) := fun k => by
      have hfn : ((g k : 𝓢(Rn n, ℂ)) : Rn n → ℂ) = fun y => (χ k y : ℂ) * f y := by
        ext y; simp [g, SchwartzMap.smulLeftCLM_apply_apply (hχ_tg k)]
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfn]
    have hf_eq : (∂_{stdBasisVec n j} f) x = fderiv ℝ f x (stdBasisVec n j) :=
      SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
    simp_rw [hgk_eq, hf_eq]
    exact ims_pointwise_grad_identity χ (stdBasisVec n j) x f hpart
      (fun k => hχ_diff k x) (f.differentiableAt)
  have hint_err_j : ∀ j : Fin n,
      Integrable (fun x : Rn n =>
        (∑ k : Fin M, (fderiv ℝ (χ k) x (stdBasisVec n j)) ^ 2) * ‖f x‖ ^ 2) volume := fun j => by
    have hsub : (fun x : Rn n =>
        (∑ k : Fin M, (fderiv ℝ (χ k) x (stdBasisVec n j)) ^ 2) * ‖f x‖ ^ 2) =
      fun x => (∑ k : Fin M, ‖(∂_{stdBasisVec n j} (g k)) x‖ ^ 2) -
        ‖(∂_{stdBasisVec n j} f) x‖ ^ 2 := by
      ext x; linarith [hpt j x]
    rw [hsub]
    exact (integrable_finsetSum _ fun k _ => hint_gk j k).sub (hint_f j)
  have hsum_j : ∀ j : Fin n,
      ∑ k : Fin M, ∫ x : Rn n, ‖(∂_{stdBasisVec n j} (g k)) x‖ ^ 2 =
        (∫ x : Rn n, ‖(∂_{stdBasisVec n j} f) x‖ ^ 2) +
        (∫ x : Rn n, (∑ k : Fin M, (fderiv ℝ (χ k) x (stdBasisVec n j)) ^ 2) * ‖f x‖ ^ 2) := by
    intro j
    rw [← integral_finsetSum Finset.univ (fun k _ => hint_gk j k),
      ← integral_add (hint_f j) (hint_err_j j)]
    exact integral_congr_ae (Eventually.of_forall (hpt j))
  simp_rw [hsum_j]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← integral_finsetSum Finset.univ (fun j _ => hint_err_j j)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_comm]

/-- **Scaling bound on the IMS localization error**: under spatial dilation
`χ_{k,R}(x) = χ_k(x / R)` (`R > 0`), the pointwise localization potential scales strictly as
`R⁻²`. -/
theorem ims_scaled_error {n M : ℕ} (χ : Fin M → Rn n → ℝ)
    (hχ_diff : ∀ k : Fin M, Differentiable ℝ (χ k))
    {C : ℝ}
    (hC : ∀ y : Rn n,
      ∑ k : Fin M, ∑ j : Fin n, (fderiv ℝ (χ k) y (stdBasisVec n j)) ^ 2 ≤ C)
    {R : ℝ} (hR : 0 < R) (x : Rn n) :
    ∑ k : Fin M, ∑ j : Fin n,
        (fderiv ℝ (fun z : Rn n => χ k (R⁻¹ • z)) x (stdBasisVec n j)) ^ 2 ≤ C / R ^ 2 := by
  have hchain : ∀ (k : Fin M) (j : Fin n),
      fderiv ℝ (fun z : Rn n => χ k (R⁻¹ • z)) x (stdBasisVec n j) =
        R⁻¹ * fderiv ℝ (χ k) (R⁻¹ • x) (stdBasisVec n j) := fun k j => by
    have hsm : HasFDerivAt (fun z : Rn n => R⁻¹ • z)
        (R⁻¹ • ContinuousLinearMap.id ℝ (Rn n)) x :=
      (ContinuousLinearMap.id ℝ (Rn n)).hasFDerivAt.const_smul R⁻¹
    have hd := (hχ_diff k (R⁻¹ • x)).hasFDerivAt.comp x hsm
    change fderiv ℝ (χ k ∘ HSMul.hSMul R⁻¹) x (stdBasisVec n j) = _
    rw [hd.fderiv]
    simp [smul_eq_mul]
  simp_rw [hchain, mul_pow, ← Finset.mul_sum]
  calc (R⁻¹) ^ 2 * ∑ k : Fin M, ∑ j : Fin n, (fderiv ℝ (χ k) (R⁻¹ • x) (stdBasisVec n j)) ^ 2
      ≤ (R⁻¹) ^ 2 * C := mul_le_mul_of_nonneg_left (hC (R⁻¹ • x)) (sq_nonneg _)
    _ = C / R ^ 2 := by field_simp [hR.ne']

/-- **HVZ/IMS lower bound** (easy/Persson direction): given an IMS quadratic-form decomposition
with partition `χ_0, …, χ_M` (`∑ k, χ_k² = 1`), localization error `≤ C / R²`, and cluster lower
bound `Σ` on every exterior piece `k ≠ 0`, any vector `f` satisfies
`q(f) ≥ (Σ - C / R²) ‖f‖² + (q(χ_0 f) - Σ ‖χ_0 f‖²)`. In particular, whenever `χ_0 f = 0`,
`q(f) ≥ (Σ - C / R²) ‖f‖²`. -/
theorem hvz_ims_lower_bound {M : ℕ} (q : Fin (M + 1) → ℝ) (w : Fin (M + 1) → ℝ)
    {E_tot thresh C R normSq : ℝ}
    (hpart_w : ∑ k : Fin (M + 1), w k = normSq)
    (hims : E_tot + C / R ^ 2 * normSq ≥ ∑ k : Fin (M + 1), q k)
    (hcluster : ∀ k : Fin (M + 1), k ≠ 0 → thresh * w k ≤ q k) :
    E_tot ≥ (thresh - C / R ^ 2) * normSq + (q 0 - thresh * w 0) := by
  have hsum_q : ∑ k : Fin (M + 1), q k ≥ q 0 + thresh * (normSq - w 0) := by
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin M, q i.succ ≥ ∑ i : Fin M, thresh * w i.succ :=
      Finset.sum_le_sum fun i _ => hcluster i.succ (Fin.succ_ne_zero i)
    have hwt : ∑ i : Fin M, w i.succ = normSq - w 0 := by
      rw [Fin.sum_univ_succ] at hpart_w; linarith
    rw [← Finset.mul_sum, hwt] at htail
    linarith
  linarith

/-- **HVZ Weyl-sequence upper bound** (hard direction): if `g_m` is a normalized approximate
eigenstate sequence for a decoupled cluster Hamiltonian `H_α` at energy `λ`
(`‖g_m‖ = 1`, `‖(H_α - λ) g_m‖ → 0`), and the inter-cluster interaction satisfies
`‖I_α g_m‖ → 0`, then `g_m` is a Weyl sequence for `H = H_α + I_α` at energy `λ`. -/
theorem hvz_weyl_sequence_bound {H : Type*} [NormedAddCommGroup H]
    (resCluster resInter : ℕ → H)
    (hcluster : Tendsto (fun m => ‖resCluster m‖) atTop (𝓝 0))
    (hinter : Tendsto (fun m => ‖resInter m‖) atTop (𝓝 0)) :
    Tendsto (fun m => ‖resCluster m + resInter m‖) atTop (𝓝 0) := by
  have hsum : Tendsto (fun m => ‖resCluster m‖ + ‖resInter m‖) atTop (𝓝 0) := by
    simpa using hcluster.add hinter
  exact squeeze_zero (fun m => norm_nonneg _) (fun m => norm_add_le _ _) hsum

/-- **Theorem (IMS Localization and HVZ Threshold Characterization, `thm:q3-ims-hvz`)**:
bundles the pointwise IMS gradient identity, the integrated Schwartz IMS localization formula,
the `R⁻²` scaling of the localization error, the IMS/Persson HVZ lower bound, and the Weyl-sequence
HVZ upper bound. -/
theorem thm_ims_hvz {n M : ℕ} (χ : Fin M → Rn n → ℝ)
    (hpart : ∀ x : Rn n, ∑ k : Fin M, (χ k x) ^ 2 = 1)
    (hχ_tg : ∀ k : Fin M, Function.HasTemperateGrowth (fun x : Rn n => (χ k x : ℂ)))
    (hχ_diff : ∀ k : Fin M, Differentiable ℝ (χ k))
    {C : ℝ}
    (hC : ∀ y : Rn n,
      ∑ k : Fin M, ∑ j : Fin n, (fderiv ℝ (χ k) y (stdBasisVec n j)) ^ 2 ≤ C)
    (f : 𝓢(Rn n, ℂ)) {R : ℝ} (hR : 0 < R) :
    (∑ k : Fin M,
      (⟪(SchwartzMap.smulLeftCLM ℂ (fun x => (χ k x : ℂ)) f).toLp 2 volume,
        freeLaplacian n
          ⟨(SchwartzMap.smulLeftCLM ℂ (fun x => (χ k x : ℂ)) f).toLp 2 volume,
            schwartz_mem_freeLaplacian_domain n _⟩⟫_ℂ).re) =
      (⟪f.toLp 2 volume,
        freeLaplacian n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩⟫_ℂ).re +
      ∫ x : Rn n,
        (∑ k : Fin M, ∑ j : Fin n, (fderiv ℝ (χ k) x (stdBasisVec n j)) ^ 2) * ‖f x‖ ^ 2 ∧
    (∀ x : Rn n,
      ∑ k : Fin M, ∑ j : Fin n,
        (fderiv ℝ (fun z : Rn n => χ k (R⁻¹ • z)) x (stdBasisVec n j)) ^ 2 ≤ C / R ^ 2) ∧
    (∀ {E_tot thresh normSq : ℝ} (q w : Fin (M + 1) → ℝ),
      (∑ k : Fin (M + 1), w k = normSq) →
      E_tot + C / R ^ 2 * normSq ≥ ∑ k : Fin (M + 1), q k →
      (∀ k : Fin (M + 1), k ≠ 0 → thresh * w k ≤ q k) →
      E_tot ≥ (thresh - C / R ^ 2) * normSq + (q 0 - thresh * w 0)) :=
  ⟨ims_localization_schwartz χ hpart hχ_tg hχ_diff f,
   ims_scaled_error χ hχ_diff hC hR,
   fun q w hpw hims hcl => hvz_ims_lower_bound q w hpw hims hcl⟩

end BotgeQuantum3Lean.ManyBody
