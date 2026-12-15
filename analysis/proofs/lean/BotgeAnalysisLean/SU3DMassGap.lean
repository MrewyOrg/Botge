/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3DAreaLaw
public import BotgeAnalysisLean.SU3DTransferTrace

/-!
# D-Dimensional Strong-Coupling Glueball Correlator Clustering (`thm:su3d-glueball-gap`)

Proves the strong-coupling connected inverse-Boltzmann two-plaquette correlator
exponential decay `|⟨O_{p₁} O_{p₂}⟩_c| ≤ e · exp(-m_G(D, β) · dist(t₁, t₂))` for
`5 * plaqMaxDeg D * exp(1/2) * η(β) < 1`, where
`m_G(D, β) = -4 log (5 * plaqMaxDeg D * exp(1/2) * η(β))`, via cluster inclusion-exclusion,
`temporal_slab_card_ge_girth` (`≥ 4` plaquettes per crossed temporal slab), and tilted
Kotecký–Preiss bounds (`kotecky_preiss_connected_decay`), together with asymptotic growth
`m_G(D, β) → ∞` as `β → 0⁺`, and the general OS effective-mass bound
`su3d_os_effective_mass_ge_decay_rate`.

`m_G` is a lower bound on the clustering rate of the single observable `O_p`, not a mass gap:
nothing here proves a spectral gap of the transfer operator, and
`su3d_os_effective_mass_ge_decay_rate` only relates a decay rate assumed for some state to that
state's effective masses.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped InnerProductSpace

/-! ### Strong-Coupling Clustering-Rate Lower Bound -/

/-- Strong-coupling lower bound on the clustering rate of the inverse-Boltzmann plaquette
correlator in `D` dimensions (`D ≥ 3`), not a bound on a glueball mass:
`m_G(D, β) = -4 log(5 · Δ_D · e^{1/2} · η(β))`, matching the `4`-plaquette temporal slab
girth lower bound of a closed non-dangling surface (`temporal_slab_card_ge_girth`). -/
noncomputable def su3dGlueballGapLB (D : ℕ) (β : ℝ) : ℝ :=
  -4 * Real.log (5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β)

theorem su3dGlueballGapLB_pos {D : ℕ} (hD : 3 ≤ D) {β : ℝ} (hβ : 0 < β)
    (hstrong : 5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1) :
    0 < su3dGlueballGapLB D β := by
  have hΔge : 12 ≤ plaqMaxDeg D := by unfold plaqMaxDeg; omega
  have hΔpos : (0 : ℝ) < (plaqMaxDeg D : ℝ) := by exact_mod_cast (by omega : 0 < plaqMaxDeg D)
  have harg_pos : 0 < 5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β :=
    mul_pos (mul_pos (mul_pos (by norm_num) hΔpos) (Real.exp_pos _)) (su3dEta_pos_of_pos hβ)
  have hlog : Real.log (5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β) < 0 :=
    Real.log_neg harg_pos hstrong
  unfold su3dGlueballGapLB
  linarith

theorem tendsto_su3dGlueballGapLB_atTop {D : ℕ} (hD : 3 ≤ D) :
    Filter.Tendsto (su3dGlueballGapLB D) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hΔge : 12 ≤ plaqMaxDeg D := by unfold plaqMaxDeg; omega
  have hΔpos : (0 : ℝ) < (plaqMaxDeg D : ℝ) := by exact_mod_cast (by omega : 0 < plaqMaxDeg D)
  let c : ℝ := 5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2)
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := Real.log (1 + Real.exp (-M / 4) / c)
  have hδ : 0 < δ := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Set.Ioi (0 : ℝ) ∩ Metric.ball (0 : ℝ) δ,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hδ), fun β hβ => ?_⟩
  rcases hβ with ⟨hβ_pos, hβ_ball⟩
  have hβ_lt : β < δ := by
    have hdist : |β| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hβ_ball
    exact (le_abs_self β).trans_lt hdist
  have hexp_lt : Real.exp β < 1 + Real.exp (-M / 4) / c := by
    have hlt := Real.exp_strictMono hβ_lt
    simpa [δ, Real.exp_log (by positivity : (0 : ℝ) < 1 + Real.exp (-M / 4) / c)] using hlt
  have heta_pos : 0 < su3dEta β := su3dEta_pos_of_pos hβ_pos
  have heta_le : su3dEta β ≤ Real.exp β - 1 := su3dEta_le_exp_sub_one β
  have harg_pos : 0 < c * su3dEta β := mul_pos hc_pos heta_pos
  have harg_le : c * su3dEta β ≤ Real.exp (-M / 4) := by
    calc
      c * su3dEta β ≤ c * (Real.exp β - 1) := mul_le_mul_of_nonneg_left heta_le hc_pos.le
      _ ≤ c * (Real.exp (-M / 4) / c) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ = Real.exp (-M / 4) := mul_div_cancel₀ _ hc_pos.ne'
  have hlog : Real.log (c * su3dEta β) ≤ -M / 4 := by
    calc
      Real.log (c * su3dEta β) ≤ Real.log (Real.exp (-M / 4)) := Real.log_le_log harg_pos harg_le
      _ = -M / 4 := Real.log_exp _
  unfold su3dGlueballGapLB
  change M ≤ -4 * Real.log (c * su3dEta β)
  linarith

/-! ### Periodic Temporal Modular Distance and Connected Slab-Crossing Girth -/

/-- Periodic circular distance between time coordinates `t₁, t₂ : Fin n`. -/
def su3dTimeDist (n : ℕ) (t₁ t₂ : Fin n) : ℕ :=
  min ((t₂.1 + n - t₁.1) % n) ((t₁.1 + n - t₂.1) % n)

theorem su3dTimeDist_self (n : ℕ) (t : Fin n) : su3dTimeDist n t t = 0 := by
  unfold su3dTimeDist
  have h : (t.1 + n - t.1) % n = 0 := by
    rw [show t.1 + n - t.1 = n by omega, Nat.mod_self]
  simp

theorem su3dTimeDist_symm (n : ℕ) (t₁ t₂ : Fin n) :
    su3dTimeDist n t₁ t₂ = su3dTimeDist n t₂ t₁ := by
  unfold su3dTimeDist
  exact min_comm _ _

private theorem plaqLinks_time_dichotomy {D : ℕ} {L : Fin D → ℕ} (hD0 : 0 < D)
    (q : PlaqD D L) :
    let zeroFin : Fin D := ⟨0, hD0⟩
    ∀ e ∈ plaqLinks q,
      e.1 zeroFin = q.1 zeroFin ∨
        (q.2.1.1 = zeroFin ∧ e.1 zeroFin = finWrapSucc (q.1 zeroFin)) := by
  intro zeroFin e he
  rcases q with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  unfold plaqLinks at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  dsimp only at he ⊢
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · by_cases hμ : μ = zeroFin
    · refine Or.inr ⟨hμ, ?_⟩
      ext
      simp only [hμ, stepSucc_apply_same, finWrapSucc]
    · exact Or.inl (stepSucc_apply_ne x (fun h => hμ h.symm))
  · have hν : ν ≠ zeroFin := fun h => by
      have hlt : μ.1 < ν.1 := hμν
      have h0 : ν.1 = 0 := congrArg Fin.val h
      omega
    exact Or.inl (stepSucc_apply_ne x (fun h => hν h.symm))
  · exact Or.inl rfl

open scoped Classical in
private theorem temporal_slabs_crossing_card_ge {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D)
    (hL : ∀ α, 4 ≤ L α) {k : ℕ} {Λ : Finset (ClosedPolymerD D L)}
    (v : Fin (k + 1) → Λ)
    (hconn : IsConnectedEdges (incompatEdgeGraph (plaqPolyIncompat (D := D) (L := L))
      (fun i => (v i : ClosedPolymerD D L))))
    (p₁ p₂ : PlaqD D L) (_hp₁_sp : p₁.2.1.1 ≠ ⟨0, by omega⟩) (_hp₂_sp : p₂.2.1.1 ≠ ⟨0, by omega⟩)
    (i₀ j₀ : Fin (k + 1)) (hp₁ : p₁ ∈ (v i₀).1.1) (hp₂ : p₂ ∈ (v j₀).1.1) :
    4 * su3dTimeDist (L ⟨0, by omega⟩) (p₁.1 ⟨0, by omega⟩) (p₂.1 ⟨0, by omega⟩) ≤
      ∑ i : Fin (k + 1), (v i).1.1.card := by
  have hD0 : 0 < D := by omega
  let zeroFin : Fin D := ⟨0, hD0⟩
  let n : ℕ := L zeroFin
  have hn4 : 4 ≤ n := hL zeroFin
  let t₁ : Fin n := p₁.1 zeroFin
  let t₂ : Fin n := p₂.1 zeroFin
  by_cases ht12 : t₁ = t₂
  · change 4 * su3dTimeDist n t₁ t₂ ≤ _
    rw [ht12, su3dTimeDist_self, mul_zero]; exact Nat.zero_le _
  let P_all : Finset (PlaqD D L) := Finset.univ.biUnion fun i : Fin (k + 1) => (v i).1.1
  have hreach_all : Relation.ReflTransGen (restrictPlaqRel P_all) p₁ p₂ := by
    have hcomp : ∀ a : ClosedPolymerD D L, a.1 ⊆ P_all →
        ∀ r₁ ∈ a.1, ∀ r₂ ∈ a.1, Relation.ReflTransGen (restrictPlaqRel P_all) r₁ r₂ := by
      intro a ha_sub r₁ hr1 r₂ hr2
      have hc : Relation.ReflTransGen (restrictPlaqRel a.1) r₁ r₂ := a.2.2.1 r₁ hr1 r₂ hr2
      clear hr1 hr2
      induction hc with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail ⟨ha_sub h.1, ha_sub h.2.1, h.2.2⟩
    have hstep_adj : ∀ a b : Fin (k + 1), s(a, b) ∈ incompatEdgeGraph
        (plaqPolyIncompat (D := D) (L := L)) (fun i => (v i : ClosedPolymerD D L)) →
        ∀ r₁ ∈ (v a).1.1, ∀ r₂ ∈ (v b).1.1,
          Relation.ReflTransGen (restrictPlaqRel P_all) r₁ r₂ := by
      intro a b hab r₁ hr1 r₂ hr2
      have hinc := ((mem_incompatEdgeGraph_iff (plaqPolyIncompat_symm (D := D) (L := L))
        (fun i => (v i : ClosedPolymerD D L))).mp hab).2
      rcases hinc with ⟨q₁, hq1, q₂, hq2, hsh⟩
      have hsub_a : (v a).1.1 ⊆ P_all := fun x hx =>
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩
      have hsub_b : (v b).1.1 ⊆ P_all := fun x hx =>
        Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hx⟩
      have hc1 := hcomp (v a).1 hsub_a r₁ hr1 q₁ hq1
      have hc2 : Relation.ReflTransGen (restrictPlaqRel P_all) q₁ q₂ :=
        Relation.ReflTransGen.single ⟨hsub_a hq1, hsub_b hq2, hsh⟩
      have hc3 := hcomp (v b).1 hsub_b q₂ hq2 r₂ hr2
      exact (hc1.trans hc2).trans hc3
    have hreach_idx : ∀ u : Fin (k + 1),
        ∀ r₀ ∈ (v 0).1.1, ∀ ru ∈ (v u).1.1,
          Relation.ReflTransGen (restrictPlaqRel P_all) r₀ ru := by
      let E := incompatEdgeGraph (plaqPolyIncompat (D := D) (L := L))
        (fun i => (v i : ClosedPolymerD D L))
      have hbfs : ∀ d : ℕ, ∀ u ∈ bfsReach E d,
          ∀ r₀ ∈ (v 0).1.1, ∀ ru ∈ (v u).1.1,
            Relation.ReflTransGen (restrictPlaqRel P_all) r₀ ru := by
        intro d
        induction d with
        | zero =>
          intro u hu r₀ hr0 ru hru
          rw [bfsReach, Finset.mem_singleton] at hu
          subst hu
          have hsub0 : (v 0).1.1 ⊆ P_all := fun x hx =>
            Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hx⟩
          exact hcomp (v 0).1 hsub0 r₀ hr0 ru hru
        | succ d ih =>
          intro u hu r₀ hr0 ru hru
          rw [bfsReach, bfsStep, Finset.mem_union] at hu
          rcases hu with hu0 | hu1
          · exact ih u hu0 r₀ hr0 ru hru
          · rcases (Finset.mem_filter.mp hu1).2 with ⟨w, hw, hwe⟩
            rcases (v w).1.2.1 with ⟨rw_, hrw⟩
            exact (ih w hw r₀ hr0 rw_ hrw).trans (hstep_adj w u hwe rw_ hrw ru hru)
      intro u
      exact hbfs k u (hconn (Finset.mem_univ u))
    rcases (v 0).1.2.1 with ⟨r₀, hr₀⟩
    have h1 := relP_symm (hreach_idx i₀ r₀ hr₀ p₁ hp₁)
    have h2 := hreach_idx j₀ r₀ hr₀ p₂ hp₂
    exact h1.trans h2
  have hcut : ∀ A : Finset (Fin n), t₁ ∈ A → t₂ ∉ A →
      ∃ s : Fin n, (¬ (s ∈ A ↔ finWrapSucc s ∈ A)) ∧
        (temporalSlabPlaqs hD0 s P_all).Nonempty := by
    intro A ht1A ht2A
    by_contra hnone
    push Not at hnone
    have h_link_A : ∀ q ∈ P_all, ∀ e ∈ plaqLinks q,
        e.1 zeroFin ∈ A ↔ q.1 zeroFin ∈ A := by
      intro q hq e he
      rcases plaqLinks_time_dichotomy hD0 q e he with heq | ⟨hq0, heq⟩
      · rw [heq]
      · rw [heq]
        by_contra hnot
        exact absurd ⟨q, Finset.mem_filter.mpr ⟨hq, hq0, rfl⟩⟩
          (Finset.not_nonempty_iff_eq_empty.mpr (hnone (q.1 zeroFin) (by tauto)))
    have hstep_A : ∀ {a b : PlaqD D L}, restrictPlaqRel P_all a b →
        (a.1 zeroFin ∈ A ↔ b.1 zeroFin ∈ A) := by
      intro a b hab
      rcases hab.2.2 with ⟨e, he⟩
      rw [Finset.mem_inter] at he
      exact (h_link_A a hab.1 e he.1).symm.trans (h_link_A b hab.2.1 e he.2)
    have hwalk_A : ∀ {a b : PlaqD D L}, Relation.ReflTransGen (restrictPlaqRel P_all) a b →
        (a.1 zeroFin ∈ A ↔ b.1 zeroFin ∈ A) := by
      intro a b hw
      induction hw with
      | refl => rfl
      | tail _ hxy ih => exact ih.trans (hstep_A hxy)
    exact ht2A ((hwalk_A hreach_all).mp ht1A)
  let d_fwd : ℕ := (t₂.1 + n - t₁.1) % n
  let d_bwd : ℕ := (t₁.1 + n - t₂.1) % n
  have hd_add : d_fwd + d_bwd = n := by
    dsimp [d_fwd, d_bwd]
    have h1 := t₁.2
    have h2 := t₂.2
    by_cases hle : t₁.1 ≤ t₂.1
    · have hlt : t₁.1 < t₂.1 := lt_of_le_of_ne hle (fun h => ht12 (Fin.ext h))
      rw [show t₂.1 + n - t₁.1 = (t₂.1 - t₁.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), show t₁.1 + n - t₂.1 = t₁.1 + n - t₂.1 by rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · have hgt : t₂.1 < t₁.1 := Nat.lt_of_not_ge hle
      rw [show t₂.1 + n - t₁.1 = t₂.1 + n - t₁.1 by rfl, Nat.mod_eq_of_lt (by omega),
        show t₁.1 + n - t₂.1 = (t₁.1 - t₂.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
  have hd_fwd_pos : 0 < d_fwd := by
    dsimp [d_fwd]
    by_contra h0
    have hm : (t₂.1 + n - t₁.1) % n = 0 := by omega
    have h1 := t₁.2; have h2 := t₂.2
    by_cases hle : t₁.1 ≤ t₂.1
    · rw [show t₂.1 + n - t₁.1 = (t₂.1 - t₁.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hm
      exact ht12 (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt (by omega)] at hm
      omega
  have hd_bwd_pos : 0 < d_bwd := by
    dsimp [d_bwd]
    by_contra h0
    have hm : (t₁.1 + n - t₂.1) % n = 0 := by omega
    have h1 := t₁.2; have h2 := t₂.2
    by_cases hle : t₂.1 ≤ t₁.1
    · rw [show t₁.1 + n - t₂.1 = (t₁.1 - t₂.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hm
      exact ht12 (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt (by omega)] at hm
      omega
  let off : Fin n → ℕ := fun u => (u.1 + n - t₁.1) % n
  have hoff_lt : ∀ u : Fin n, off u < n := fun _ => Nat.mod_lt _ (by omega)
  have hoff_inj : Function.Injective off := by
    intro a b hab
    have ha := a.2; have hb := b.2; have ht := t₁.2
    dsimp [off] at hab
    by_cases hle_a : t₁.1 ≤ a.1 <;> by_cases hle_b : t₁.1 ≤ b.1
    · rw [show a.1 + n - t₁.1 = (a.1 - t₁.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),
        show b.1 + n - t₁.1 = (b.1 - t₁.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hab
      exact Fin.ext (by omega)
    · rw [show a.1 + n - t₁.1 = (a.1 - t₁.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
      omega
    · rw [Nat.mod_eq_of_lt (by omega),
        show b.1 + n - t₁.1 = (b.1 - t₁.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hab
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
      exact Fin.ext (by omega)
  have hoff_t1 : off t₁ = 0 := by
    dsimp [off]; rw [show t₁.1 + n - t₁.1 = n by omega, Nat.mod_self]
  have hoff_t2 : off t₂ = d_fwd := rfl
  have hoff_succ : ∀ r : Fin n, off (finWrapSucc r) = (off r + 1) % n := by
    intro r
    dsimp [off, finWrapSucc]
    have hr := r.2; have ht := t₁.2
    conv_rhs => rw [Nat.mod_add_mod]
    by_cases hr1 : r.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hr1]
      by_cases h1 : r.1 + 1 < t₁.1
      · rw [show r.1 + 1 + n - t₁.1 = (r.1 + n - t₁.1) + 1 by omega]
      · by_cases heq : r.1 + 1 = t₁.1
        · rw [show r.1 + 1 + n - t₁.1 = n by omega,
            show r.1 + n - t₁.1 + 1 = n by omega]
        · rw [show r.1 + 1 + n - t₁.1 = (r.1 + 1 - t₁.1) + n by omega,
            show r.1 + n - t₁.1 + 1 = (r.1 + 1 - t₁.1) + n by omega]
    · have hr_last : r.1 + 1 = n := by omega
      rw [hr_last, Nat.mod_self, Nat.zero_add,
        show r.1 + n - t₁.1 + 1 = (n - t₁.1) + n by omega, Nat.add_mod_right]
  have hpair_cut : ∀ j₁ : ℕ, j₁ < d_fwd → ∀ j₂ : ℕ, j₂ < d_bwd →
      ∃ s : Fin n, (off s = j₁ ∨ off s = d_fwd + j₂) ∧
        (temporalSlabPlaqs hD0 s P_all).Nonempty := by
    intro j₁ hj₁ j₂ hj₂
    let A : Finset (Fin n) := Finset.univ.filter fun u => off u ≤ j₁ ∨ d_fwd + j₂ < off u
    have ht1A : t₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by omega)⟩
    have ht2A : t₂ ∉ A := by
      rw [Finset.mem_filter, not_and, not_or]
      intro _
      rw [hoff_t2]
      omega
    rcases hcut A ht1A ht2A with ⟨s, hs_bd, hs_ne⟩
    refine ⟨s, ?_, hs_ne⟩
    by_contra hneither
    push Not at hneither
    apply hs_bd
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hoff_succ s]
    have hslt : off s < n := hoff_lt s
    by_cases hlast : off s + 1 = n
    · rw [hlast, Nat.mod_self]
      have h1 : d_fwd + j₂ < off s := by omega
      have h2 : (0 : ℕ) ≤ j₁ := Nat.zero_le _
      exact iff_of_true (Or.inr h1) (Or.inl h2)
    · rw [Nat.mod_eq_of_lt (by omega)]
      constructor <;> intro h <;> rcases h with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  let mkOff : ℕ → Fin n := fun m => ⟨(t₁.1 + m) % n, Nat.mod_lt _ (by omega)⟩
  have hoff_mkOff : ∀ m : ℕ, m < n → off (mkOff m) = m := by
    intro m hm
    dsimp [off, mkOff]
    have ht := t₁.2
    by_cases hmn : t₁.1 + m < n
    · rw [Nat.mod_eq_of_lt hmn, show t₁.1 + m + n - t₁.1 = m + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ t₁.1 + m),
        Nat.mod_eq_of_lt (by omega : t₁.1 + m - n < n),
        show t₁.1 + m - n + n - t₁.1 = m by omega, Nat.mod_eq_of_lt hm]
  let fwdSlabs : Finset (Fin n) := (Finset.range d_fwd).image mkOff
  let bwdSlabs : Finset (Fin n) :=
    (Finset.range d_bwd).image fun j => mkOff (d_fwd + j)
  have hfwd_card : fwdSlabs.card = d_fwd := by
    refine (Finset.card_image_of_injOn fun a ha b hb heq => ?_).trans (Finset.card_range d_fwd)
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have h1 := congrArg off heq
    rw [hoff_mkOff a (by omega), hoff_mkOff b (by omega)] at h1
    exact h1
  have hbwd_card : bwdSlabs.card = d_bwd := by
    refine (Finset.card_image_of_injOn fun a ha b hb heq => ?_).trans (Finset.card_range d_bwd)
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have h1 := congrArg off heq
    rw [hoff_mkOff (d_fwd + a) (by omega), hoff_mkOff (d_fwd + b) (by omega)] at h1
    omega
  have hex_hit : ∃ S : Finset (Fin n),
      su3dTimeDist n t₁ t₂ ≤ S.card ∧
        ∀ s ∈ S, (temporalSlabPlaqs hD0 s P_all).Nonempty := by
    by_cases hfwd : ∀ j₁ ∈ Finset.range d_fwd,
        (temporalSlabPlaqs hD0 (mkOff j₁) P_all).Nonempty
    · refine ⟨fwdSlabs, ?_, fun s hs => ?_⟩
      · rw [hfwd_card]; exact min_le_left _ _
      · rcases Finset.mem_image.mp hs with ⟨j₁, hj₁, rfl⟩
        exact hfwd j₁ hj₁
    · push Not at hfwd
      rcases hfwd with ⟨j₁, hj₁_mem, hj₁_empty⟩
      have hj₁ : j₁ < d_fwd := Finset.mem_range.mp hj₁_mem
      refine ⟨bwdSlabs, ?_, fun s hs => ?_⟩
      · rw [hbwd_card]; exact min_le_right _ _
      · rcases Finset.mem_image.mp hs with ⟨j₂, hj₂_mem, rfl⟩
        have hj₂ : j₂ < d_bwd := Finset.mem_range.mp hj₂_mem
        rcases hpair_cut j₁ hj₁ j₂ hj₂ with ⟨s', hs'_off, hs'_ne⟩
        rcases hs'_off with hs'1 | hs'2
        · exfalso
          have hs'_eq : s' = mkOff j₁ := hoff_inj (hs'1.trans (hoff_mkOff j₁ (by omega)).symm)
          rw [hs'_eq, hj₁_empty] at hs'_ne
          simp at hs'_ne
        · have hs'_eq : s' = mkOff (d_fwd + j₂) :=
            hoff_inj (hs'2.trans (hoff_mkOff (d_fwd + j₂) (by omega)).symm)
          exact hs'_eq ▸ hs'_ne
  rcases hex_hit with ⟨S, hS_dist, hS_hit⟩
  have hS_step : ∀ s ∈ S, 4 ≤ ∑ i : Fin (k + 1), (temporalSlabPlaqs hD0 s (v i).1.1).card := by
    intro s hs
    rcases hS_hit s hs with ⟨p, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_all, hp_t⟩
    rcases Finset.mem_biUnion.mp hp_all with ⟨i, _, hp_vi⟩
    have hne_vi : (temporalSlabPlaqs hD0 s (v i).1.1).Nonempty :=
      ⟨p, Finset.mem_filter.mpr ⟨hp_vi, hp_t⟩⟩
    have hg : 4 ≤ (temporalSlabPlaqs hD0 s (v i).1.1).card :=
      temporal_slab_card_ge_girth (by omega : 2 ≤ D) (fun μ _ => hL μ) s (v i).1.2.2.2 hne_vi
    exact hg.trans (Finset.single_le_sum (f := fun i => (temporalSlabPlaqs hD0 s (v i).1.1).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hsum_i : ∀ i : Fin (k + 1),
      ∑ s ∈ S, (temporalSlabPlaqs hD0 s (v i).1.1).card ≤ (v i).1.1.card := by
    intro i
    have hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
        Disjoint (temporalSlabPlaqs hD0 s₁ (v i).1.1)
          (temporalSlabPlaqs hD0 s₂ (v i).1.1) := by
      intro s₁ _ s₂ _ hne_s
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hne_s ((Finset.mem_filter.mp hq1).2.2.symm.trans (Finset.mem_filter.mp hq2).2.2)
    have hsub : S.biUnion (fun s => temporalSlabPlaqs hD0 s (v i).1.1) ⊆ (v i).1.1 :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  calc
    4 * su3dTimeDist n t₁ t₂ ≤ 4 * S.card := Nat.mul_le_mul_left 4 hS_dist
    _ = ∑ _s ∈ S, 4 := by simp [Nat.mul_comm]
    _ ≤ ∑ s ∈ S, ∑ i : Fin (k + 1), (temporalSlabPlaqs hD0 s (v i).1.1).card :=
          Finset.sum_le_sum hS_step
    _ = ∑ i : Fin (k + 1), ∑ s ∈ S, (temporalSlabPlaqs hD0 s (v i).1.1).card := Finset.sum_comm
    _ ≤ ∑ i : Fin (k + 1), (v i).1.1.card := Finset.sum_le_sum fun i _ => hsum_i i

/-! ### Inverse-Boltzmann Single-Plaquette Observable & Exact Cluster Expansion -/

/-- Inverse Boltzmann plaquette observable `O_p(U) = exp(-(β/3) Re Tr U_p) · z₁(β) =
`(1 + su3dPlaqFluct β U_p)⁻¹``. -/
noncomputable def plaqInvBoltzmann {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (p : PlaqD D L)
    (U : LinkConfigD D L) : ℝ :=
  Real.exp (-(β / 3) * (plaquetteD U p).mat.trace.re) * su3PlaqZ β

/-- Expectation `⟨O_p⟩` in `D`-dimensional `SU(3)` lattice gauge theory. -/
noncomputable def su3dPlaqInvExp {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (p : PlaqD D L) : ℝ :=
  (∫ U : LinkConfigD D L,
      plaqInvBoltzmann β p U * Real.exp (-wilsonActionD β U) ∂linkHaarD D L) /
    su3dPartitionZ (D := D) (L := L) β

/-- Two-point expectation `⟨O_{p₁} O_{p₂}⟩` in `D`-dimensional `SU(3)` lattice gauge theory. -/
noncomputable def su3dPlaqInvCorr₂ {D : ℕ} {L : Fin D → ℕ} (β : ℝ)
    (p₁ p₂ : PlaqD D L) : ℝ :=
  (∫ U : LinkConfigD D L,
      plaqInvBoltzmann β p₁ U * plaqInvBoltzmann β p₂ U * Real.exp (-wilsonActionD β U)
      ∂linkHaarD D L) /
    su3dPartitionZ (D := D) (L := L) β

private theorem continuous_plaqInvBoltzmann {D : ℕ} {L : Fin D → ℕ} (β : ℝ)
    (p : PlaqD D L) :
    Continuous (plaqInvBoltzmann (D := D) (L := L) β p) :=
  (Real.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_re.comp (SU3.continuous_trace.comp (continuous_plaquetteD p))))).mul
    continuous_const

private theorem plaqInvBoltzmann_mul_one_add {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (p : PlaqD D L)
    (U : LinkConfigD D L) :
    plaqInvBoltzmann β p U * (1 + su3dPlaqFluct β (plaquetteD U p)) = 1 := by
  have hz_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
  unfold plaqInvBoltzmann su3dPlaqFluct su3HaarPlaqWeight
  have h1 : 1 + (Real.exp ((β / 3) * (plaquetteD U p).mat.trace.re) / su3PlaqZ β - 1) =
      Real.exp ((β / 3) * (plaquetteD U p).mat.trace.re) / su3PlaqZ β := by ring
  rw [h1]
  have h2 : Real.exp (-(β / 3) * (plaquetteD U p).mat.trace.re) * su3PlaqZ β *
      (Real.exp ((β / 3) * (plaquetteD U p).mat.trace.re) / su3PlaqZ β) =
      (Real.exp (-(β / 3) * (plaquetteD U p).mat.trace.re) *
        Real.exp ((β / 3) * (plaquetteD U p).mat.trace.re)) := by
    field_simp [hz_pos.ne']
  rw [h2, ← Real.exp_add]
  simp

private theorem wilsonWeight_div_su3PlaqZ_eq {D : ℕ} {L : Fin D → ℕ} (β : ℝ)
    (U : LinkConfigD D L) :
    Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) /
        su3PlaqZ β ^ Fintype.card (PlaqD D L) =
      ∏ q : PlaqD D L, (1 + su3dPlaqFluct β (plaquetteD U q)) := by
  have hact : -wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ) =
      ∑ q : PlaqD D L, (β / 3) * (plaquetteD U q).mat.trace.re := by
    unfold wilsonActionD
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [hact, Real.exp_sum, ← Finset.card_univ (α := PlaqD D L),
    ← Finset.prod_const (b := su3PlaqZ β) (s := Finset.univ), ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  unfold su3dPlaqFluct su3HaarPlaqWeight
  ring

open scoped Classical in
private theorem su3dPlaqInvExp_eq_polymerZ_div {D : ℕ} {L : Fin D → ℕ} (hL : ∀ α, 2 ≤ L α)
    (β : ℝ) (p : PlaqD D L) :
    su3dPlaqInvExp β p =
      polymerZ (plaqPolyIncompat (D := D) (L := L)) (su3dPolymerActivity β)
        ((closedPolymers D L).filter fun C => p ∉ C.1) /
      polymerZ (plaqPolyIncompat (D := D) (L := L)) (su3dPolymerActivity β)
        (closedPolymers D L) := by
  have hz_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have hZpow_pos : 0 < su3PlaqZ β ^ Fintype.card (PlaqD D L) := pow_pos hz_pos _
  have hnorm :
      su3dPlaqInvExp β p =
        ((∫ U : LinkConfigD D L, plaqInvBoltzmann β p U *
            Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
            su3PlaqZ β ^ Fintype.card (PlaqD D L)) /
          ((∫ U : LinkConfigD D L,
            Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
            su3PlaqZ β ^ Fintype.card (PlaqD D L)) := by
    unfold su3dPlaqInvExp su3dPartitionZ
    have h1 : ∀ U : LinkConfigD D L,
        plaqInvBoltzmann β p U *
            Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) =
          Real.exp (β * (Fintype.card (PlaqD D L) : ℝ)) *
            (plaqInvBoltzmann β p U * Real.exp (-wilsonActionD β U)) := fun U => by
      rw [Real.exp_add]; ring
    have h2 : ∀ U : LinkConfigD D L,
        Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) =
          Real.exp (β * (Fintype.card (PlaqD D L) : ℝ)) * Real.exp (-wilsonActionD β U) :=
      fun U => by rw [Real.exp_add]; ring
    simp_rw [h1, h2, integral_const_mul]
    field_simp [(Real.exp_pos _).ne', hZpow_pos.ne']
  rw [hnorm, su3d_partition_eq_polymerZ hL β]
  congr 1
  let Allow := (Finset.univ : Finset (PlaqD D L)).erase p
  have hpt : ∀ U : LinkConfigD D L,
      plaqInvBoltzmann β p U *
          Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) /
          su3PlaqZ β ^ Fintype.card (PlaqD D L) =
        ∑ P ∈ Allow.powerset, ∏ q ∈ P, su3dPlaqFluct β (plaquetteD U q) := fun U => by
    rw [mul_div_assoc, wilsonWeight_div_su3PlaqZ_eq β U,
      ← Finset.mul_prod_erase Finset.univ (fun q => 1 + su3dPlaqFluct β (plaquetteD U q))
        (Finset.mem_univ p), ← mul_assoc, plaqInvBoltzmann_mul_one_add β p U, one_mul,
      Finset.prod_one_add]
  have hint : ∀ P : Finset (PlaqD D L),
      Integrable (fun U : LinkConfigD D L => ∏ q ∈ P, su3dPlaqFluct β (plaquetteD U q))
        (linkHaarD D L) := fun P =>
    (continuous_finsetProd P fun q _ =>
      (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD q)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_div, integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun P _ => hint P]
  have hdrop :
      (∑ P ∈ Allow.powerset,
        ∫ U : LinkConfigD D L, ∏ q ∈ P, su3dPlaqFluct β (plaquetteD U q) ∂linkHaarD D L) =
      ∑ P ∈ Allow.powerset.filter NoDanglingLinks,
        ∫ U : LinkConfigD D L, ∏ q ∈ P, su3dPlaqFluct β (plaquetteD U q) ∂linkHaarD D L := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun P hP hPn => ?_
    have hnd : ¬ NoDanglingLinks P := fun hc => hPn (Finset.mem_filter.mpr ⟨hP, hc⟩)
    exact su3d_integral_eq_zero_of_dangling hL β hnd
  rw [hdrop, su3d_allow_sum_eq_polymerZ Allow β]
  congr 1
  ext C
  simp only [Allow, Finset.mem_filter, Finset.subset_erase, Finset.subset_univ, true_and]

open scoped Classical in
private theorem su3dPlaqInvCorr₂_eq_polymerZ_div {D : ℕ} {L : Fin D → ℕ} (hL : ∀ α, 2 ≤ L α)
    (β : ℝ) {p₁ p₂ : PlaqD D L} (hne : p₁ ≠ p₂) :
    su3dPlaqInvCorr₂ β p₁ p₂ =
      polymerZ (plaqPolyIncompat (D := D) (L := L)) (su3dPolymerActivity β)
        ((closedPolymers D L).filter fun C => p₁ ∉ C.1 ∧ p₂ ∉ C.1) /
      polymerZ (plaqPolyIncompat (D := D) (L := L)) (su3dPolymerActivity β)
        (closedPolymers D L) := by
  have hz_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have hZpow_pos : 0 < su3PlaqZ β ^ Fintype.card (PlaqD D L) := pow_pos hz_pos _
  have hnorm :
      su3dPlaqInvCorr₂ β p₁ p₂ =
        ((∫ U : LinkConfigD D L, plaqInvBoltzmann β p₁ U * plaqInvBoltzmann β p₂ U *
            Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
            su3PlaqZ β ^ Fintype.card (PlaqD D L)) /
          ((∫ U : LinkConfigD D L,
            Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
            su3PlaqZ β ^ Fintype.card (PlaqD D L)) := by
    unfold su3dPlaqInvCorr₂ su3dPartitionZ
    have h1 : ∀ U : LinkConfigD D L,
        plaqInvBoltzmann β p₁ U * plaqInvBoltzmann β p₂ U *
            Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) =
          Real.exp (β * (Fintype.card (PlaqD D L) : ℝ)) *
            (plaqInvBoltzmann β p₁ U * plaqInvBoltzmann β p₂ U * Real.exp (-wilsonActionD β U)) :=
      fun U => by rw [Real.exp_add]; ring
    have h2 : ∀ U : LinkConfigD D L,
        Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) =
          Real.exp (β * (Fintype.card (PlaqD D L) : ℝ)) * Real.exp (-wilsonActionD β U) :=
      fun U => by rw [Real.exp_add]; ring
    simp_rw [h1, h2, integral_const_mul]
    field_simp [(Real.exp_pos _).ne', hZpow_pos.ne']
  rw [hnorm, su3d_partition_eq_polymerZ hL β]
  congr 1
  let Allow1 := (Finset.univ : Finset (PlaqD D L)).erase p₁
  let Allow12 := Allow1.erase p₂
  have hp2_in : p₂ ∈ Allow1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hpt : ∀ U : LinkConfigD D L,
      plaqInvBoltzmann β p₁ U * plaqInvBoltzmann β p₂ U *
          Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) /
          su3PlaqZ β ^ Fintype.card (PlaqD D L) =
        ∑ P ∈ Allow12.powerset, ∏ q ∈ P, su3dPlaqFluct β (plaquetteD U q) := fun U => by
    rw [mul_div_assoc, wilsonWeight_div_su3PlaqZ_eq β U,
      ← Finset.mul_prod_erase Finset.univ (fun q => 1 + su3dPlaqFluct β (plaquetteD U q))
        (Finset.mem_univ p₁),
      ← Finset.mul_prod_erase Allow1 (fun q => 1 + su3dPlaqFluct β (plaquetteD U q)) hp2_in]
    have hcancel :
        plaqInvBoltzmann β p₁ U * plaqInvBoltzmann β p₂ U *
          ((1 + su3dPlaqFluct β (plaquetteD U p₁)) *
            ((1 + su3dPlaqFluct β (plaquetteD U p₂)) *
              ∏ x ∈ Allow12, (1 + su3dPlaqFluct β (plaquetteD U x)))) =
          ∏ x ∈ Allow12, (1 + su3dPlaqFluct β (plaquetteD U x)) := by
      have hm1 := plaqInvBoltzmann_mul_one_add β p₁ U
      have hm2 := plaqInvBoltzmann_mul_one_add β p₂ U
      calc
        _ = (plaqInvBoltzmann β p₁ U * (1 + su3dPlaqFluct β (plaquetteD U p₁))) *
              (plaqInvBoltzmann β p₂ U * (1 + su3dPlaqFluct β (plaquetteD U p₂))) *
              ∏ x ∈ Allow12, (1 + su3dPlaqFluct β (plaquetteD U x)) := by ring
        _ = 1 * 1 * ∏ x ∈ Allow12, (1 + su3dPlaqFluct β (plaquetteD U x)) := by rw [hm1, hm2]
        _ = ∏ x ∈ Allow12, (1 + su3dPlaqFluct β (plaquetteD U x)) := by ring
    rw [hcancel, Finset.prod_one_add]
  have hint : ∀ P : Finset (PlaqD D L),
      Integrable (fun U : LinkConfigD D L => ∏ q ∈ P, su3dPlaqFluct β (plaquetteD U q))
        (linkHaarD D L) := fun P =>
    (continuous_finsetProd P fun q _ =>
      (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD q)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_div, integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun P _ => hint P]
  have hdrop :
      (∑ P ∈ Allow12.powerset,
        ∫ U : LinkConfigD D L, ∏ q ∈ P, su3dPlaqFluct β (plaquetteD U q) ∂linkHaarD D L) =
      ∑ P ∈ Allow12.powerset.filter NoDanglingLinks,
        ∫ U : LinkConfigD D L, ∏ q ∈ P, su3dPlaqFluct β (plaquetteD U q) ∂linkHaarD D L := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun P hP hPn => ?_
    have hnd : ¬ NoDanglingLinks P := fun hc => hPn (Finset.mem_filter.mpr ⟨hP, hc⟩)
    exact su3d_integral_eq_zero_of_dangling hL β hnd
  rw [hdrop, su3d_allow_sum_eq_polymerZ Allow12 β]
  congr 1
  ext C
  simp only [Allow12, Allow1, Finset.mem_filter, Finset.subset_erase, Finset.subset_univ, true_and,
    and_comm]

/-! ### Strong-Coupling Glueball Correlator Exponential Decay (`thm:su3d-glueball-gap`) -/

private theorem abs_exp_sub_one_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have hx1 := Real.add_one_le_exp x
  have hx2 := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at hx2
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0] at hx ⊢
    rw [abs_of_nonneg (by linarith)]
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      calc
        (1 - x) * Real.exp x ≤ (Real.exp x)⁻¹ * Real.exp x :=
          mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
        _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
    have hle : Real.exp x - 1 - 2 * x ≤ 0 := by
      have hc : (1 - x) * (Real.exp x - 1 - 2 * x) ≤ 0 := by
        nlinarith [sq_nonneg x]
      nlinarith
    linarith
  · push Not at hx0
    rw [abs_of_neg hx0] at hx ⊢
    rw [abs_of_nonpos (by
      have := Real.exp_le_one_iff.mpr hx0.le
      linarith)]
    have hexp_ge : x + 1 ≤ Real.exp x := hx1
    linarith

open scoped Classical in
/-- Strong-coupling connected inverse-Boltzmann plaquette correlator decay for spatial plaquettes
`p₁, p₂` in `D ≥ 3` dimensions on a periodic torus `L α ≥ 4`:
`⟨O_{p₁} O_{p₂}⟩_c ≤ e · exp(-m_G(D, β) · su3dTimeDist (L 0) t₁ t₂)`
under `5 * plaqMaxDeg D * exp(1/2) * su3dEta β < 1`. -/
theorem su3d_glueball_correlator_decay {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D)
    (hL : ∀ α, 4 ≤ L α) {β : ℝ} (hβ : 0 ≤ β)
    (hstrong : 5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β < 1)
    (p₁ p₂ : PlaqD D L)
    (hp₁ : p₁.2.1.1 ≠ ⟨0, by omega⟩) (hp₂ : p₂.2.1.1 ≠ ⟨0, by omega⟩) :
    |su3dPlaqInvCorr₂ β p₁ p₂ - su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂| ≤
      Real.exp 1 * Real.exp (-su3dGlueballGapLB D β *
        (su3dTimeDist (L ⟨0, by omega⟩) (p₁.1 ⟨0, by omega⟩) (p₂.1 ⟨0, by omega⟩) : ℝ)) := by
  have hL3 : ∀ α, 3 ≤ L α := fun α => by have := hL α; omega
  have hL2 : ∀ α, 2 ≤ L α := fun α => by have := hL α; omega
  have hΔge : 12 ≤ plaqMaxDeg D := by unfold plaqMaxDeg; omega
  have hΔpos : (0 : ℝ) < (plaqMaxDeg D : ℝ) := by exact_mod_cast (by omega : 0 < plaqMaxDeg D)
  let zeroFin : Fin D := ⟨0, by omega⟩
  let d : ℕ := su3dTimeDist (L zeroFin) (p₁.1 zeroFin) (p₂.1 zeroFin)
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hz0 : su3PlaqZ 0 = 1 := by
      linarith [one_le_su3dPlaqZ 0, su3PlaqZ_le_cosh 0, Real.cosh_zero]
    have hinv0 : ∀ p : PlaqD D L, ∀ U : LinkConfigD D L, plaqInvBoltzmann 0 p U = 1 := fun p U => by
      unfold plaqInvBoltzmann
      rw [hz0]
      simp
    have hpart0 : su3dPartitionZ (D := D) (L := L) 0 = 1 := by
      unfold su3dPartitionZ wilsonActionD
      simp [Measure.real]
    have hE1 : su3dPlaqInvExp (D := D) (L := L) 0 p₁ = 1 := by
      unfold su3dPlaqInvExp
      simp_rw [hinv0, hpart0]
      unfold wilsonActionD
      simp [Measure.real]
    have hE2 : su3dPlaqInvExp (D := D) (L := L) 0 p₂ = 1 := by
      unfold su3dPlaqInvExp
      simp_rw [hinv0, hpart0]
      unfold wilsonActionD
      simp [Measure.real]
    have hC2 : su3dPlaqInvCorr₂ (D := D) (L := L) 0 p₁ p₂ = 1 := by
      unfold su3dPlaqInvCorr₂
      simp_rw [hinv0, hpart0]
      unfold wilsonActionD
      simp [Measure.real]
    rw [hC2, hE1, hE2]
    norm_num
    positivity
  have hz_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have heta0 : 0 ≤ su3dEta β := su3dEta_nonneg hβ_pos.le
  have heta_pos : 0 < su3dEta β := su3dEta_pos_of_pos hβ_pos
  have heta_lt60 : su3dEta β < 1 / 60 := by
    have : (60 : ℝ) ≤ 5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) := by
      have h12 : (12 : ℝ) ≤ (plaqMaxDeg D : ℝ) := by exact_mod_cast hΔge
      nlinarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    nlinarith [heta_pos]
  by_cases hp12 : p₁ = p₂
  · subst hp12
    have hinv_bd : ∀ U : LinkConfigD D L,
        0 ≤ plaqInvBoltzmann β p₁ U ∧ plaqInvBoltzmann β p₁ U ≤ 3 / 2 := fun U => by
      have hfl := abs_su3dPlaqFluct_le hβ_pos.le (plaquetteD U p₁)
      have h1add : 59 / 60 ≤ 1 + su3dPlaqFluct β (plaquetteD U p₁) := by
        linarith [(abs_le.mp hfl).1]
      have hm := plaqInvBoltzmann_mul_one_add β p₁ U
      have hp_pos : 0 < plaqInvBoltzmann β p₁ U := by
        unfold plaqInvBoltzmann
        exact mul_pos (Real.exp_pos _) hz_pos
      refine ⟨hp_pos.le, ?_⟩
      nlinarith
    have hZ_pos : 0 < su3dPartitionZ (D := D) (L := L) β := su3dPartitionZ_pos β
    have hE_bd : 0 ≤ su3dPlaqInvExp β p₁ ∧ su3dPlaqInvExp β p₁ ≤ 3 / 2 := by
      unfold su3dPlaqInvExp su3dPartitionZ
      have hint1 : Integrable (fun U : LinkConfigD D L =>
          plaqInvBoltzmann β p₁ U * Real.exp (-wilsonActionD β U)) (linkHaarD D L) :=
        Continuous.integrable_of_hasCompactSupport
          ((continuous_plaqInvBoltzmann β p₁).mul
            (Real.continuous_exp.comp (continuous_wilsonActionD β).neg))
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun U : LinkConfigD D L =>
          (3 / 2 : ℝ) * Real.exp (-wilsonActionD β U)) (linkHaarD D L) :=
        Continuous.integrable_of_hasCompactSupport
          (continuous_const.mul (Real.continuous_exp.comp (continuous_wilsonActionD β).neg))
          (HasCompactSupport.of_compactSpace _)
      have hint3 : Integrable (fun U : LinkConfigD D L =>
          Real.exp (-wilsonActionD β U)) (linkHaarD D L) :=
        (Real.continuous_exp.comp (continuous_wilsonActionD β).neg).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hnum0 : 0 ≤ ∫ U : LinkConfigD D L,
          plaqInvBoltzmann β p₁ U * Real.exp (-wilsonActionD β U) ∂linkHaarD D L :=
        integral_nonneg fun U => mul_nonneg (hinv_bd U).1 (Real.exp_pos _).le
      have hnum_le : (∫ U : LinkConfigD D L,
            plaqInvBoltzmann β p₁ U * Real.exp (-wilsonActionD β U) ∂linkHaarD D L) ≤
          (3 / 2 : ℝ) * ∫ U : LinkConfigD D L, Real.exp (-wilsonActionD β U) ∂linkHaarD D L := by
        rw [← integral_const_mul]
        exact integral_mono hint1 hint2 fun U =>
          mul_le_mul_of_nonneg_right (hinv_bd U).2 (Real.exp_pos _).le
      refine ⟨div_nonneg hnum0 hZ_pos.le, ?_⟩
      exact (div_le_iff₀ hZ_pos).mpr hnum_le
    have hC_bd : 0 ≤ su3dPlaqInvCorr₂ β p₁ p₁ ∧ su3dPlaqInvCorr₂ β p₁ p₁ ≤ 9 / 4 := by
      unfold su3dPlaqInvCorr₂ su3dPartitionZ
      have hint1 : Integrable (fun U : LinkConfigD D L =>
          plaqInvBoltzmann β p₁ U * plaqInvBoltzmann β p₁ U *
            Real.exp (-wilsonActionD β U)) (linkHaarD D L) :=
        Continuous.integrable_of_hasCompactSupport
          (((continuous_plaqInvBoltzmann β p₁).mul (continuous_plaqInvBoltzmann β p₁)).mul
            (Real.continuous_exp.comp (continuous_wilsonActionD β).neg))
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun U : LinkConfigD D L =>
          (9 / 4 : ℝ) * Real.exp (-wilsonActionD β U)) (linkHaarD D L) :=
        Continuous.integrable_of_hasCompactSupport
          (continuous_const.mul (Real.continuous_exp.comp (continuous_wilsonActionD β).neg))
          (HasCompactSupport.of_compactSpace _)
      have hnum0 : 0 ≤ ∫ U : LinkConfigD D L,
          plaqInvBoltzmann β p₁ U * plaqInvBoltzmann β p₁ U *
            Real.exp (-wilsonActionD β U) ∂linkHaarD D L :=
        integral_nonneg fun U =>
          mul_nonneg (mul_nonneg (hinv_bd U).1 (hinv_bd U).1) (Real.exp_pos _).le
      have hnum_le : (∫ U : LinkConfigD D L,
            plaqInvBoltzmann β p₁ U * plaqInvBoltzmann β p₁ U *
              Real.exp (-wilsonActionD β U) ∂linkHaarD D L) ≤
          (9 / 4 : ℝ) * ∫ U : LinkConfigD D L, Real.exp (-wilsonActionD β U) ∂linkHaarD D L := by
        rw [← integral_const_mul]
        exact integral_mono hint1 hint2 fun U =>
          mul_le_mul_of_nonneg_right
            (by nlinarith [(hinv_bd U).1, (hinv_bd U).2]) (Real.exp_pos _).le
      refine ⟨div_nonneg hnum0 hZ_pos.le, ?_⟩
      exact (div_le_iff₀ hZ_pos).mpr hnum_le
    have hdiff_le : |su3dPlaqInvCorr₂ β p₁ p₁ - su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₁| ≤
        9 / 4 := by
      have hsq : 0 ≤ su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₁ ∧
          su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₁ ≤ 9 / 4 :=
        ⟨mul_nonneg hE_bd.1 hE_bd.1, by nlinarith [hE_bd.1, hE_bd.2]⟩
      rw [abs_le]
      constructor <;> linarith [hC_bd.1, hC_bd.2, hsq.1, hsq.2]
    have hd0 : (su3dTimeDist (L zeroFin) (p₁.1 zeroFin) (p₁.1 zeroFin) : ℝ) = 0 := by
      simp [su3dTimeDist_self]
    have he1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    rw [show su3dTimeDist (L ⟨0, by omega⟩) (p₁.1 ⟨0, by omega⟩) (p₁.1 ⟨0, by omega⟩) = 0 from
      su3dTimeDist_self _ _]
    simpa using hdiff_le.trans he1
  let Λ : Finset (ClosedPolymerD D L) := closedPolymers D L
  let Λ₁ : Finset (ClosedPolymerD D L) := Λ.filter fun C => p₁ ∉ C.1
  let Λ₂ : Finset (ClosedPolymerD D L) := Λ.filter fun C => p₂ ∉ C.1
  let Λ₁₂ : Finset (ClosedPolymerD D L) := Λ.filter fun C => p₁ ∉ C.1 ∧ p₂ ∉ C.1
  let w := su3dPolymerActivity (D := D) (L := L) β
  let a : ClosedPolymerD D L → ℝ := fun C => (1 / 2 : ℝ) * (C.1.card : ℝ)
  have ha_nn : ∀ C ∈ Λ, 0 ≤ a C := fun _ _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hkp_Λ : ∀ C ∈ Λ, ∑ Q ∈ Λ.filter (plaqPolyIncompat (D := D) (L := L) C),
      |w Q| * Real.exp (a Q) ≤ a C := su3d_kotecky_preiss hD hL3 hβ_pos.le hstrong.le
  have hkp_sub : ∀ S ⊆ Λ, ∀ C ∈ S,
      ∑ Q ∈ S.filter (plaqPolyIncompat (D := D) (L := L) C), |w Q| * Real.exp (a Q) ≤ a C :=
    fun S hS C hC =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hS)
        fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hkp_Λ C (hS hC))
  have hsub₁ : Λ₁ ⊆ Λ := Finset.filter_subset _ _
  have hsub₂ : Λ₂ ⊆ Λ := Finset.filter_subset _ _
  have hsub₁₂ : Λ₁₂ ⊆ Λ := Finset.filter_subset _ _
  have hΛ_pos := polymerZ_pos (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
    plaqPolyIncompat_refl w a Λ ha_nn hkp_Λ
  have hΛ₁_pos := polymerZ_pos (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
    plaqPolyIncompat_refl w a Λ₁ (fun C hC => ha_nn C (hsub₁ hC)) (hkp_sub Λ₁ hsub₁)
  have hΛ₂_pos := polymerZ_pos (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
    plaqPolyIncompat_refl w a Λ₂ (fun C hC => ha_nn C (hsub₂ hC)) (hkp_sub Λ₂ hsub₂)
  have hΛ₁₂_pos := polymerZ_pos (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
    plaqPolyIncompat_refl w a Λ₁₂ (fun C hC => ha_nn C (hsub₁₂ hC)) (hkp_sub Λ₁₂ hsub₁₂)
  have hE₁_eq : su3dPlaqInvExp β p₁ =
      polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ₁ /
        polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ :=
    su3dPlaqInvExp_eq_polymerZ_div hL2 β p₁
  have hE₂_eq : su3dPlaqInvExp β p₂ =
      polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ₂ /
        polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ :=
    su3dPlaqInvExp_eq_polymerZ_div hL2 β p₂
  have hC₂_eq : su3dPlaqInvCorr₂ β p₁ p₂ =
      polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ₁₂ /
        polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ :=
    su3dPlaqInvCorr₂_eq_polymerZ_div hL2 β hp12
  have hE₁_pos : 0 < su3dPlaqInvExp β p₁ := by rw [hE₁_eq]; exact div_pos hΛ₁_pos hΛ_pos
  have hE₂_pos : 0 < su3dPlaqInvExp β p₂ := by rw [hE₂_eq]; exact div_pos hΛ₂_pos hΛ_pos
  have hC₂_pos : 0 < su3dPlaqInvCorr₂ β p₁ p₂ := by rw [hC₂_eq]; exact div_pos hΛ₁₂_pos hΛ_pos
  have hE_le : ∀ p : PlaqD D L,
      polymerZ (plaqPolyIncompat (D := D) (L := L)) w (Λ.filter fun C => p ∉ C.1) /
        polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ ≤ Real.exp (1 / 2) := by
    intro p
    let Λp := Λ.filter fun C => p ∉ C.1
    have hsubp : Λp ⊆ Λ := Finset.filter_subset _ _
    have hΛp_pos := polymerZ_pos (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
      plaqPolyIncompat_refl w a Λp (fun C hC => ha_nn C (hsubp hC)) (hkp_sub Λp hsubp)
    have hlog := polymerZ_ratio_bound (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
      plaqPolyIncompat_refl w a Λp Λ hsubp ha_nn hkp_Λ
    have hneg : Real.log (polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λp /
        polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ) =
        -Real.log (polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ /
          polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λp) := by
      rw [← Real.log_inv, inv_div]
    have hlog_le : Real.log (polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λp /
        polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ) ≤
        ∑ C ∈ Λ \ Λp, |w C| * Real.exp (a C) := by
      rw [hneg]
      linarith [(abs_le.mp hlog).1]
    let q : ℝ := su3dEta β * Real.exp (1 / 2)
    have hq0 : 0 ≤ q := mul_nonneg heta0 (Real.exp_pos _).le
    have hq_cond : 5 * (plaqMaxDeg D : ℝ) * q ≤ 1 := by dsimp [q]; linarith
    have hsdiff : Λ \ Λp = Λ.filter fun C => ∃ r ∈ C.1, r ∈ ({p} : Finset (PlaqD D L)) := by
      ext C
      simp only [Λp, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, exists_eq_right]
      constructor
      · rintro ⟨hC, hnot⟩
        refine ⟨hC, ?_⟩
        by_contra hn
        exact hnot ⟨hC, hn⟩
      · rintro ⟨hC, hpC⟩
        exact ⟨hC, fun ⟨_, hn⟩ => hn hpC⟩
    have hterm : ∀ C : ClosedPolymerD D L, |w C| * Real.exp (a C) ≤ q ^ C.1.card := fun C => by
      have hexp : Real.exp (a C) = Real.exp (1 / 2) ^ C.1.card := by
        dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp, show q ^ C.1.card = su3dEta β ^ C.1.card * Real.exp (1 / 2) ^ C.1.card from
        mul_pow _ _ _]
      exact mul_le_mul_of_nonneg_right (abs_su3dPolymerActivity_le hβ_pos.le C)
        (pow_nonneg (Real.exp_pos _).le _)
    have hsum_le : ∑ C ∈ Λ \ Λp, |w C| * Real.exp (a C) ≤ (1 / 2 : ℝ) := by
      calc
        ∑ C ∈ Λ \ Λp, |w C| * Real.exp (a C)
            ≤ ∑ C ∈ Λ \ Λp, q ^ C.1.card := Finset.sum_le_sum fun C _ => hterm C
        _ = ∑ C ∈ Λ.filter (fun C => ∃ r ∈ C.1, r ∈ ({p} : Finset (PlaqD D L))), q ^ C.1.card :=
              by rw [hsdiff]
        _ ≤ (({p} : Finset (PlaqD D L)).card : ℝ) * ((1024 / 625 : ℝ) * q) :=
              boundary_closed_polymers_sum_le hD hL3 {p} q hq0 hq_cond
        _ ≤ 1 / 2 := by
              rw [Finset.card_singleton, Nat.cast_one, one_mul]
              have hq60 : q ≤ 1 / 60 := by
                have h60 : (60 : ℝ) ≤ 5 * (plaqMaxDeg D : ℝ) := by
                  have h12 : (12 : ℝ) ≤ (plaqMaxDeg D : ℝ) := by exact_mod_cast hΔge
                  linarith
                nlinarith [hq0, hq_cond]
              linarith
    rw [← Real.exp_log (div_pos hΛp_pos hΛ_pos)]
    exact Real.exp_le_exp.mpr (hlog_le.trans hsum_le)
  have hE₁_le : su3dPlaqInvExp β p₁ ≤ Real.exp (1 / 2) := by rw [hE₁_eq]; exact hE_le p₁
  have hE₂_le : su3dPlaqInvExp β p₂ ≤ Real.exp (1 / 2) := by rw [hE₂_eq]; exact hE_le p₂
  have hprod_le : su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂ ≤ Real.exp 1 := by
    calc
      su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂
          ≤ Real.exp (1 / 2) * Real.exp (1 / 2) := mul_le_mul hE₁_le hE₂_le hE₂_pos.le
            (Real.exp_pos _).le
      _ = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hlog_id :
      Real.log (su3dPlaqInvCorr₂ β p₁ p₂ / (su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂)) =
        ∑' k : ℕ, (clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ k -
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁ k -
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₂ k +
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁₂ k) := by
    have hdiv_eq : su3dPlaqInvCorr₂ β p₁ p₂ / (su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂) =
        (polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ *
            polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ₁₂) /
          (polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ₁ *
            polymerZ (plaqPolyIncompat (D := D) (L := L)) w Λ₂) := by
      rw [hC₂_eq, hE₁_eq, hE₂_eq]
      field_simp [hΛ_pos.ne', hΛ₁_pos.ne', hΛ₂_pos.ne']
    rw [hdiv_eq, Real.log_div (mul_pos hΛ_pos hΛ₁₂_pos).ne' (mul_pos hΛ₁_pos hΛ₂_pos).ne',
      Real.log_mul hΛ_pos.ne' hΛ₁₂_pos.ne', Real.log_mul hΛ₁_pos.ne' hΛ₂_pos.ne']
    have hsΛ := clusterTerm_summable (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
      w a Λ ha_nn hkp_Λ
    have hsΛ₁ := clusterTerm_summable (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
      w a Λ₁ (fun C hC => ha_nn C (hsub₁ hC)) (hkp_sub Λ₁ hsub₁)
    have hsΛ₂ := clusterTerm_summable (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
      w a Λ₂ (fun C hC => ha_nn C (hsub₂ hC)) (hkp_sub Λ₂ hsub₂)
    have hsΛ₁₂ := clusterTerm_summable (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
      w a Λ₁₂ (fun C hC => ha_nn C (hsub₁₂ hC)) (hkp_sub Λ₁₂ hsub₁₂)
    rw [polymerZ_eq_exp_clusterSum (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
        plaqPolyIncompat_refl w a Λ ha_nn hkp_Λ, Real.log_exp,
      polymerZ_eq_exp_clusterSum (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
        plaqPolyIncompat_refl w a Λ₁ (fun C hC => ha_nn C (hsub₁ hC)) (hkp_sub Λ₁ hsub₁),
      Real.log_exp,
      polymerZ_eq_exp_clusterSum (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
        plaqPolyIncompat_refl w a Λ₂ (fun C hC => ha_nn C (hsub₂ hC)) (hkp_sub Λ₂ hsub₂),
      Real.log_exp,
      polymerZ_eq_exp_clusterSum (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
        plaqPolyIncompat_refl w a Λ₁₂ (fun C hC => ha_nn C (hsub₁₂ hC)) (hkp_sub Λ₁₂ hsub₁₂),
      Real.log_exp]
    have hsl1 := hsΛ.2.1.of_abs.sub hsΛ₁.2.1.of_abs
    have hsl2 := hsl1.sub hsΛ₂.2.1.of_abs
    have hrew_sum :
        (∑' k : ℕ, clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ k) +
          (∑' k : ℕ, clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁₂ k) -
          ((∑' k : ℕ, clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁ k) +
            ∑' k : ℕ, clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₂ k) =
        ((∑' k : ℕ, clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ k) -
            ∑' k : ℕ, clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁ k -
            ∑' k : ℕ, clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₂ k) +
          ∑' k : ℕ, clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁₂ k := by ring
    rw [hrew_sum, ← hsΛ.2.1.of_abs.tsum_sub hsΛ₁.2.1.of_abs,
      ← hsl1.tsum_sub hsΛ₂.2.1.of_abs, ← hsl2.tsum_add hsΛ₁₂.2.1.of_abs]
  have hcluster_sub : ∀ (S : Finset (ClosedPolymerD D L)) (_hS : S ⊆ Λ) (k : ℕ),
      clusterTerm (plaqPolyIncompat (D := D) (L := L)) w S k =
        (1 / (((k + 1).factorial : ℕ) : ℝ)) *
          ∑ v : Fin (k + 1) → Λ,
            (if ∀ i : Fin (k + 1), (v i : ClosedPolymerD D L) ∈ S then
              ursellCoeff (plaqPolyIncompat (D := D) (L := L))
                  (fun i => (v i : ClosedPolymerD D L)) * ∏ i : Fin (k + 1), w (v i)
            else 0) := by
    intro S hS k
    unfold clusterTerm
    congr 1
    symm
    rw [← Finset.sum_filter (s := Finset.univ)]
    symm
    refine Finset.sum_bij
      (fun (v : Fin (k + 1) → S) _ i => ⟨(v i : ClosedPolymerD D L), hS (v i).2⟩) ?_ ?_ ?_ ?_
    · intro v _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (v i).2⟩
    · intro v₁ _ v₂ _ heq
      funext i
      exact Subtype.ext (congrArg (fun f : Fin (k + 1) → Λ => (f i).1) heq)
    · intro v hv
      refine ⟨fun i => ⟨(v i : ClosedPolymerD D L), (Finset.mem_filter.mp hv).2 i⟩,
        Finset.mem_univ _, rfl⟩
    · intro v _
      rfl
  let filtK (k : ℕ) : Finset (Fin (k + 1) → Λ) :=
    Finset.univ.filter fun v : Fin (k + 1) → Λ =>
      (∃ i, p₁ ∈ (v i).1.1) ∧ (4 * (d : ℝ) ≤ ∑ i : Fin (k + 1), ((v i).1.1.card : ℝ))
  have hterm_abs : ∀ k : ℕ,
      |clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ k -
        clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁ k -
        clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₂ k +
        clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁₂ k| ≤
      (1 / (((k + 1).factorial : ℕ) : ℝ)) *
        ∑ v ∈ filtK k,
          |ursellCoeff (plaqPolyIncompat (D := D) (L := L))
              (fun i => (v i : ClosedPolymerD D L))| *
            ∏ i : Fin (k + 1), |w (v i)| := by
    intro k
    rw [hcluster_sub Λ Finset.Subset.rfl k, hcluster_sub Λ₁ hsub₁ k, hcluster_sub Λ₂ hsub₂ k,
      hcluster_sub Λ₁₂ hsub₁₂ k]
    have hcoeff_comb :
        (1 / (((k + 1).factorial : ℕ) : ℝ)) *
          (∑ v : Fin (k + 1) → Λ,
            (if ∀ i : Fin (k + 1), (v i : ClosedPolymerD D L) ∈ Λ then
              ursellCoeff (plaqPolyIncompat (D := D) (L := L))
                  (fun i => (v i : ClosedPolymerD D L)) * ∏ i, w (v i)
            else 0)) -
          (1 / (((k + 1).factorial : ℕ) : ℝ)) *
          (∑ v : Fin (k + 1) → Λ,
            (if ∀ i : Fin (k + 1), (v i : ClosedPolymerD D L) ∈ Λ₁ then
              ursellCoeff (plaqPolyIncompat (D := D) (L := L))
                  (fun i => (v i : ClosedPolymerD D L)) * ∏ i, w (v i)
            else 0)) -
          (1 / (((k + 1).factorial : ℕ) : ℝ)) *
          (∑ v : Fin (k + 1) → Λ,
            (if ∀ i : Fin (k + 1), (v i : ClosedPolymerD D L) ∈ Λ₂ then
              ursellCoeff (plaqPolyIncompat (D := D) (L := L))
                  (fun i => (v i : ClosedPolymerD D L)) * ∏ i, w (v i)
            else 0)) +
          (1 / (((k + 1).factorial : ℕ) : ℝ)) *
          (∑ v : Fin (k + 1) → Λ,
            (if ∀ i : Fin (k + 1), (v i : ClosedPolymerD D L) ∈ Λ₁₂ then
              ursellCoeff (plaqPolyIncompat (D := D) (L := L))
                  (fun i => (v i : ClosedPolymerD D L)) * ∏ i, w (v i)
            else 0)) =
        (1 / (((k + 1).factorial : ℕ) : ℝ)) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ =>
              (∃ i, p₁ ∈ (v i).1.1) ∧ (∃ j, p₂ ∈ (v j).1.1)),
            ursellCoeff (plaqPolyIncompat (D := D) (L := L))
                (fun i => (v i : ClosedPolymerD D L)) * ∏ i : Fin (k + 1), w (v i) := by
      rw [← mul_sub, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      have hΛm : ∀ i : Fin (k + 1), (v i : ClosedPolymerD D L) ∈ Λ := fun i => (v i).2
      have h1m : (∀ i : Fin (k + 1), (v i : ClosedPolymerD D L) ∈ Λ₁) ↔
          ¬ ∃ i, p₁ ∈ (v i).1.1 := by
        simp only [Λ₁, Finset.mem_filter, hΛm, true_and, not_exists]
      have h2m : (∀ i : Fin (k + 1), (v i : ClosedPolymerD D L) ∈ Λ₂) ↔
          ¬ ∃ j, p₂ ∈ (v j).1.1 := by
        simp only [Λ₂, Finset.mem_filter, hΛm, true_and, not_exists]
      have h12m : (∀ i : Fin (k + 1), (v i : ClosedPolymerD D L) ∈ Λ₁₂) ↔
          (¬ ∃ i, p₁ ∈ (v i).1.1) ∧ (¬ ∃ j, p₂ ∈ (v j).1.1) := by
        simp only [Λ₁₂, Finset.mem_filter, hΛm, true_and, not_exists, forall_and]
      simp only [hΛm, h1m, h2m, h12m]
      by_cases hA : ∃ i, p₁ ∈ (v i).1.1 <;> by_cases hB : ∃ j, p₂ ∈ (v j).1.1 <;>
        simp [hA, hB]
    rw [hcoeff_comb, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let termAbs : (Fin (k + 1) → Λ) → ℝ := fun v =>
      |ursellCoeff (plaqPolyIncompat (D := D) (L := L))
          (fun i => (v i : ClosedPolymerD D L))| * ∏ i : Fin (k + 1), |w (v i)|
    have hterm_eq : ∀ v : Fin (k + 1) → Λ,
        |ursellCoeff (plaqPolyIncompat (D := D) (L := L))
            (fun i => (v i : ClosedPolymerD D L)) * ∏ i : Fin (k + 1), w (v i)| = termAbs v :=
      fun v => by rw [abs_mul, Finset.abs_prod]
    simp_rw [hterm_eq]
    have hsplit_nz :
        ∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Λ =>
            (∃ i, p₁ ∈ (v i).1.1) ∧ (∃ j, p₂ ∈ (v j).1.1)), termAbs v ≤
          ∑ v ∈ filtK k, termAbs v := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : (∃ i, p₁ ∈ (v i).1.1) ∧ (∃ j, p₂ ∈ (v j).1.1)
      · by_cases hur : ursellCoeff (plaqPolyIncompat (D := D) (L := L))
            (fun i => (v i : ClosedPolymerD D L)) = 0
        · have h0 : termAbs v = 0 := by simp [termAbs, hur]
          simp [h0]
        · have hconn := ursellCoeff_ne_zero_connected hur
          rcases hv with ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩
          have hgirth : 4 * d ≤ ∑ i : Fin (k + 1), (v i).1.1.card :=
            temporal_slabs_crossing_card_ge hD hL v hconn p₁ p₂ hp₁ hp₂ i₀ j₀ hi₀ hj₀
          have hgirthR : 4 * (d : ℝ) ≤ ∑ i : Fin (k + 1), ((v i).1.1.card : ℝ) := by
            have : ((4 * d : ℕ) : ℝ) ≤ ((∑ i : Fin (k + 1), (v i).1.1.card : ℕ) : ℝ) := by
              exact_mod_cast hgirth
            simpa using this
          have hmf : (∃ i, p₁ ∈ (v i).1.1) ∧
              (4 * (d : ℝ) ≤ ∑ i : Fin (k + 1), ((v i).1.1.card : ℝ)) := ⟨⟨i₀, hi₀⟩, hgirthR⟩
          have hv' : (∃ i, p₁ ∈ (v i).1.1) ∧ (∃ j, p₂ ∈ (v j).1.1) := ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩
          simp only [hv', hmf, le_rfl]
      · simp only [hv, ↓reduceIte]
        split_ifs
        · exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        · exact le_rfl
    exact hsplit_nz
  let c : ℝ := -Real.log (5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β)
  have hc_pos : 0 < c := by
    have harg_pos : 0 < 5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β :=
      mul_pos (mul_pos (mul_pos (by norm_num) hΔpos) (Real.exp_pos _)) heta_pos
    exact neg_pos.mpr (Real.log_neg harg_pos hstrong)
  let q_tilt : ℝ := 1 / (5 * (plaqMaxDeg D : ℝ))
  have hqt_pos : 0 < q_tilt := by positivity
  have hqt_cond : 5 * (plaqMaxDeg D : ℝ) * q_tilt ≤ 1 := by
    dsimp [q_tilt]; field_simp [hΔpos.ne']; norm_num
  have hterm_tilt : ∀ C : ClosedPolymerD D L,
      |w C| * Real.exp (a C + c * (C.1.card : ℝ)) ≤ q_tilt ^ C.1.card := fun C => by
    have ha_act := abs_su3dPolymerActivity_le hβ_pos.le C
    have harg_pos : 0 < 5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β :=
      mul_pos (mul_pos (mul_pos (by norm_num) hΔpos) (Real.exp_pos _)) heta_pos
    have hexp_c : Real.exp c = (5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β)⁻¹ := by
      dsimp [c]; rw [Real.exp_neg, Real.exp_log harg_pos]
    have hpow_rw : Real.exp (a C + c * (C.1.card : ℝ)) =
        (Real.exp (1 / 2) * Real.exp c) ^ C.1.card := by
      dsimp [a]
      rw [show (1 / 2 : ℝ) * (C.1.card : ℝ) + c * (C.1.card : ℝ) =
        ((C.1.card : ℕ) : ℝ) * (1 / 2 + c) by ring, Real.exp_nat_mul, Real.exp_add]
    have hmul : su3dEta β * (Real.exp (1 / 2) * Real.exp c) = q_tilt := by
      dsimp [q_tilt]
      rw [hexp_c]
      field_simp [hΔpos.ne', heta_pos.ne', (Real.exp_pos (1 / 2 : ℝ)).ne']
    calc
      |w C| * Real.exp (a C + c * (C.1.card : ℝ))
          = |w C| * (Real.exp (1 / 2) * Real.exp c) ^ C.1.card := by rw [hpow_rw]
      _ ≤ su3dEta β ^ C.1.card * (Real.exp (1 / 2) * Real.exp c) ^ C.1.card :=
            mul_le_mul_of_nonneg_right ha_act (pow_nonneg (by positivity) _)
      _ = q_tilt ^ C.1.card := by rw [← mul_pow, hmul]
  have hkp_tilt : ∀ C ∈ Λ, ∑ Q ∈ Λ.filter (plaqPolyIncompat (D := D) (L := L) C),
      |w Q| * Real.exp (a Q + c * (Q.1.card : ℝ)) ≤ a C := fun C _ =>
    (Finset.sum_le_sum fun Q _ => hterm_tilt Q).trans
      (by
        refine le_trans (Finset.sum_congr rfl fun _ _ => rfl).le ?_
        have hln := link_neighborhood_polymers_sum_le hD hL3 C.1 q_tilt hqt_pos.le hqt_cond
        exact (Finset.sum_congr (by ext Q; rfl) (fun _ _ => rfl)).trans_le hln)
  have hkp_dec := kotecky_preiss_connected_decay (plaqPolyIncompat (D := D) (L := L))
    plaqPolyIncompat_symm w a (fun C => (C.1.card : ℝ)) Λ c (4 * (d : ℝ))
    (fun C => p₁ ∈ C.1) hc_pos.le ha_nn hkp_tilt
  have hpin_tilt : ∑ γ ∈ Λ.filter (fun C => p₁ ∈ C.1),
      |w γ| * Real.exp (a γ + c * (γ.1.card : ℝ)) ≤ 1 / 2 := by
    calc
      ∑ γ ∈ Λ.filter (fun C => p₁ ∈ C.1), |w γ| * Real.exp (a γ + c * (γ.1.card : ℝ))
          ≤ ∑ γ ∈ Λ.filter (fun C => ∃ r ∈ C.1, r ∈ ({p₁} : Finset (PlaqD D L))),
              q_tilt ^ γ.1.card := by
            have heq_f : Λ.filter (fun C => p₁ ∈ C.1) =
                Λ.filter (fun C => ∃ r ∈ C.1, r ∈ ({p₁} : Finset (PlaqD D L))) := by
              ext C; simp
            rw [heq_f]
            exact Finset.sum_le_sum fun γ _ => hterm_tilt γ
      _ ≤ (({p₁} : Finset (PlaqD D L)).card : ℝ) * ((1024 / 625 : ℝ) * q_tilt) := by
            have hbc := boundary_closed_polymers_sum_le hD hL3 {p₁} q_tilt hqt_pos.le hqt_cond
            exact (Finset.sum_congr rfl (fun _ _ => rfl)).trans_le hbc
      _ ≤ 1 / 2 := by
            rw [Finset.card_singleton, Nat.cast_one, one_mul]
            have hq60 : q_tilt ≤ 1 / 60 := by
              have h60 : (60 : ℝ) ≤ 5 * (plaqMaxDeg D : ℝ) := by
                have h12 : (12 : ℝ) ≤ (plaqMaxDeg D : ℝ) := by exact_mod_cast hΔge
                linarith
              nlinarith [hqt_pos, hqt_cond]
            linarith
  have hlog_bd :
      |Real.log (su3dPlaqInvCorr₂ β p₁ p₂ / (su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂))| ≤
        (1 / 2 : ℝ) * Real.exp (-su3dGlueballGapLB D β * (d : ℝ)) := by
    rw [hlog_id]
    have habs_sum : Summable fun k : ℕ =>
        |clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ k -
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁ k -
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₂ k +
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁₂ k| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_abs hkp_dec.1
    have hnorm_sum : Summable fun k : ℕ =>
        ‖clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ k -
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁ k -
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₂ k +
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁₂ k‖ := by
      simpa only [Real.norm_eq_abs] using habs_sum
    have habs_le := norm_tsum_le_tsum_norm hnorm_sum
    simp only [Real.norm_eq_abs] at habs_le
    have htsum_le :
        (∑' k : ℕ, |clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ k -
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁ k -
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₂ k +
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁₂ k|) ≤
        ∑' k : ℕ, (1 / (((k + 1).factorial : ℕ) : ℝ)) *
          ∑ v ∈ filtK k, |ursellCoeff (plaqPolyIncompat (D := D) (L := L))
              (fun i => (v i : ClosedPolymerD D L))| * ∏ i : Fin (k + 1), |w (v i)| :=
      habs_sum.tsum_le_tsum hterm_abs hkp_dec.1
    have hmc : -c * (4 * (d : ℝ)) = -su3dGlueballGapLB D β * (d : ℝ) := by
      dsimp [c, su3dGlueballGapLB]; ring
    calc
      |∑' k : ℕ, (clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ k -
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁ k -
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₂ k +
          clusterTerm (plaqPolyIncompat (D := D) (L := L)) w Λ₁₂ k)|
          ≤ ∑' k : ℕ, (1 / (((k + 1).factorial : ℕ) : ℝ)) *
              ∑ v ∈ filtK k, |ursellCoeff (plaqPolyIncompat (D := D) (L := L))
                  (fun i => (v i : ClosedPolymerD D L))| * ∏ i : Fin (k + 1), |w (v i)| :=
            habs_le.trans htsum_le
      _ ≤ Real.exp (-c * (4 * (d : ℝ))) *
            ∑ γ ∈ Λ.filter (fun C => p₁ ∈ C.1), |w γ| * Real.exp (a γ + c * (γ.1.card : ℝ)) :=
            hkp_dec.2
      _ ≤ Real.exp (-su3dGlueballGapLB D β * (d : ℝ)) * (1 / 2) := by
            rw [hmc]
            exact mul_le_mul_of_nonneg_left hpin_tilt (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * Real.exp (-su3dGlueballGapLB D β * (d : ℝ)) := by ring
  have hmgb_pos : 0 < su3dGlueballGapLB D β := su3dGlueballGapLB_pos hD hβ_pos hstrong
  have hexp_le1 : Real.exp (-su3dGlueballGapLB D β * (d : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmgb_pos.le)
      (Nat.cast_nonneg _))
  have hlog_half :
      |Real.log (su3dPlaqInvCorr₂ β p₁ p₂ / (su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂))| ≤
        1 / 2 := hlog_bd.trans (by linarith)
  have hratio_exp := abs_exp_sub_one_le_two_mul hlog_half
  rw [Real.exp_log (div_pos hC₂_pos (mul_pos hE₁_pos hE₂_pos))] at hratio_exp
  have hcorr_rw :
      su3dPlaqInvCorr₂ β p₁ p₂ - su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂ =
        (su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂) *
          (su3dPlaqInvCorr₂ β p₁ p₂ / (su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂) - 1) := by
    field_simp [(mul_pos hE₁_pos hE₂_pos).ne']
  rw [hcorr_rw, abs_mul, abs_of_pos (mul_pos hE₁_pos hE₂_pos)]
  calc
    (su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂) *
        |su3dPlaqInvCorr₂ β p₁ p₂ / (su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂) - 1|
        ≤ Real.exp 1 *
            (2 * |Real.log (su3dPlaqInvCorr₂ β p₁ p₂ /
              (su3dPlaqInvExp β p₁ * su3dPlaqInvExp β p₂))|) :=
          mul_le_mul hprod_le hratio_exp (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp 1 * (2 * ((1 / 2 : ℝ) * Real.exp (-su3dGlueballGapLB D β * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_bd (by norm_num))
            (Real.exp_pos _).le
    _ = Real.exp 1 * Real.exp (-su3dGlueballGapLB D β * (d : ℝ)) := by ring

/-! ### OS Effective Mass Bounded by an Assumed Decay Rate (`thm:su3d-glueball-gap`) -/

private theorem sum_osEffectiveMass_telescope {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (ψ : H)
    (hpos_corr : ∀ t : ℕ, 0 < osCorrelator T ψ t) (t₀ N : ℕ) :
    ∑ k ∈ Finset.range N, osEffectiveMass T ψ (t₀ + k) =
      Real.log (osCorrelator T ψ t₀) - Real.log (osCorrelator T ψ (t₀ + N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold osEffectiveMass
    rw [Real.log_div (hpos_corr (t₀ + N + 1)).ne' (hpos_corr (t₀ + N)).ne']
    rw [show t₀ + (N + 1) = t₀ + N + 1 by omega]
    ring

/-- Osterwalder–Schrader effective-mass bound: any state `ψ` in the `D`-dim Hilbert space with
positive OS correlators decaying at rate `m` satisfies `m ≤ osEffectiveMass` at every Euclidean
step and `osCorrelator T ψ 1 ≤ exp(-m) · osCorrelator T ψ 0`. The decay is assumed, not proved, so
this gives no spectral gap of `T` on its own. -/
theorem su3d_os_effective_mass_ge_decay_rate (d : ℕ) (L_s : Fin d → ℕ) {β m C₀ : ℝ}
    (hβ : 0 ≤ β) (hC₀ : 0 < C₀) (ψ : Lp ℂ 2 (linkHaarD d L_s))
    (hpos_corr : ∀ t : ℕ, 0 < osCorrelator (su3dTransferOp d L_s β) ψ t)
    (hdecay : ∀ t : ℕ, osCorrelator (su3dTransferOp d L_s β) ψ t ≤ C₀ * Real.exp (-m * (t : ℝ))) :
    (∀ t : ℕ, m ≤ osEffectiveMass (su3dTransferOp d L_s β) ψ t) ∧
      osCorrelator (su3dTransferOp d L_s β) ψ 1 ≤
        Real.exp (-m) * osCorrelator (su3dTransferOp d L_s β) ψ 0 := by
  let T := su3dTransferOp d L_s β
  have hsa : IsSelfAdjoint T := su3dTransferOp_isSelfAdjoint d L_s β
  have hpsd : ∀ φ : Lp ℂ 2 (linkHaarD d L_s), 0 ≤ (⟪φ, T φ⟫_ℂ).re ∧ (⟪φ, T φ⟫_ℂ).im = 0 :=
    fun φ => su3dTransferOp_pos_semidef d L_s hβ φ
  have hant : ∀ t : ℕ, ∀ k : ℕ,
      osEffectiveMass T ψ (t + k) ≤ osEffectiveMass T ψ t := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih =>
      exact (osEffectiveMass_antitone hsa hpsd ψ (t + k) (hpos_corr _) (hpos_corr _)).trans ih
  have hgap : ∀ t : ℕ, m ≤ osEffectiveMass T ψ t := by
    intro t₀
    by_contra hlt
    push Not at hlt
    let ε : ℝ := m - osEffectiveMass T ψ t₀
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log C₀ - m * (t₀ : ℝ) -
      Real.log (osCorrelator T ψ t₀)) / ε)
    have hN_mul : Real.log C₀ - m * (t₀ : ℝ) - Real.log (osCorrelator T ψ t₀) <
        (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hsum_le : ∑ k ∈ Finset.range N, osEffectiveMass T ψ (t₀ + k) ≤ (N : ℝ) * (m - ε) := by
      have hs : ∀ k ∈ Finset.range N, osEffectiveMass T ψ (t₀ + k) ≤ m - ε := fun k _ => by
        have := hant t₀ k; dsimp [ε]; linarith
      have hconst : (∑ _k ∈ Finset.range N, (m - ε)) = (N : ℝ) * (m - ε) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact (Finset.sum_le_sum hs).trans_eq hconst
    rw [sum_osEffectiveMass_telescope T ψ hpos_corr t₀ N] at hsum_le
    have hmul_sub : (N : ℝ) * (m - ε) = (N : ℝ) * m - (N : ℝ) * ε := by ring
    rw [hmul_sub] at hsum_le
    have hdN := hdecay (t₀ + N)
    have hlogN : Real.log (osCorrelator T ψ (t₀ + N)) ≤
        Real.log C₀ - m * ((t₀ + N : ℕ) : ℝ) := by
      calc
        Real.log (osCorrelator T ψ (t₀ + N))
            ≤ Real.log (C₀ * Real.exp (-m * ((t₀ + N : ℕ) : ℝ))) :=
              Real.log_le_log (hpos_corr _) hdN
        _ = Real.log C₀ - m * ((t₀ + N : ℕ) : ℝ) := by
              rw [Real.log_mul hC₀.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    rw [Nat.cast_add] at hlogN
    linarith
  refine ⟨hgap, ?_⟩
  have h0 := hgap 0
  unfold osEffectiveMass at h0
  have hlog : Real.log (osCorrelator T ψ 1 / osCorrelator T ψ 0) ≤ -m := by linarith
  have hexp : osCorrelator T ψ 1 / osCorrelator T ψ 0 ≤ Real.exp (-m) := by
    rw [← Real.exp_log (div_pos (hpos_corr 1) (hpos_corr 0))]
    exact Real.exp_le_exp.mpr hlog
  exact (div_le_iff₀ (hpos_corr 0)).mp hexp

end

end BotgeAnalysisLean
