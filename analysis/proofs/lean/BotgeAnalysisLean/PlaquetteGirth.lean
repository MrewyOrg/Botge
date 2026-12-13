/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3DLattice

/-!
# Torus Plaquette Incidence, Closed Surface Cardinality, and Temporal Slab Girth

Establishes the discrete lattice gauge polymer surface and girth lower bounds:
1. `NoDanglingLinks`: polymer support condition that every touched link belongs to `≥ 2` plaquettes.
2. `plaqLinks_inter_card_le_one`: distinct plaquettes share at most one link when `∀ α, 3 ≤ L α`.
3. `closed_polymer_card_ge_six`: any nonempty closed polymer on `L α ≥ 3` has `6 ≤ P.card`.
4. `temporalSlabPlaqs` and `temporal_slab_card_ge_girth`: any closed polymer meeting a temporal
   slab `s` on a spatial torus with `4 ≤ L μ` (`μ ≠ 0`) has `≥ 4` plaquettes crossing slab `s`.
-/

namespace BotgeAnalysisLean

@[expose] public section

section PlaquetteGirth

/-- A plaquette subset `P` has no dangling links if every incident link belongs to at least
two plaquettes of `P`. -/
def NoDanglingLinks {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L)) : Prop :=
  ∀ e : LinkD D L, (∃ p ∈ P, e ∈ plaqLinks p) → 2 ≤ (P.filter fun p => e ∈ plaqLinks p).card

private theorem PlaqD.ext_coords {D : ℕ} {L : Fin D → ℕ} {p q : PlaqD D L}
    (hx : p.1 = q.1) (h1 : p.2.1.1 = q.2.1.1) (h2 : p.2.1.2 = q.2.1.2) : p = q := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩; rcases q with ⟨y, ⟨⟨c, d⟩, hcd⟩⟩
  dsimp only at hx h1 h2; subst hx; subst h1; subst h2; rfl

private theorem finWrapSucc_ne_self_of_two {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    finWrapSucc a ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finWrapSucc] at hv
  by_cases htop : a.1 + 1 < n
  · rw [Nat.mod_eq_of_lt htop] at hv; omega
  · have heq : a.1 + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv; omega

private theorem finWrapPred_ne_self_of_two {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    finWrapPred a ≠ a := by
  intro h
  have hc := congrArg finWrapSucc h
  rw [finWrapSucc_finWrapPred] at hc
  exact finWrapSucc_ne_self_of_two hn a hc.symm

private theorem finWrapSucc_ne_finWrapPred_of_three {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    finWrapSucc a ≠ finWrapPred a := by
  intro h
  have hc := congrArg finWrapSucc h
  rw [finWrapSucc_finWrapPred] at hc
  have hv := congrArg Fin.val hc
  simp only [finWrapSucc] at hv
  rcases lt_or_ge (a.1 + 2) n with hlt | hge
  · have h1 : a.1 + 1 < n := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hlt] at hv; omega
  · by_cases hlt1 : a.1 + 1 < n
    · have h2 : a.1 + 2 = n := by omega
      rw [Nat.mod_eq_of_lt hlt1, h2, Nat.mod_self] at hv; omega
    · have h1 : a.1 + 1 = n := by omega
      rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem finWrapSucc_succ_ne_self_of_three {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    finWrapSucc (finWrapSucc a) ≠ a := by
  intro h
  have hc := congrArg finWrapPred h
  rw [finWrapPred_finWrapSucc] at hc
  exact finWrapSucc_ne_finWrapPred_of_three hn a hc

private theorem finWrapSucc_succ_ne_pred_of_four {n : ℕ} (hn : 4 ≤ n) (a : Fin n) :
    finWrapSucc (finWrapSucc a) ≠ finWrapPred a := by
  intro h
  have hc := congrArg finWrapSucc h
  rw [finWrapSucc_finWrapPred] at hc
  have hv := congrArg Fin.val hc
  simp only [finWrapSucc] at hv
  have hv' : (a.1 + 3) % n = a.1 := by
    simpa [Nat.mod_add_mod, Nat.add_assoc] using hv
  have ha := a.2
  by_cases hlt3 : a.1 + 3 < n
  · rw [Nat.mod_eq_of_lt hlt3] at hv'; omega
  · have hlt4 : a.1 + 3 - n < n := by omega
    have hmod : (a.1 + 3) % n = a.1 + 3 - n := by
      calc (a.1 + 3) % n = (n + (a.1 + 3 - n)) % n := by congr 1; omega
        _ = (a.1 + 3 - n) % n := Nat.add_mod_left _ _
        _ = a.1 + 3 - n := Nat.mod_eq_of_lt hlt4
    rw [hmod] at hv'; omega

private theorem mem_plaqLinks_iff {D : ℕ} {L : Fin D → ℕ} (e : LinkD D L) (p : PlaqD D L) :
    e ∈ plaqLinks p ↔
      (e.2 = p.2.1.1 ∧ (e.1 = p.1 ∨ e.1 = stepSucc p.1 p.2.1.2)) ∨
      (e.2 = p.2.1.2 ∧ (e.1 = p.1 ∨ e.1 = stepSucc p.1 p.2.1.1)) := by
  rcases e with ⟨y, α⟩
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  unfold plaqLinks
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have hne : μ ≠ ν := Fin.ne_of_lt hμν
  tauto

private theorem mem_plaqLinks_pair_iff {D : ℕ} {L : Fin D → ℕ} (y : SiteD D L) (α : Fin D)
    (p : PlaqD D L) :
    (y, α) ∈ plaqLinks p ↔
      (α = p.2.1.1 ∧ (y = p.1 ∨ y = stepSucc p.1 p.2.1.2)) ∨
      (α = p.2.1.2 ∧ (y = p.1 ∨ y = stepSucc p.1 p.2.1.1)) :=
  mem_plaqLinks_iff (y, α) p

private theorem stepSucc_twice_ne {D : ℕ} {L : Fin D → ℕ} (hL : ∀ α, 3 ≤ L α)
    (x : SiteD D L) (γ : Fin D) : stepSucc (stepSucc x γ) γ ≠ x := by
  intro h
  have hc := congrArg (fun s : SiteD D L => s γ) h
  simp only [stepSucc_apply_same] at hc
  exact finWrapSucc_succ_ne_self_of_three (hL γ) (x γ) hc

private theorem plaq_coord_of_mem_link {D : ℕ} {L : Fin D → ℕ} {p : PlaqD D L}
    {w u : SiteD D L} {γ γ' θ : Fin D}
    (hw : (w, γ) ∈ plaqLinks p) (hu : (u, γ') ∈ plaqLinks p)
    (h1 : θ ≠ p.2.1.1) (h2 : θ ≠ p.2.1.2) : u θ = w θ := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  dsimp only at h1 h2
  rw [mem_plaqLinks_iff] at hw hu
  dsimp only at hw hu
  have hxw : w θ = x θ := by
    rcases hw with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
    · rfl
    · exact stepSucc_apply_ne x h2
    · rfl
    · exact stepSucc_apply_ne x h1
  have hxu : u θ = x θ := by
    rcases hu with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
    · rfl
    · exact stepSucc_apply_ne x h2
    · rfl
    · exact stepSucc_apply_ne x h1
  exact hxu.trans hxw.symm

private theorem plaq_same_dir_coord {D : ℕ} {L : Fin D → ℕ} {p : PlaqD D L} {y : SiteD D L}
    {γ : Fin D} (hy : (y, γ) ∈ plaqLinks p) : y γ = p.1 γ := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  rw [mem_plaqLinks_iff] at hy
  dsimp only at hy ⊢
  rcases hy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · rfl
  · exact stepSucc_apply_ne x hμν.ne
  · rfl
  · exact stepSucc_apply_ne x hμν.ne.symm

/-- On a torus with `∀ α, 3 ≤ L α`, distinct plaquettes share at most one link. -/
theorem plaqLinks_inter_card_le_one {D : ℕ} {L : Fin D → ℕ} (hL : ∀ α, 3 ≤ L α)
    {p q : PlaqD D L} (hne : p ≠ q) : (plaqLinks p ∩ plaqLinks q).card ≤ 1 := by
  have hL2 : ∀ α, 2 ≤ L α := fun α => by have := hL α; omega
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rw [Finset.mem_inter] at he₁ he₂
  rcases e₁ with ⟨y₁, α₁⟩; rcases e₂ with ⟨y₂, α₂⟩
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩; rcases q with ⟨z, ⟨⟨α, β⟩, hαβ⟩⟩
  have he₁p := (mem_plaqLinks_iff (y₁, α₁) (x, ⟨(μ, ν), hμν⟩)).mp he₁.1
  have he₁q := (mem_plaqLinks_iff (y₁, α₁) (z, ⟨(α, β), hαβ⟩)).mp he₁.2
  have he₂p := (mem_plaqLinks_iff (y₂, α₂) (x, ⟨(μ, ν), hμν⟩)).mp he₂.1
  have he₂q := (mem_plaqLinks_iff (y₂, α₂) (z, ⟨(α, β), hαβ⟩)).mp he₂.2
  dsimp only at he₁p he₁q he₂p he₂q
  by_cases hplane : (μ = α ∧ ν = β)
  · rcases hplane with ⟨rfl, rfl⟩
    have hxz : x ≠ z := fun h => hne (PlaqD.ext_coords h rfl rfl)
    have hdir_eq : α₁ = α₂ := by
      by_contra hαne
      have hd1 : α₁ = μ ∨ α₁ = ν := by
        rcases he₁p with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> exact h
      have hd2 : α₂ = μ ∨ α₂ = ν := by
        rcases he₂p with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> exact h
      have hcoord : ∀ γ, x γ = z γ := fun γ => by
        by_cases hγμ : γ = μ
        · subst hγμ
          rcases hd1 with rfl | rfl
          · exact (plaq_same_dir_coord he₁.1).symm.trans (plaq_same_dir_coord he₁.2)
          · rcases hd2 with rfl | rfl
            · exact (plaq_same_dir_coord he₂.1).symm.trans (plaq_same_dir_coord he₂.2)
            · exact absurd rfl hαne
        · by_cases hγν : γ = ν
          · subst hγν
            rcases hd1 with rfl | rfl
            · rcases hd2 with rfl | rfl
              · exact absurd rfl hαne
              · exact (plaq_same_dir_coord he₂.1).symm.trans (plaq_same_dir_coord he₂.2)
            · exact (plaq_same_dir_coord he₁.1).symm.trans (plaq_same_dir_coord he₁.2)
          · have hx' : y₁ γ = x γ := by
              rcases he₁p with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
              · rfl
              · exact stepSucc_apply_ne _ hγν
              · rfl
              · exact stepSucc_apply_ne _ hγμ
            have hz' : y₁ γ = z γ := by
              rcases he₁q with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
              · rfl
              · exact stepSucc_apply_ne _ hγν
              · rfl
              · exact stepSucc_apply_ne _ hγμ
            exact hx'.symm.trans hz'
      exact hxz (funext hcoord)
    subst hdir_eq
    have hstep_eq : ∀ {δ} {a b : SiteD D L},
        (a = x ∨ a = stepSucc x δ) → (b = x ∨ b = stepSucc x δ) →
        (a = z ∨ a = stepSucc z δ) → (b = z ∨ b = stepSucc z δ) → a = b := by
      intro δ a b h1x h2x h1z h2z
      rcases h1x with h1x | h1x <;> rcases h2x with h2x | h2x
      · exact h1x.trans h2x.symm
      · exfalso
        rcases h1z with h1z | h1z <;> rcases h2z with h2z | h2z
        · exact hxz (h1x.symm.trans h1z)
        · exact hxz (stepSucc_inj δ (h2x.symm.trans h2z))
        · have hx_eq : stepSucc (stepSucc z δ) δ = z := by
            have hx1 : x = stepSucc z δ := h1x.symm.trans h1z
            have hx2 : stepSucc x δ = z := h2x.symm.trans h2z
            rw [hx1] at hx2; exact hx2
          exact stepSucc_twice_ne hL z δ hx_eq
        · exact hxz (stepSucc_inj δ (h2x.symm.trans h2z))
      · exfalso
        rcases h1z with h1z | h1z <;> rcases h2z with h2z | h2z
        · exact hxz (h2x.symm.trans h2z)
        · have hx_eq : stepSucc (stepSucc z δ) δ = z := by
            have hx1 : stepSucc x δ = z := h1x.symm.trans h1z
            have hx2 : x = stepSucc z δ := h2x.symm.trans h2z
            rw [hx2] at hx1; exact hx1
          exact stepSucc_twice_ne hL z δ hx_eq
        · exact hxz (stepSucc_inj δ (h1x.symm.trans h1z))
        · exact hxz (stepSucc_inj δ (h1x.symm.trans h1z))
      · exact h1x.trans h2x.symm
    rcases he₁p with ⟨rfl, h1p⟩ | ⟨rfl, h1p⟩ <;> rcases he₂p with ⟨h2d, h2p⟩ | ⟨h2d, h2p⟩
    · rcases he₁q with ⟨_, h1q⟩ | ⟨h, _⟩
      · rcases he₂q with ⟨_, h2q⟩ | ⟨h', _⟩
        · rw [hstep_eq h1p h2p h1q h2q]
        · exact absurd h' hμν.ne
      · exact absurd h hμν.ne
    · exact absurd h2d hμν.ne
    · exact absurd h2d.symm hμν.ne
    · rcases he₁q with ⟨h, _⟩ | ⟨_, h1q⟩
      · exact absurd h hμν.ne.symm
      · rcases he₂q with ⟨h', _⟩ | ⟨_, h2q⟩
        · exact absurd h' hμν.ne.symm
        · rw [hstep_eq h1p h2p h1q h2q]
  · have hα_eq : α₁ = α₂ := by
      by_contra hαne
      have hd1p : α₁ = μ ∨ α₁ = ν := by
        rcases he₁p with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> exact h
      have hd1q : α₁ = α ∨ α₁ = β := by
        rcases he₁q with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> exact h
      have hd2p : α₂ = μ ∨ α₂ = ν := by
        rcases he₂p with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> exact h
      have hd2q : α₂ = α ∨ α₂ = β := by
        rcases he₂q with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> exact h
      have hpair_p : (α₁ = μ ∧ α₂ = ν) ∨ (α₁ = ν ∧ α₂ = μ) := by
        rcases hd1p with h1 | h1 <;> rcases hd2p with h2 | h2
        · exact absurd (h1.trans h2.symm) hαne
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hαne
      have hpair_q : (α₁ = α ∧ α₂ = β) ∨ (α₁ = β ∧ α₂ = α) := by
        rcases hd1q with h1 | h1 <;> rcases hd2q with h2 | h2
        · exact absurd (h1.trans h2.symm) hαne
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hαne
      rcases hpair_p with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
      rcases hpair_q with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
      · exact hplane ⟨hp1.symm.trans hq1, hp2.symm.trans hq2⟩
      · have h1 : β < α := by rw [← hq2, ← hq1]; exact (hp1 ▸ hp2 ▸ hμν)
        exact absurd hαβ (lt_asymm h1)
      · have h1 : ν < μ := by rw [← hp2, ← hp1]; exact (hq1 ▸ hq2 ▸ hαβ)
        exact absurd hμν (lt_asymm h1)
      · exact hplane ⟨hp2.symm.trans hq2, hp1.symm.trans hq1⟩
    subst hα_eq
    have hy_eq : ∀ (δ_p : Fin D),
        (y₁ = x ∨ y₁ = stepSucc x δ_p) → (y₂ = x ∨ y₂ = stepSucc x δ_p) →
        y₁ δ_p = y₂ δ_p → y₁ = y₂ := by
      intro δ_p h1p h2p h12
      rcases h1p with h1p | h1p <;> rcases h2p with h2p | h2p
      · exact h1p.trans h2p.symm
      · rw [h1p, h2p, stepSucc_apply_same] at h12
        exact absurd h12.symm (finWrapSucc_ne_self_of_two (hL2 δ_p) (x δ_p))
      · rw [h1p, h2p, stepSucc_apply_same] at h12
        exact absurd h12 (finWrapSucc_ne_self_of_two (hL2 δ_p) (x δ_p))
      · exact h1p.trans h2p.symm
    rcases he₁p with ⟨rfl, h1p⟩ | ⟨rfl, h1p⟩ <;> rcases he₂p with ⟨h2d, h2p⟩ | ⟨h2d, h2p⟩
    · have hνα : ν ≠ α := fun h => by
        rcases he₁q with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hμν.ne (h1.trans h.symm)
        · exact absurd hαβ (lt_asymm (h1 ▸ h ▸ hμν))
      have hνβ : ν ≠ β := fun h => by
        rcases he₁q with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hplane ⟨h1, h⟩
        · exact hμν.ne (h1.trans h.symm)
      rw [hy_eq ν h1p h2p (plaq_coord_of_mem_link he₁.2 he₂.2 hνα hνβ).symm]
    · exact absurd h2d hμν.ne
    · exact absurd h2d.symm hμν.ne
    · have hμα : μ ≠ α := fun h => by
        rcases he₁q with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hμν.ne (h.trans h1.symm)
        · exact hplane ⟨h, h1⟩
      have hμβ : μ ≠ β := fun h => by
        rcases he₁q with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd hαβ (lt_asymm (h ▸ h1 ▸ hμν))
        · exact hμν.ne (h.trans h1.symm)
      rw [hy_eq μ h1p h2p (plaq_coord_of_mem_link he₁.2 he₂.2 hμα hμβ).symm]

/-- Every nonempty closed polymer (without dangling links) on a torus with `∀ α, 3 ≤ L α` has at
least `6` plaquettes. -/
theorem closed_polymer_card_ge_six {D : ℕ} {L : Fin D → ℕ} (hL : ∀ α, 3 ≤ L α)
    {P : Finset (PlaqD D L)} (hne : P.Nonempty) (hclosed : NoDanglingLinks P) :
    6 ≤ P.card := by
  have hL2 : ∀ α, 2 ≤ L α := fun α => by have := hL α; omega
  rcases hne with ⟨p₀, hp₀⟩
  have partner : ∀ e ∈ plaqLinks p₀, ∃ q ∈ P.erase p₀, e ∈ plaqLinks q := by
    intro e he
    have h2 := hclosed e ⟨p₀, hp₀, he⟩
    have h1 : 1 ≤ ((P.filter fun p => e ∈ plaqLinks p).erase p₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp₀, he⟩)]; omega
    rcases Finset.card_pos.mp h1 with ⟨q, hq⟩
    rw [Finset.mem_erase, Finset.mem_filter] at hq
    exact ⟨q, Finset.mem_erase.mpr ⟨hq.1, hq.2.1⟩, hq.2.2⟩
  rcases p₀ with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  let e₁ : LinkD D L := (x, μ)
  let e₂ : LinkD D L := (stepSucc x ν, μ)
  let e₃ : LinkD D L := (x, ν)
  let e₄ : LinkD D L := (stepSucc x μ, ν)
  have he₁₀ : e₁ ∈ plaqLinks (x, ⟨(μ, ν), hμν⟩) := Finset.mem_insert_self _ _
  have he₂₀ : e₂ ∈ plaqLinks (x, ⟨(μ, ν), hμν⟩) := by simp [plaqLinks, e₂]
  have he₃₀ : e₃ ∈ plaqLinks (x, ⟨(μ, ν), hμν⟩) := by simp [plaqLinks, e₃]
  have he₄₀ : e₄ ∈ plaqLinks (x, ⟨(μ, ν), hμν⟩) := by simp [plaqLinks, e₄]
  obtain ⟨p₁, hp₁_er, he₁₁⟩ := partner e₁ he₁₀
  obtain ⟨p₂, hp₂_er, he₂₂⟩ := partner e₂ he₂₀
  obtain ⟨p₃, hp₃_er, he₃₃⟩ := partner e₃ he₃₀
  obtain ⟨p₄, hp₄_er, he₄₄⟩ := partner e₄ he₄₀
  have hp₁ := (Finset.mem_erase.mp hp₁_er).2
  have hp₂ := (Finset.mem_erase.mp hp₂_er).2
  have hp₃ := (Finset.mem_erase.mp hp₃_er).2
  have hp₄ := (Finset.mem_erase.mp hp₄_er).2
  have hp₁₀ : p₁ ≠ (x, ⟨(μ, ν), hμν⟩) := (Finset.mem_erase.mp hp₁_er).1
  have hp₂₀ : p₂ ≠ (x, ⟨(μ, ν), hμν⟩) := (Finset.mem_erase.mp hp₂_er).1
  have hp₃₀ : p₃ ≠ (x, ⟨(μ, ν), hμν⟩) := (Finset.mem_erase.mp hp₃_er).1
  have hp₄₀ : p₄ ≠ (x, ⟨(μ, ν), hμν⟩) := (Finset.mem_erase.mp hp₄_er).1
  have huniq : ∀ {e e' : LinkD D L} {q : PlaqD D L},
      e ∈ plaqLinks (x, ⟨(μ, ν), hμν⟩) → e' ∈ plaqLinks (x, ⟨(μ, ν), hμν⟩) →
      e ∈ plaqLinks q → e' ∈ plaqLinks q → q ≠ (x, ⟨(μ, ν), hμν⟩) → e = e' := by
    intro e e' q he0 he0' heq heq' hqp
    have hle := plaqLinks_inter_card_le_one hL hqp
    rw [Finset.card_le_one] at hle
    exact hle _ (Finset.mem_inter.mpr ⟨heq, he0⟩) _ (Finset.mem_inter.mpr ⟨heq', he0'⟩)
  have he12 : e₁ ≠ e₂ := fun h => finWrapSucc_ne_self_of_two (hL2 ν) (x ν)
    (by have := congrArg (fun l : LinkD D L => l.1 ν) h; simpa [e₁, e₂] using this.symm)
  have he13 : e₁ ≠ e₃ := fun h => hμν.ne (congrArg Prod.snd h)
  have he14 : e₁ ≠ e₄ := fun h => hμν.ne (congrArg Prod.snd h)
  have he23 : e₂ ≠ e₃ := fun h => hμν.ne (congrArg Prod.snd h)
  have he24 : e₂ ≠ e₄ := fun h => hμν.ne (congrArg Prod.snd h)
  have he34 : e₃ ≠ e₄ := fun h => finWrapSucc_ne_self_of_two (hL2 μ) (x μ)
    (by have := congrArg (fun l : LinkD D L => l.1 μ) h; simpa [e₃, e₄] using this.symm)
  have hne12 : p₁ ≠ p₂ := fun h => he12 (huniq he₁₀ he₂₀ he₁₁ (h ▸ he₂₂) hp₁₀)
  have hne13 : p₁ ≠ p₃ := fun h => he13 (huniq he₁₀ he₃₀ he₁₁ (h ▸ he₃₃) hp₁₀)
  have hne14 : p₁ ≠ p₄ := fun h => he14 (huniq he₁₀ he₄₀ he₁₁ (h ▸ he₄₄) hp₁₀)
  have hne23 : p₂ ≠ p₃ := fun h => he23 (huniq he₂₀ he₃₀ he₂₂ (h ▸ he₃₃) hp₂₀)
  have hne24 : p₂ ≠ p₄ := fun h => he24 (huniq he₂₀ he₄₀ he₂₂ (h ▸ he₄₄) hp₂₀)
  have hne34 : p₃ ≠ p₄ := fun h => he34 (huniq he₃₀ he₄₀ he₃₃ (h ▸ he₄₄) hp₃₀)
  have hp₂_no_mu_at_xν : ∀ y : SiteD D L, y ν = x ν → (y, μ) ∉ plaqLinks p₂ := by
    intro y hyν hf
    by_cases hν1 : ν = p₂.2.1.1
    · rcases (mem_plaqLinks_pair_iff y μ p₂).mp hf with ⟨h, _⟩ | ⟨h, _⟩
      · exact hμν.ne (h.trans hν1.symm)
      · exact absurd p₂.2.2 (lt_asymm (by rw [← hν1, ← h]; exact hμν))
    · by_cases hν2 : ν = p₂.2.1.2
      · have hμ1 : μ = p₂.2.1.1 := by
          rcases (mem_plaqLinks_pair_iff y μ p₂).mp hf with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact absurd (h.trans hν2.symm) hμν.ne
        rcases p₂ with ⟨x₂, ⟨⟨α₂, β₂⟩, hαβ₂⟩⟩
        have hp2_p : α₂ = μ := hμ1.symm
        have hp2_q : β₂ = ν := hν2.symm
        have he2' := (mem_plaqLinks_pair_iff (stepSucc x ν) μ (x₂, ⟨(α₂, β₂), hαβ₂⟩)).mp he₂₂
        have hf' := (mem_plaqLinks_pair_iff y μ (x₂, ⟨(α₂, β₂), hαβ₂⟩)).mp hf
        dsimp only at he2' hf'
        rw [hp2_p, hp2_q] at he2' hf'
        rcases he2' with ⟨_, h2 | h2⟩ | ⟨h, _⟩
        · rcases hf' with ⟨_, hf2 | hf2⟩ | ⟨h, _⟩
          · have hc := congrArg (fun s : SiteD D L => s ν) (hf2.trans h2.symm)
            rw [hyν, stepSucc_apply_same] at hc
            exact finWrapSucc_ne_self_of_two (hL2 ν) (x ν) hc.symm
          · have hc := congrArg (fun s : SiteD D L => s ν) hf2
            rw [hyν, ← h2, stepSucc_apply_same, stepSucc_apply_same] at hc
            exact finWrapSucc_succ_ne_self_of_three (hL ν) (x ν) hc.symm
          · exact absurd h hμν.ne
        · exact hp₂₀ (PlaqD.ext_coords (stepSucc_inj ν h2.symm) hp2_p hp2_q)
        · exact absurd h hμν.ne
      · dsimp only [e₂] at he₂₂
        have hc : y ν = (stepSucc x ν) ν := plaq_coord_of_mem_link he₂₂ hf hν1 hν2
        rw [hyν, stepSucc_apply_same] at hc
        exact finWrapSucc_ne_self_of_two (hL2 ν) (x ν) hc.symm
  have hp34_no_mu_at_rho : ∀ (q : PlaqD D L) (z_e : SiteD D L),
      (z_e, ν) ∈ plaqLinks q → ∀ (ρ : Fin D), ρ ≠ μ → ρ ≠ ν →
      ∀ y : SiteD D L, y ρ ≠ z_e ρ → (y, μ) ∉ plaqLinks q := by
    intro q z_e hze ρ hρμ hρν y hyρ hfy
    rcases q with ⟨x_q, ⟨⟨α_q, β_q⟩, hαβ_q⟩⟩
    have h1 := (mem_plaqLinks_pair_iff z_e ν (x_q, ⟨(α_q, β_q), hαβ_q⟩)).mp hze
    have h2 := (mem_plaqLinks_pair_iff y μ (x_q, ⟨(α_q, β_q), hαβ_q⟩)).mp hfy
    dsimp only at h1 h2
    have hbad : α_q = μ ∧ β_q = ν := by
      rcases h1 with ⟨h1d, _⟩ | ⟨h1d, _⟩ <;> rcases h2 with ⟨h2d, _⟩ | ⟨h2d, _⟩
      · exact absurd (h2d.trans h1d.symm) hμν.ne
      · exfalso; exact absurd hαβ_q (lt_asymm (h2d ▸ h1d ▸ hμν))
      · exact ⟨h2d.symm, h1d.symm⟩
      · exact absurd (h2d.trans h1d.symm) hμν.ne
    exact hyρ (plaq_coord_of_mem_link hze hfy (hbad.1 ▸ hρμ) (hbad.2 ▸ hρν))
  have h_extra : ∃ f ∈ plaqLinks p₁,
      f ∉ plaqLinks (x, ⟨(μ, ν), hμν⟩) ∧ f ∉ plaqLinks p₂ ∧
      f ∉ plaqLinks p₃ ∧ f ∉ plaqLinks p₄ := by
    rcases p₁ with ⟨x₁, ⟨⟨α₁, β₁⟩, hαβ₁⟩⟩
    have he₁p₁ := (mem_plaqLinks_iff e₁ (x₁, ⟨(α₁, β₁), hαβ₁⟩)).mp he₁₁
    dsimp only [e₁] at he₁p₁
    have hsame_plane_case : α₁ = μ → β₁ = ν → x = stepSucc x₁ ν →
        ∃ f ∈ plaqLinks (x₁, ⟨(α₁, β₁), hαβ₁⟩),
          f ∉ plaqLinks (x, ⟨(μ, ν), hμν⟩) ∧ f ∉ plaqLinks p₂ ∧
          f ∉ plaqLinks p₃ ∧ f ∉ plaqLinks p₄ := by
      intro h1 h2 hx_eq
      have hx₁_eq : x₁ = stepPred x ν := by rw [hx_eq, stepPred_stepSucc]
      refine ⟨(x₁, ν), ?_, ?_, ?_, ?_, ?_⟩
      · rw [mem_plaqLinks_pair_iff]; right; exact ⟨h2.symm, Or.inl rfl⟩
      · intro hf
        rw [mem_plaqLinks_pair_iff] at hf
        rcases hf with ⟨h, _⟩ | ⟨_, hf0 | hf0⟩
        · exact absurd h hμν.ne.symm
        · have hc := congrArg (fun s : SiteD D L => s ν) (hx₁_eq ▸ hf0)
          rw [stepPred_apply_same] at hc
          exact finWrapPred_ne_self_of_two (hL2 ν) (x ν) hc
        · have hc := congrArg (fun s : SiteD D L => s ν) (hx₁_eq ▸ hf0)
          rw [stepPred_apply_same, stepSucc_apply_ne x hμν.ne.symm] at hc
          exact finWrapPred_ne_self_of_two (hL2 ν) (x ν) hc
      · intro hf
        rcases p₂ with ⟨x₂, ⟨⟨α₂, β₂⟩, hαβ₂⟩⟩
        have he₂p₂ := (mem_plaqLinks_pair_iff (stepSucc x ν) μ (x₂, ⟨(α₂, β₂), hαβ₂⟩)).mp he₂₂
        have hfp₂ := (mem_plaqLinks_pair_iff x₁ ν (x₂, ⟨(α₂, β₂), hαβ₂⟩)).mp hf
        dsimp only at he₂p₂ hfp₂
        rcases he₂p₂ with ⟨h2α, hx₂⟩ | ⟨h2β, _⟩ <;>
        rcases hfp₂ with ⟨hfα, _⟩ | ⟨hfβ, hf2⟩
        · exact absurd (h2α.trans hfα.symm) hμν.ne
        · rcases hx₂ with hx₂ | hx₂
          · rcases hf2 with hf2 | hf2
            · have h1' := congrArg (fun s : SiteD D L => s ν) (hf2.trans hx₂.symm)
              rw [hx₁_eq, stepPred_apply_same, stepSucc_apply_same] at h1'
              exact finWrapSucc_ne_finWrapPred_of_three (hL ν) (x ν) h1'.symm
            · have h1' := congrArg (fun s : SiteD D L => s ν) hf2
              rw [hx₁_eq, stepPred_apply_same, stepSucc_apply_ne x₂ (h2α ▸ hμν.ne.symm),
                ← hx₂, stepSucc_apply_same] at h1'
              exact finWrapSucc_ne_finWrapPred_of_three (hL ν) (x ν) h1'.symm
          · rw [hfβ] at hx₂
            exact hp₂₀ (PlaqD.ext_coords (stepSucc_inj β₂ hx₂.symm) h2α.symm hfβ.symm)
        · have hlt : α₂ < β₂ := hαβ₂
          rw [← hfα, ← h2β] at hlt
          exact absurd hμν (lt_asymm hlt)
        · exact absurd (h2β.trans hfβ.symm) hμν.ne
      · intro hf
        have hc := (plaq_same_dir_coord hf).trans (plaq_same_dir_coord he₃₃).symm
        rw [hx₁_eq, stepPred_apply_same] at hc
        exact finWrapPred_ne_self_of_two (hL2 ν) (x ν) hc
      · intro hf
        have hc := (plaq_same_dir_coord hf).trans (plaq_same_dir_coord he₄₄).symm
        rw [hx₁_eq, stepPred_apply_same, stepSucc_apply_ne x hμν.ne.symm] at hc
        exact finWrapPred_ne_self_of_two (hL2 ν) (x ν) hc
    have hoff_plane_case : ∀ (ρ : Fin D) (y : SiteD D L), ρ ≠ μ → ρ ≠ ν →
        y ν = x ν → y ρ ≠ x ρ → (y, μ) ∈ plaqLinks (x₁, ⟨(α₁, β₁), hαβ₁⟩) →
        ∃ f ∈ plaqLinks (x₁, ⟨(α₁, β₁), hαβ₁⟩),
          f ∉ plaqLinks (x, ⟨(μ, ν), hμν⟩) ∧ f ∉ plaqLinks p₂ ∧
          f ∉ plaqLinks p₃ ∧ f ∉ plaqLinks p₄ := by
      intro ρ y hρμ hρν hyν hyρ hy_in
      refine ⟨(y, μ), hy_in, ?_, hp₂_no_mu_at_xν y hyν, ?_, ?_⟩
      · intro hf
        rw [mem_plaqLinks_pair_iff] at hf
        rcases hf with ⟨_, h | h⟩ | ⟨h, _⟩
        · exact hyρ (by rw [h])
        · exact hyρ (by rw [h, stepSucc_apply_ne x hρν])
        · exact absurd h hμν.ne
      · exact hp34_no_mu_at_rho p₃ x he₃₃ ρ hρμ hρν y hyρ
      · exact hp34_no_mu_at_rho p₄ (stepSucc x μ) he₄₄ ρ hρμ hρν y (by
          rw [stepSucc_apply_ne x hρμ]; exact hyρ)
    rcases he₁p₁ with ⟨hμα, hx₁ | hx₁⟩ | ⟨hμβ, hx₁ | hx₁⟩
    · have hβν : β₁ ≠ ν := fun h => hp₁₀ (PlaqD.ext_coords hx₁.symm hμα.symm h)
      refine hoff_plane_case β₁ (stepSucc x₁ β₁) (hμα ▸ hαβ₁.ne.symm) hβν ?_ ?_ ?_
      · rw [stepSucc_apply_ne x₁ hβν.symm, hx₁]
      · rw [stepSucc_apply_same, hx₁]; exact finWrapSucc_ne_self_of_two (hL2 β₁) _
      · rw [mem_plaqLinks_pair_iff]; exact Or.inl ⟨hμα, Or.inr rfl⟩
    · by_cases hβν : β₁ = ν
      · exact hsame_plane_case hμα.symm hβν (hβν ▸ hx₁)
      · refine hoff_plane_case β₁ x₁ (hμα ▸ hαβ₁.ne.symm) hβν ?_ ?_ ?_
        · have hc := congrArg (fun s : SiteD D L => s ν) hx₁
          rw [stepSucc_apply_ne x₁ (fun h => hβν h.symm)] at hc; exact hc.symm
        · intro h
          have hc := congrArg (fun s : SiteD D L => s β₁) hx₁
          rw [stepSucc_apply_same, h] at hc
          exact finWrapSucc_ne_self_of_two (hL2 β₁) _ hc.symm
        · rw [mem_plaqLinks_pair_iff]; exact Or.inl ⟨hμα, Or.inl rfl⟩
    · have hαν : α₁ ≠ ν := fun h => by
        have hlt : α₁ < β₁ := hαβ₁
        rw [h, ← hμβ] at hlt
        exact absurd hμν (lt_asymm hlt)
      refine hoff_plane_case α₁ (stepSucc x₁ α₁) (hμβ ▸ hαβ₁.ne) hαν ?_ ?_ ?_
      · rw [stepSucc_apply_ne x₁ hαν.symm, hx₁]
      · rw [stepSucc_apply_same, hx₁]; exact finWrapSucc_ne_self_of_two (hL2 α₁) _
      · rw [mem_plaqLinks_pair_iff]; exact Or.inr ⟨hμβ, Or.inr rfl⟩
    · have hαν : α₁ ≠ ν := fun h => by
        have hlt : α₁ < β₁ := hαβ₁
        rw [h, ← hμβ] at hlt
        exact absurd hμν (lt_asymm hlt)
      refine hoff_plane_case α₁ x₁ (hμβ ▸ hαβ₁.ne) hαν ?_ ?_ ?_
      · have hc := congrArg (fun s : SiteD D L => s ν) hx₁
        rw [stepSucc_apply_ne x₁ (fun h => hαν h.symm)] at hc; exact hc.symm
      · intro h
        have hc := congrArg (fun s : SiteD D L => s α₁) hx₁
        rw [stepSucc_apply_same, h] at hc
        exact finWrapSucc_ne_self_of_two (hL2 α₁) _ hc.symm
      · rw [mem_plaqLinks_pair_iff]; exact Or.inr ⟨hμβ, Or.inl rfl⟩
  rcases h_extra with ⟨f, hf₁, hf₀, hf₂, hf₃, hf₄⟩
  have hf_card := hclosed f ⟨p₁, hp₁, hf₁⟩
  have hge1 : 1 ≤ ((P.filter fun p => f ∈ plaqLinks p).erase p₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp₁, hf₁⟩)]; omega
  rcases Finset.card_pos.mp hge1 with ⟨p₅, hp₅⟩
  rw [Finset.mem_erase, Finset.mem_filter] at hp₅
  have hp₅_in := hp₅.2.1; have hp₅₁ := hp₅.1; have hf₅ := hp₅.2.2
  have hp₅₀ : p₅ ≠ (x, ⟨(μ, ν), hμν⟩) := fun h => hf₀ (h ▸ hf₅)
  have hp₅₂ : p₅ ≠ p₂ := fun h => hf₂ (h ▸ hf₅)
  have hp₅₃ : p₅ ≠ p₃ := fun h => hf₃ (h ▸ hf₅)
  have hp₅₄ : p₅ ≠ p₄ := fun h => hf₄ (h ▸ hf₅)
  have hsub : ({(x, ⟨(μ, ν), hμν⟩), p₁, p₂, p₃, p₄, p₅} : Finset (PlaqD D L)) ⊆ P := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard6 : ({(x, ⟨(μ, ν), hμν⟩), p₁, p₂, p₃, p₄, p₅} : Finset (PlaqD D L)).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hp₅₄.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hne34, hp₅₃.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hne23, hne24, hp₅₂.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hne12, hne13, hne14, hp₅₁.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hp₁₀.symm, hp₂₀.symm, hp₃₀.symm, hp₄₀.symm, hp₅₀.symm⟩
  exact hcard6 ▸ Finset.card_le_card hsub

/-- Temporal slab plaquettes at time coordinate `s` (`μ = 0` and root time `s`). -/
def temporalSlabPlaqs {D : ℕ} {L : Fin D → ℕ} (hD : 0 < D) (s : Fin (L ⟨0, hD⟩))
    (P : Finset (PlaqD D L)) : Finset (PlaqD D L) :=
  P.filter fun p => p.2.1.1 = ⟨0, hD⟩ ∧ p.1 ⟨0, hD⟩ = s

private theorem temporal_link_mem_slab {D : ℕ} {L : Fin D → ℕ} (hD : 0 < D)
    {s : Fin (L ⟨0, hD⟩)} {x : SiteD D L} (hxs : x ⟨0, hD⟩ = s) {p : PlaqD D L}
    (hp : (x, ⟨0, hD⟩) ∈ plaqLinks p) :
    p.2.1.1 = ⟨0, hD⟩ ∧ p.1 ⟨0, hD⟩ = s := by
  rcases p with ⟨z, ⟨⟨α, β⟩, hαβ⟩⟩
  rw [mem_plaqLinks_pair_iff] at hp
  dsimp only at hp
  rcases hp with ⟨h0, hx⟩ | ⟨h0, _⟩
  · refine ⟨h0.symm, ?_⟩
    rcases hx with rfl | rfl
    · exact hxs
    · rw [← hxs]
      exact (stepSucc_apply_ne z (fun h => absurd hαβ (by rw [← h0, h]; exact lt_irrefl _))).symm
  · exfalso
    have hlt : α.1 < β.1 := hαβ
    have hβ0 : β.1 = 0 := (congrArg Fin.val h0).symm
    omega

private theorem temporal_plaq_links_endpoints {D : ℕ} {L : Fin D → ℕ} (hD : 0 < D)
    (p : PlaqD D L) (hp0 : p.2.1.1 = ⟨0, hD⟩) :
    ∃ x_s : SiteD D L, ∃ j : Fin D, j ≠ ⟨0, hD⟩ ∧
      p.1 = x_s ∧ p.2.1.2 = j ∧
      (∀ z : SiteD D L, (z, ⟨0, hD⟩) ∈ plaqLinks p ↔ z = x_s ∨ z = stepSucc x_s j) := by
  rcases p with ⟨x, ⟨⟨α, j⟩, hαj⟩⟩
  dsimp only at hp0; subst hp0
  refine ⟨x, j, hαj.ne.symm, rfl, rfl, fun z => ?_⟩
  rw [mem_plaqLinks_pair_iff]
  dsimp only
  constructor
  · rintro (⟨_, hz⟩ | ⟨h, _⟩)
    · exact hz
    · exact absurd h hαj.ne
  · intro hz; left; exact ⟨rfl, hz⟩

/-- If a closed polymer meets temporal slab `s` on a torus with spatial extents `4 ≤ L μ`
(`μ ≠ 0`), at least `4` plaquettes cross slab `s`. -/
theorem temporal_slab_card_ge_girth {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D)
    (hL : ∀ μ : Fin D, μ.1 ≠ 0 → 4 ≤ L μ) (s : Fin (L ⟨0, by omega⟩))
    {P : Finset (PlaqD D L)} (hclosed : NoDanglingLinks P)
    (hne : (temporalSlabPlaqs (by omega) s P).Nonempty) :
    4 ≤ (temporalSlabPlaqs (by omega) s P).card := by
  have hD0 : 0 < D := by omega
  let zeroFin : Fin D := ⟨0, hD0⟩
  let P_s := temporalSlabPlaqs hD0 s P
  have hLspatial : ∀ μ : Fin D, μ ≠ zeroFin → 4 ≤ L μ := fun μ hμ =>
    hL μ (fun h0 => hμ (Fin.ext h0))
  have hL2 : ∀ μ : Fin D, μ ≠ zeroFin → 2 ≤ L μ := fun μ hμ => by have := hLspatial μ hμ; omega
  have hL3 : ∀ μ : Fin D, μ ≠ zeroFin → 3 ≤ L μ := fun μ hμ => by have := hLspatial μ hμ; omega
  rcases hne with ⟨p₀, hp₀_s⟩
  have hp₀ : p₀ ∈ P := (Finset.mem_filter.mp hp₀_s).1
  have hp₀_t := (Finset.mem_filter.mp hp₀_s).2
  rcases temporal_plaq_links_endpoints hD0 p₀ hp₀_t.1 with
    ⟨x₀, i₀, hi₀, hx₀, hi₀_p, hp₀_iff⟩
  have hx₀_s : x₀ zeroFin = s := hx₀ ▸ hp₀_t.2
  have hsuc₀_s : (stepSucc x₀ i₀) zeroFin = s := by
    rw [stepSucc_apply_ne x₀ hi₀.symm]; exact hx₀_s
  let partner_s : ∀ {x : SiteD D L}, x zeroFin = s →
      ∀ {q : PlaqD D L}, q ∈ P_s → (x, zeroFin) ∈ plaqLinks q →
      ∃ q' ∈ P_s.erase q, (x, zeroFin) ∈ plaqLinks q' := by
    intro x hxs q hqs hxq
    have hqP := (Finset.mem_filter.mp hqs).1
    have h2 := hclosed (x, zeroFin) ⟨q, hqP, hxq⟩
    have h1 : 1 ≤ ((P.filter fun p => (x, zeroFin) ∈ plaqLinks p).erase q).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hqP, hxq⟩)]; omega
    rcases Finset.card_pos.mp h1 with ⟨q', hq'⟩
    rw [Finset.mem_erase, Finset.mem_filter] at hq'
    have hq'_t := temporal_link_mem_slab hD0 hxs hq'.2.2
    exact ⟨q', Finset.mem_erase.mpr ⟨hq'.1, Finset.mem_filter.mpr ⟨hq'.2.1, hq'_t⟩⟩, hq'.2.2⟩
  have he₀₁ : (x₀, zeroFin) ∈ plaqLinks p₀ := (hp₀_iff x₀).mpr (Or.inl rfl)
  have he₀₂ : (stepSucc x₀ i₀, zeroFin) ∈ plaqLinks p₀ := (hp₀_iff _).mpr (Or.inr rfl)
  obtain ⟨p₁, hp₁_er, he₁₁⟩ := partner_s hx₀_s hp₀_s he₀₁
  obtain ⟨p₂, hp₂_er, he₂₂⟩ := partner_s hsuc₀_s hp₀_s he₀₂
  have hp₁_s := (Finset.mem_erase.mp hp₁_er).2
  have hp₂_s := (Finset.mem_erase.mp hp₂_er).2
  have hp₁₀ : p₁ ≠ p₀ := (Finset.mem_erase.mp hp₁_er).1
  have hp₂₀ : p₂ ≠ p₀ := (Finset.mem_erase.mp hp₂_er).1
  have hp₁_t := (Finset.mem_filter.mp hp₁_s).2
  have hp₂_t := (Finset.mem_filter.mp hp₂_s).2
  rcases temporal_plaq_links_endpoints hD0 p₁ hp₁_t.1 with
    ⟨x₁, j₁, hj₁, hx₁, hj₁_p, hp₁_iff⟩
  rcases temporal_plaq_links_endpoints hD0 p₂ hp₂_t.1 with
    ⟨x₂, j₂, hj₂, hx₂, hj₂_p, hp₂_iff⟩
  have hx₀_ne_suc : x₀ ≠ stepSucc x₀ i₀ :=
    (stepSucc_ne_self x₀ i₀ (hL2 i₀ hi₀)).symm
  have hp₁₂ : p₁ ≠ p₂ := by
    intro heq
    have h1 := (hp₁_iff x₀).mp he₁₁
    have h2 := (hp₁_iff (stepSucc x₀ i₀)).mp (heq ▸ he₂₂)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hx₀_ne_suc (h1.trans h2.symm)
    · have hij : j₁ = i₀ := by
        by_contra hne
        have hc := congrArg (fun w : SiteD D L => w i₀) h2
        rw [stepSucc_apply_same, stepSucc_apply_ne x₁ (fun h => hne h.symm), ← h1] at hc
        exact finWrapSucc_ne_self_of_two (hL2 i₀ hi₀) (x₀ i₀) hc
      exact hp₁₀ (PlaqD.ext_coords (hx₁.trans (h1.symm.trans hx₀.symm))
        (hp₁_t.1.trans hp₀_t.1.symm) (hj₁_p.trans (hij.trans hi₀_p.symm)))
    · have hij : j₁ = i₀ := by
        by_contra hne
        have hc := congrArg (fun w : SiteD D L => w i₀) h1
        have hc2 := congrArg (fun w : SiteD D L => w i₀) h2
        rw [stepSucc_apply_same] at hc2
        rw [stepSucc_apply_ne x₁ (fun h => hne h.symm)] at hc
        exact finWrapSucc_ne_self_of_two (hL2 i₀ hi₀) (x₀ i₀) (hc2.trans hc.symm)
      subst hij
      exfalso
      have h2' : stepSucc (stepSucc x₀ j₁) j₁ = x₀ := by rw [h2]; exact h1.symm
      have hc := congrArg (fun w : SiteD D L => w j₁) h2'
      simp only [stepSucc_apply_same] at hc
      exact finWrapSucc_succ_ne_self_of_three (hL3 j₁ hj₁) (x₀ j₁) hc
    · exact hx₀_ne_suc (h1.trans h2.symm)
  obtain ⟨y₁, hy₁_in, hy₁_ne₀, hy₁_step⟩ : ∃ y₁ : SiteD D L,
      (y₁, zeroFin) ∈ plaqLinks p₁ ∧ y₁ ≠ x₀ ∧
      (y₁ = stepSucc x₀ j₁ ∨ stepSucc y₁ j₁ = x₀) := by
    rcases (hp₁_iff x₀).mp he₁₁ with h0 | h0
    · refine ⟨stepSucc x₁ j₁, (hp₁_iff _).mpr (Or.inr rfl), ?_, Or.inl (by rw [← h0])⟩
      rw [← h0]; exact stepSucc_ne_self _ j₁ (hL2 j₁ hj₁)
    · refine ⟨x₁, (hp₁_iff _).mpr (Or.inl rfl), ?_, Or.inr h0.symm⟩
      rw [h0]; exact (stepSucc_ne_self _ j₁ (hL2 j₁ hj₁)).symm
  obtain ⟨y₂, hy₂_in, hy₂_ne_suc, hy₂_step, hy₂_cov⟩ : ∃ y₂ : SiteD D L,
      (y₂, zeroFin) ∈ plaqLinks p₂ ∧ y₂ ≠ stepSucc x₀ i₀ ∧
      (y₂ = stepSucc (stepSucc x₀ i₀) j₂ ∨ stepSucc y₂ j₂ = stepSucc x₀ i₀) ∧
      (∀ z, (z, zeroFin) ∈ plaqLinks p₂ → z = stepSucc x₀ i₀ ∨ z = y₂) := by
    rcases (hp₂_iff (stepSucc x₀ i₀)).mp he₂₂ with h0 | h0
    · refine ⟨stepSucc x₂ j₂, (hp₂_iff _).mpr (Or.inr rfl), ?_, Or.inl (by rw [← h0]),
        fun z hz => by
          rcases (hp₂_iff z).mp hz with hz' | hz'
          · exact Or.inl (hz'.trans h0.symm)
          · exact Or.inr hz'⟩
      rw [← h0]; exact stepSucc_ne_self _ j₂ (hL2 j₂ hj₂)
    · refine ⟨x₂, (hp₂_iff _).mpr (Or.inl rfl), ?_, Or.inr h0.symm, fun z hz => ?_⟩
      · rw [h0]; exact (stepSucc_ne_self _ j₂ (hL2 j₂ hj₂)).symm
      · rcases (hp₂_iff z).mp hz with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl h0.symm
  have hy₁_s : y₁ zeroFin = s := by
    rcases hy₁_step with rfl | hs
    · rw [stepSucc_apply_ne x₀ hj₁.symm]; exact hx₀_s
    · rw [← hx₀_s, ← hs, stepSucc_apply_ne y₁ hj₁.symm]
  have hy₁_ne_suc : y₁ ≠ stepSucc x₀ i₀ := by
    intro h
    apply hp₁₀
    rcases hy₁_step with hs | hs
    · have hij : j₁ = i₀ := by
        by_contra hne
        have hc := congrArg (fun w : SiteD D L => w i₀) (hs.symm.trans h)
        rw [stepSucc_apply_ne x₀ (fun he => hne he.symm), stepSucc_apply_same] at hc
        exact finWrapSucc_ne_self_of_two (hL2 i₀ hi₀) (x₀ i₀) hc.symm
      subst hij
      rcases (hp₁_iff x₀).mp he₁₁ with h0 | h0
      · exact PlaqD.ext_coords (hx₁.trans (h0.symm.trans hx₀.symm))
          (hp₁_t.1.trans hp₀_t.1.symm) (hj₁_p.trans hi₀_p.symm)
      · exfalso
        rcases (hp₁_iff y₁).mp hy₁_in with hy1_x1 | hy1_x1
        · have h2' : stepSucc (stepSucc x₁ j₁) j₁ = x₁ := by
            rw [← h0, ← hs, hy1_x1]
          have hc := congrArg (fun w : SiteD D L => w j₁) h2'
          simp only [stepSucc_apply_same] at hc
          exact finWrapSucc_succ_ne_self_of_three (hL3 j₁ hj₁) (x₁ j₁) hc
        · exact hy₁_ne₀ (hy1_x1.trans h0.symm)
    · have hij : j₁ = i₀ := by
        by_contra hne
        have hc := congrArg (fun w : SiteD D L => w i₀) (h ▸ hs)
        rw [stepSucc_apply_ne _ (fun he => hne he.symm), stepSucc_apply_same] at hc
        exact finWrapSucc_ne_self_of_two (hL2 i₀ hi₀) (x₀ i₀) hc
      subst hij
      exfalso
      have hc := congrArg (fun w : SiteD D L => w j₁) (h ▸ hs)
      simp only [stepSucc_apply_same] at hc
      exact finWrapSucc_succ_ne_self_of_three (hL3 j₁ hj₁) (x₀ j₁) hc
  have hy₁_ne_y₂ : y₁ ≠ y₂ := by
    intro h12
    by_cases hj12 : j₁ = j₂
    · subst hj12
      by_cases hj1i : j₁ = i₀
      · subst hj1i
        rcases hy₁_step with hs1 | hs1 <;> rcases hy₂_step with hs2 | hs2
        · have hxeq := stepSucc_inj j₁ (hs1.symm.trans (h12.trans hs2))
          have hc := congrArg (fun w : SiteD D L => w j₁) hxeq
          rw [stepSucc_apply_same] at hc
          exact finWrapSucc_ne_self_of_two (hL2 j₁ hj₁) (x₀ j₁) hc.symm
        · exact hy₁_ne_suc hs1
        · have hs1' : y₁ = stepPred x₀ j₁ := by rw [← hs1, stepPred_stepSucc]
          have heq := congrArg (fun w : SiteD D L => w j₁) (hs2.symm.trans (h12.symm.trans hs1'))
          rw [stepSucc_apply_same, stepSucc_apply_same, stepPred_apply_same] at heq
          exact finWrapSucc_succ_ne_pred_of_four (hLspatial j₁ hj₁) (x₀ j₁) heq
        · have hloop : stepSucc x₀ j₁ = x₀ := by rw [← hs2, ← h12, hs1]
          exact (stepSucc_ne_self x₀ j₁ (hL2 j₁ hj₁)) hloop
      · have h1 := congrArg (fun w : SiteD D L => w i₀) h12
        have hy1_i : y₁ i₀ = x₀ i₀ := by
          rcases hy₁_step with rfl | hs
          · exact stepSucc_apply_ne x₀ (Ne.symm hj1i)
          · rw [← hs, stepSucc_apply_ne y₁ (Ne.symm hj1i)]
        have hy2_i : y₂ i₀ = finWrapSucc (x₀ i₀) := by
          rcases hy₂_step with rfl | hs
          · rw [stepSucc_apply_ne _ (Ne.symm hj1i), stepSucc_apply_same]
          · rw [← stepSucc_apply_same x₀ i₀, ← hs, stepSucc_apply_ne y₂ (Ne.symm hj1i)]
        rw [hy1_i, hy2_i] at h1
        exact finWrapSucc_ne_self_of_two (hL2 i₀ hi₀) (x₀ i₀) h1.symm
    · have h1_j := congrArg (fun w : SiteD D L => w j₁) h12
      by_cases hj2i : j₁ = i₀
      · subst hj2i
        have hy2_j : y₂ j₁ = finWrapSucc (x₀ j₁) := by
          rcases hy₂_step with rfl | hs
          · rw [stepSucc_apply_ne _ hj12, stepSucc_apply_same]
          · rw [← stepSucc_apply_same x₀ j₁, ← hs, stepSucc_apply_ne y₂ hj12]
        rcases hy₁_step with rfl | hs
        · rw [h12] at *; exact hy₁_ne_suc rfl
        · have hs1' : y₁ = stepPred x₀ j₁ := by rw [← hs, stepPred_stepSucc]
          rw [hs1', stepPred_apply_same, hy2_j] at h1_j
          exact finWrapSucc_ne_finWrapPred_of_three (hL3 j₁ hj₁) (x₀ j₁) h1_j.symm
      · have hy2_j : y₂ j₁ = x₀ j₁ := by
          rcases hy₂_step with rfl | hs
          · rw [stepSucc_apply_ne _ hj12, stepSucc_apply_ne x₀ hj2i]
          · rw [← stepSucc_apply_ne x₀ hj2i, ← hs, stepSucc_apply_ne y₂ hj12]
        rw [hy2_j] at h1_j
        rcases hy₁_step with rfl | hs
        · rw [stepSucc_apply_same] at h1_j
          exact finWrapSucc_ne_self_of_two (hL2 j₁ hj₁) (x₀ j₁) h1_j
        · have hs1' : y₁ = stepPred x₀ j₁ := by rw [← hs, stepPred_stepSucc]
          rw [hs1', stepPred_apply_same] at h1_j
          exact finWrapPred_ne_self_of_two (hL2 j₁ hj₁) (x₀ j₁) h1_j
  obtain ⟨p₃, hp₃_er, he₃₃⟩ := partner_s hy₁_s hp₁_s hy₁_in
  have hp₃_s := (Finset.mem_erase.mp hp₃_er).2
  have hp₃₁ : p₃ ≠ p₁ := (Finset.mem_erase.mp hp₃_er).1
  have hp₃₀ : p₃ ≠ p₀ := fun h => by
    rcases (hp₀_iff y₁).mp (h ▸ he₃₃) with h0 | h0
    · exact hy₁_ne₀ h0
    · exact hy₁_ne_suc h0
  have hp₃₂ : p₃ ≠ p₂ := fun h => by
    rcases hy₂_cov y₁ (h ▸ he₃₃) with h2 | h2
    · exact hy₁_ne_suc h2
    · exact hy₁_ne_y₂ h2
  have hsub : ({p₀, p₁, p₂, p₃} : Finset (PlaqD D L)) ⊆ P_s := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({p₀, p₁, p₂, p₃} : Finset (PlaqD D L)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hp₃₂.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hp₁₂, hp₃₁.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hp₁₀.symm, hp₂₀.symm, hp₃₀.symm⟩
  exact hcard4 ▸ Finset.card_le_card hsub

end PlaquetteGirth

end
end BotgeAnalysisLean
