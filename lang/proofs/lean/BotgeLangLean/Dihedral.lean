/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/

/-!
# Dihedral Group $D_4$ for Spatial Emote Symmetry

Represents the 8-element dihedral group $D_4$ acting on 2D emote coordinates.
Every element has canonical form `(rot : Fin 4, flip : Bool)` corresponding to
`flipH` applied conditionally (`flip`) followed by counter-clockwise rotation
by `90 * rot.val` degrees (or `r^rot * s^flip` in group presentation).
-/

namespace BotgeLangLean

/-- Canonical element of the dihedral symmetry group $D_4$. -/
structure Dihedral where
  /-- Quarter-turn rotation count modulo 4 (0, 90, 180, 270 degrees). -/
  rot : Fin 4
  /-- Whether a horizontal reflection precedes the rotation. -/
  flip : Bool
  deriving DecidableEq, Repr, Inhabited

namespace Dihedral

/-- Identity symmetry ($0^\circ$, no reflection). -/
def id : Dihedral := ⟨0, false⟩

/-- $90^\circ$ rotation. -/
def rot90 : Dihedral := ⟨1, false⟩

/-- $180^\circ$ rotation. -/
def rot180 : Dihedral := ⟨2, false⟩

/-- $270^\circ$ rotation. -/
def rot270 : Dihedral := ⟨3, false⟩

/-- Horizontal reflection ($x \mapsto -x$). -/
def flipH : Dihedral := ⟨0, true⟩

/-- Vertical reflection ($y \mapsto -y$), equal to `rot180 ∘ flipH`. -/
def flipV : Dihedral := ⟨2, true⟩

/-- Group multiplication `compose outer inner` (apply `inner` first, then `outer`). -/
def mul (outer inner : Dihedral) : Dihedral :=
  let innerRot : Fin 4 := if outer.flip then -inner.rot else inner.rot
  ⟨outer.rot + innerRot, Bool.xor outer.flip inner.flip⟩

/-- Group inverse in $D_4$. -/
def inv (g : Dihedral) : Dihedral :=
  ⟨if g.flip then g.rot else -g.rot, g.flip⟩

/-- Action on signed centered pixel coordinates `(x, y)`. -/
def act (g : Dihedral) (p : Int × Int) : Int × Int :=
  let (x0, y0) := if g.flip then (-p.1, p.2) else p
  match g.rot with
  | ⟨0, _⟩ => (x0, y0)
  | ⟨1, _⟩ => (-y0, x0)
  | ⟨2, _⟩ => (-x0, -y0)
  | ⟨3, _⟩ => (y0, -x0)

/-- Rotation angle in degrees (`0`, `90`, `180`, or `270`). -/
def degrees (g : Dihedral) : Nat :=
  g.rot.val * 90

private theorem fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

theorem mul_assoc (a b c : Dihedral) : mul (mul a b) c = mul a (mul b c) := by
  cases a with | mk ar af =>
  cases b with | mk br bf =>
  cases c with | mk cr cf =>
  cases af <;> cases bf <;> cases cf <;> revert ar br cr <;>
    refine fin4_elim ?_ ?_ ?_ ?_ <;> refine fin4_elim ?_ ?_ ?_ ?_ <;>
    refine fin4_elim rfl rfl rfl rfl

theorem id_mul (g : Dihedral) : mul id g = g := by
  cases g with | mk r f =>
  cases f <;> revert r <;> exact fin4_elim rfl rfl rfl rfl

theorem mul_id (g : Dihedral) : mul g id = g := by
  cases g with | mk r f =>
  cases f <;> revert r <;> exact fin4_elim rfl rfl rfl rfl

theorem mul_inv (g : Dihedral) : mul g (inv g) = id := by
  cases g with | mk r f =>
  cases f <;> revert r <;> exact fin4_elim rfl rfl rfl rfl

theorem inv_mul (g : Dihedral) : mul (inv g) g = id := by
  cases g with | mk r f =>
  cases f <;> revert r <;> exact fin4_elim rfl rfl rfl rfl

theorem dihedral_relation : mul (mul flipH rot90) flipH = rot270 := by
  rfl

theorem flipH_involutive (g : Dihedral) : mul flipH (mul flipH g) = g := by
  rw [← mul_assoc]
  exact id_mul g

theorem flipV_involutive (g : Dihedral) : mul flipV (mul flipV g) = g := by
  rw [← mul_assoc]
  exact id_mul g

theorem rot90_order_four : mul rot90 (mul rot90 (mul rot90 rot90)) = id := by
  rfl

theorem act_id (p : Int × Int) : act id p = p := by
  cases p
  rfl

theorem act_mul (a b : Dihedral) (p : Int × Int) : act (mul a b) p = act a (act b p) := by
  cases a with | mk ar af =>
  cases b with | mk br bf =>
  cases p with | mk x y =>
  cases af <;> cases bf <;> revert ar br <;>
    refine fin4_elim ?_ ?_ ?_ ?_ <;> refine fin4_elim ?_ ?_ ?_ ?_ <;>
    simp [mul, act, Fin.add_def, Fin.neg_def, Int.neg_neg] <;> rfl

end Dihedral

end BotgeLangLean
