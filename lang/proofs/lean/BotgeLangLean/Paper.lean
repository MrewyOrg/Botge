/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeLangLean.Soundness
import BotgeLangLean.Json

/-!
# Formal Specification Theorem Index

Re-exports and ties every named theorem in `lang/docs/botge-lang.tex` to its
zero-backdoor Lean 4 proof.
-/

namespace BotgeLangLean.Paper

/-- `thm:dihedral-group`: $D_4$ multiplication is associative with identities, inverses, and
    the defining dihedral relation $s \cdot r \cdot s = r^{-1}$. -/
theorem thm_dihedral_group (a b c g : Dihedral) :
    Dihedral.mul (Dihedral.mul a b) c = Dihedral.mul a (Dihedral.mul b c) ∧
    Dihedral.mul Dihedral.id g = g ∧
    Dihedral.mul g Dihedral.id = g ∧
    Dihedral.mul g (Dihedral.inv g) = Dihedral.id ∧
    Dihedral.mul (Dihedral.inv g) g = Dihedral.id ∧
    Dihedral.mul (Dihedral.mul Dihedral.flipH Dihedral.rot90) Dihedral.flipH = Dihedral.rot270 :=
  ⟨Dihedral.mul_assoc a b c, Dihedral.id_mul g, Dihedral.mul_id g,
    Dihedral.mul_inv g, Dihedral.inv_mul g, Dihedral.dihedral_relation⟩

/-- `prop:dihedral-action`: Coordinate action is a left group action of $D_4$ on $\mathbb{Z}^2$. -/
theorem prop_dihedral_action (a b : Dihedral) (p : Int × Int) :
    Dihedral.act Dihedral.id p = p ∧
    Dihedral.act (Dihedral.mul a b) p = Dihedral.act a (Dihedral.act b p) :=
  ⟨Dihedral.act_id p, Dihedral.act_mul a b p⟩

/-- `prop:temporal-bounds`: All temporal combinators preserve exact rational/denominator bounds,
    `reverse² = id`, and `freeze` absorbs `reverse`, `speed`, and `loop`. -/
theorem prop_temporal_bounds (t next : TemporalTransform) (rawMs : Option Nat)
    (kn kd num den n : Nat) :
    TemporalTransform.Valid TemporalTransform.id ∧
    (TemporalTransform.Valid t →
      TemporalTransform.applySpeed kn kd t = some next →
      TemporalTransform.Valid next) ∧
    (TemporalTransform.Valid t → TemporalTransform.Valid (TemporalTransform.applyReverse t)) ∧
    (TemporalTransform.applyFreeze num den t = some next → TemporalTransform.Valid next) ∧
    (TemporalTransform.Valid t →
      TemporalTransform.applyLoop n t = some next →
      TemporalTransform.Valid next) ∧
    TemporalTransform.applyReverse (TemporalTransform.applyReverse t) = t ∧
    TemporalTransform.effectiveDurationMs rawMs (.frozen num den) = none ∧
    TemporalTransform.applyReverse (.frozen num den) = .frozen num den ∧
    (TemporalTransform.applySpeed kn kd (.frozen num den) = some next →
      next = .frozen num den) ∧
    (TemporalTransform.applyLoop n (.frozen num den) = some next →
      next = .frozen num den) :=
  ⟨TemporalTransform.id_valid,
    fun ht hs => TemporalTransform.applySpeed_valid ht hs,
    fun ht => TemporalTransform.applyReverse_valid ht,
    fun hf => TemporalTransform.applyFreeze_valid hf,
    fun ht hl => TemporalTransform.applyLoop_valid ht hl,
    TemporalTransform.reverse_involutive t,
    TemporalTransform.freeze_duration_none rawMs num den,
    TemporalTransform.freeze_absorbs_reverse num den,
    fun hs => TemporalTransform.freeze_absorbs_speed kn kd num den hs,
    fun hl => TemporalTransform.freeze_absorbs_loop n num den hl⟩

/-- `prop:color-algebra`: Color transforms preserve `[0, 359]` hue, `[0, 10000]` opacity,
    and byte RGB invariants; `invert² = id`, `grayscale² = grayscale`, hue adds mod 360. -/
theorem prop_color_algebra (c next : ColorTransform) (a b : Int) (rgb : Rgb) (bps : Nat) :
    ColorTransform.Valid ColorTransform.id ∧
    (ColorTransform.Valid c → ColorTransform.Valid (ColorTransform.applyInvert c)) ∧
    (ColorTransform.Valid c → ColorTransform.Valid (ColorTransform.applyGrayscale c)) ∧
    (ColorTransform.Valid c → ColorTransform.Valid (ColorTransform.applyHue a c)) ∧
    (ColorTransform.Valid c →
      ColorTransform.applyTint rgb c = some next →
      ColorTransform.Valid next) ∧
    (ColorTransform.Valid c →
      ColorTransform.applyOpacity bps c = some next →
      ColorTransform.Valid next) ∧
    ColorTransform.applyInvert (ColorTransform.applyInvert c) = c ∧
    ColorTransform.applyGrayscale (ColorTransform.applyGrayscale c) =
      ColorTransform.applyGrayscale c ∧
    (ColorTransform.applyHue b (ColorTransform.applyHue a c)).hueDeg =
      (c.hueDeg + ColorTransform.normHue a + ColorTransform.normHue b) % 360 :=
  ⟨ColorTransform.id_valid,
    fun hc => ColorTransform.applyInvert_valid hc,
    fun hc => ColorTransform.applyGrayscale_valid hc,
    fun hc => ColorTransform.applyHue_valid a hc,
    fun hc ht => ColorTransform.applyTint_valid hc ht,
    fun hc ho => ColorTransform.applyOpacity_valid hc ho,
    ColorTransform.invert_involutive c,
    ColorTransform.grayscale_idempotent c,
    ColorTransform.hue_mod_add a b c⟩

/-- `thm:budget-soundness`: Every compiled [`RenderPlan`] satisfies the `1..=32` input bound,
    preserves input order across column flattening, and enforces all transform invariants. -/
theorem thm_budget_soundness {prog : Program} {isOverlay : String → Bool} {plan : RenderPlan}
    (h : compileProgram prog isOverlay = .ok plan) : plan.BudgetSound :=
  compileProgram_budget_sound h

/-- `thm:end-to-end-budget`: End-to-end [`compileRequest`] from source string to [`RenderPlan`]
    preserves `BudgetSound`. -/
theorem thm_end_to_end_budget {req : CompileRequest} {plan : RenderPlan}
    (h : compileRequest req = .ok plan) : plan.BudgetSound :=
  compileRequest_budget_sound h

/-- `thm:rewrite-soundness`: Nested operators fuse identically under `compileExpr`. -/
theorem thm_rewrite_soundness (e : EmoteExpr) :
    compileExpr (.rotate (.rotate e .deg90) .deg270) = compileExpr e ∧
    compileExpr (.flipH (.flipH e)) = compileExpr e ∧
    compileExpr (.flipV (.flipV e)) = compileExpr e ∧
    compileExpr (.invert (.invert e)) = compileExpr e ∧
    compileExpr (.grayscale (.grayscale e)) = compileExpr (.grayscale e) ∧
    compileExpr (.reverse (.reverse e)) = compileExpr e :=
  ⟨compileExpr_rotate_fusion e, compileExpr_flipH_cancel e, compileExpr_flipV_cancel e,
    compileExpr_invert_cancel e, compileExpr_grayscale_idem e, compileExpr_reverse_cancel e⟩

/-- `prop:plain-stack`: Space-separated plain emote tokens compile in exact order. -/
theorem prop_plain_stack (tokens : List String) (isOverlay : String → Bool)
    (hne : ¬tokens.isEmpty) (hle : tokens.length ≤ MAX_INPUTS)
    (htok : ∀ t, t ∈ tokens → !t.isEmpty) {plan : RenderPlan}
    (h : compileProgram (tokens.map .emote) isOverlay = .ok plan) :
    plan.items.map (·.token) = tokens :=
  compile_plain_stack_tokens tokens isOverlay hne hle htok h

/-- `rem:empty-reject`: Empty source programs fail deterministically with `empty_program`. -/
theorem rem_empty_reject :
    parseProgram "" = .error ⟨"empty_program", "Provide at least one emote."⟩ :=
  parseProgram_empty_err

end BotgeLangLean.Paper
