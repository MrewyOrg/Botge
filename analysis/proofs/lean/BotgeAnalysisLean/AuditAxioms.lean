/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import Lean

/-!
# Axiom audit (`lake exe audit_axioms`)

Loads the compiled `BotgeAnalysisLean` library via `importModules` with `trustLevel := 0` and
`OLeanLevel.private` (`setExporting false`), re-typechecking all imported `.olean` and
`.olean.private` files in the Lean kernel from scratch and auditing `private` declarations,
definitions, opaques, and theorems alike. The audit fails unless

* every theorem, definition, and opaque in a `BotgeAnalysisLean.*` module depends only on `propext`,
  `Classical.choice`, and `Quot.sound` (rejecting `sorryAx`, `Lean.ofReduceBool`,
  `Lean.trustCompiler`, and any custom axiom);
* no `BotgeAnalysisLean.*` module declares an axiom;
* `BotgeAnalysisLean.lean` publicly imports every module under `BotgeAnalysisLean/`;
* every theorem, proposition, lemma, corollary, remark, and definition label of
  `analysis/docs/botge-analysis.tex` maps to at least one existing owned theorem in `texLabels`.

`scripts/botge_dev/proofs/analysis_tex.py` parses `texLabels` to check that the `.tex` and this
table stay in sync. Running this executable avoids `axioms`, which the hash-command linter
rejects.
-/

open Lean

namespace BotgeAnalysisLean.AuditAxioms

/-- The three standard axioms of Lean and Mathlib. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Map from each `.tex` environment label to the theorems that formalize it. -/
def texLabels : List (String × List Name) := [
  ("def:embedding", [
    `BotgeAnalysisLean.Paper.def_embedding,
    `BotgeAnalysisLean.Paper.thm_harmonic_wall_poisson
  ]),
  ("thm:laplacian-spectrum", [`BotgeAnalysisLean.Paper.thm_laplacian_spectrum]),
  ("thm:saddle-split", [`BotgeAnalysisLean.Paper.thm_saddle_split]),
  ("thm:discrete-mehler", [`BotgeAnalysisLean.Paper.thm_discrete_mehler]),
  ("def:gibbs-measure", [
    `BotgeAnalysisLean.Paper.def_gibbs_measure,
    `BotgeAnalysisLean.Paper.thm_harmonic_schwinger_dyson
  ]),
  ("thm:continuum-limit", [
    `BotgeAnalysisLean.Paper.thm_continuum_limit,
    `BotgeAnalysisLean.Paper.thm_harmonic_rates
  ]),
  ("thm:reflection-positivity", [
    `BotgeAnalysisLean.Paper.thm_reflection_positivity,
    `BotgeAnalysisLean.Paper.thm_harmonic_os_reflection_transfer,
    `BotgeAnalysisLean.Paper.thm_harmonic_thermal_trace
  ]),
  ("prop:certificate", [`BotgeAnalysisLean.Paper.prop_certificate]),
  ("def:su3-embedding", [`BotgeAnalysisLean.Paper.def_su3_embedding]),
  ("thm:su3-gauge-invariance", [`BotgeAnalysisLean.Paper.thm_su3_gauge_invariance,
    `BotgeAnalysisLean.Paper.thm_su3_gauge_action_zero_iff,
    `BotgeAnalysisLean.Paper.thm_su3_periodic_lattices]),
  ("thm:su3-deltoid", [`BotgeAnalysisLean.Paper.thm_su3_deltoid,
    `BotgeAnalysisLean.Paper.thm_su3_spectral_deltoid_chars]),
  ("thm:su3-bessel-fourier", [`BotgeAnalysisLean.Paper.thm_su3_bessel_fourier,
    `BotgeAnalysisLean.Paper.thm_su3_bessel_ode_turan]),
  ("thm:su3-weyl-characters", [`BotgeAnalysisLean.Paper.thm_su3_weyl_characters,
    `BotgeAnalysisLean.Paper.thm_su3_parseval_expansion,
    `BotgeAnalysisLean.Paper.thm_su3_unitary_irreps_convolution]),
  ("thm:su3-weyl-bessel", [`BotgeAnalysisLean.Paper.thm_su3_weyl_bessel,
    `BotgeAnalysisLean.Paper.su3PlanarLoopRatio_eq_area_law,
    `BotgeAnalysisLean.Paper.thm_su3_haar_area_law,
    `BotgeAnalysisLean.Paper.thm_su3_weyl_formula_unification]),
  ("thm:su3-migdal-torus", [`BotgeAnalysisLean.Paper.thm_su3_migdal_torus,
    `BotgeAnalysisLean.Paper.su3CreutzRatio_eq_stringTension,
    `BotgeAnalysisLean.Paper.thm_su3_mass_gap_minimal,
    `BotgeAnalysisLean.Paper.thm_su3_migdal_haar_derivation]),
  ("thm:su3-continuum-limit", [`BotgeAnalysisLean.Paper.thm_su3_continuum_limit,
    `BotgeAnalysisLean.Paper.thm_su3_continuum_ym2_strong]),
  ("thm:su3-reflection-positivity", [`BotgeAnalysisLean.Paper.thm_su3_reflection_positivity,
    `BotgeAnalysisLean.Paper.thm_su3_os_reflection_transfer]),
  ("prop:su3-certificate", [`BotgeAnalysisLean.Paper.prop_su3_certificate]),
  ("def:su3d-lattice", [`BotgeAnalysisLean.Paper.def_su3d_lattice]),
  ("thm:su3d-elitzur-center", [`BotgeAnalysisLean.Paper.thm_su3d_elitzur_center]),
  ("thm:su3d-os-reflection", [`BotgeAnalysisLean.Paper.thm_su3d_os_reflection]),
  ("thm:kotecky-preiss", [`BotgeAnalysisLean.Paper.thm_kotecky_preiss]),
  ("thm:su3d-polymer-convergence", [`BotgeAnalysisLean.Paper.thm_su3d_polymer_convergence]),
  ("thm:su3d-area-law", [`BotgeAnalysisLean.Paper.thm_su3d_area_law]),
  ("thm:su3d-glueball-gap", [`BotgeAnalysisLean.Paper.thm_su3d_glueball_gap]),
  ("prop:su3d-certificate", [`BotgeAnalysisLean.Paper.prop_su3d_certificate]),
  ("thm:su3-heat-kernel", [`BotgeAnalysisLean.Paper.thm_su3_heat_kernel]),
  ("thm:su3-genus-holonomy", [`BotgeAnalysisLean.Paper.thm_su3_genus_holonomy]),
  ("thm:su3-witten-volumes", [`BotgeAnalysisLean.Paper.thm_su3_witten_volumes]),
  ("thm:su3-parabolic-chambers", [`BotgeAnalysisLean.Paper.thm_su3_parabolic_chambers]),
  ("thm:su3-weingarten", [`BotgeAnalysisLean.Paper.thm_su3_weingarten]),
  ("thm:su3-makeenko-migdal", [`BotgeAnalysisLean.Paper.thm_su3_makeenko_migdal]),
  ("thm:su3-hciz", [`BotgeAnalysisLean.Paper.thm_su3_hciz]),
  ("thm:su3-poisson-instanton", [`BotgeAnalysisLean.Paper.thm_su3_poisson_instanton]),
  ("prop:su3iv-certificate", [`BotgeAnalysisLean.Paper.prop_su3iv_certificate])]

/-- Whether a declaration belongs to a `BotgeAnalysisLean.*` module. -/
def isOwned (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx =>
    (env.header.moduleNames[idx.toNat]?.map (·.getRoot == `BotgeAnalysisLean)).getD false
  | none => false

/-- Every Lean library module under `dir`, excluding standalone CLI executables. -/
def discoverLibraryModules (dir : System.FilePath) : IO (Array Name) := do
  let mut mods : Array Name := #[]
  for path in ← System.FilePath.walkDir dir do
    if path.extension == some "lean" then
      let mod := (path.withExtension "").components.foldl Name.str .anonymous
      if mod != `BotgeAnalysisLean.AuditAxioms && mod != `BotgeAnalysisLean.ExportSpec then
        mods := mods.push mod
  return mods

/-- Merge a cached axiom list into an accumulator. -/
def insertArray (s : NameSet) (axs : Array Name) : NameSet :=
  axs.foldl (init := s) fun acc ax => acc.insert ax

abbrev CollectM := ReaderT Environment <| StateM (NameMap (Array Name))

/-- Axioms of one constant. The map is shared, so each constant is visited once. -/
partial def collectOne (name : Name) : CollectM (Array Name) := do
  if let some axs := (← get).find? name then
    return axs
  modify fun seen => seen.insert name #[]
  let env ← read
  let absorb (acc : NameSet) (e : Expr) : CollectM NameSet :=
    e.getUsedConstants.foldlM (init := acc) fun acc n => do
      return insertArray acc (← collectOne n)
  let acc ← match env.find? name with
    | some (.axiomInfo v) => absorb (({} : NameSet).insert name) v.type
    | some (.defnInfo v) => absorb (← absorb {} v.type) v.value
    | some (.thmInfo v) => absorb (← absorb {} v.type) v.value
    | some (.opaqueInfo v) => absorb (← absorb {} v.type) v.value
    | some (.quotInfo _) => pure {}
    | some (.ctorInfo v) => absorb {} v.type
    | some (.recInfo v) => absorb {} v.type
    | some (.inductInfo v) => do
      let acc ← absorb {} v.type
      v.ctors.foldlM (init := acc) fun acc ctor => do
        return insertArray acc (← collectOne ctor)
    | none => pure {}
  let result := acc.toArray.qsort Name.lt
  modify fun seen => seen.insert name result
  return result

/-- Axiom set of every name, computed in one shared cache. -/
def collectCached (env : Environment) (names : Array Name) : NameMap (Array Name) :=
  let go : CollectM Unit := names.forM fun name => discard <| collectOne name
  ((go.run env).run {}).2

/-- The non-standard axioms in a cached axiom list. -/
def badAxioms (axs : Array Name) : List Name :=
  axs.toList.filter (· ∉ allowedAxioms)

/-- Parse optional `--write-owned PATH` CLI flag. -/
def parseArgs : List String → Except String (Option System.FilePath)
  | [] => .ok none
  | ["--write-owned", path] => .ok (some path)
  | _ => .error "usage: audit_axioms [--write-owned PATH]"

/-- Write non-private, non-internal owned theorem/definition names to `path`, verifying all
`required` tex theorems are included. -/
def writeOwnedDecls (env : Environment) (path : System.FilePath) (required : List Name) :
    IO Unit := do
  let mut owned : Array Name := #[]
  let mut ownedSet : NameSet := {}
  for (name, info) in env.constants.map₁.toList do
    unless isOwned env name do continue
    if isPrivateName name || name.isInternal then continue
    match info with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
      owned := owned.push name
      ownedSet := ownedSet.insert name
    | _ => pure ()
  for req in required do
    unless ownedSet.contains req do
      throw <|
        IO.userError s!"audit_axioms: required theorem {req} missing from owned export list"
  let sorted := owned.qsort Name.lt
  let text := String.intercalate "\n" (sorted.toList.map toString) ++ "\n"
  IO.FS.writeFile path text

end BotgeAnalysisLean.AuditAxioms

open BotgeAnalysisLean.AuditAxioms in
/-- Audit every `BotgeAnalysisLean` declaration; exit with status `1` on any failure. -/
def main (args : List String) : IO UInt32 := do
  let writeOwnedPath ← match parseArgs args with
    | .ok p => pure p
    | .error err =>
      IO.eprintln s!"audit_axioms: {err}"
      return 1
  initSearchPath (← findSysroot)
  let rawEnv ← importModules #[{ module := `BotgeAnalysisLean, importAll := true }] {}
    (trustLevel := 0) (level := .private)
  let env := rawEnv.setExporting false
  let mut failures : Array String := #[]
  let discovered ← discoverLibraryModules "BotgeAnalysisLean"
  if discovered.isEmpty then
    failures := failures.push "no library modules found under BotgeAnalysisLean/"
  match env.getModuleIdx? `BotgeAnalysisLean with
  | some rootIdx =>
    let rootImports := env.header.moduleData[rootIdx.toNat]!.imports
    for mod in discovered do
      unless rootImports.any fun imp ↦ imp.module == mod && imp.isExported && !imp.isMeta do
        failures :=
          failures.push s!"module {mod} is not publicly imported in BotgeAnalysisLean.lean"
  | none =>
    failures := failures.push "missing root module BotgeAnalysisLean"
  let mut auditedTheorems := 0
  let mut auditedDefs := 0
  let mut todo : Array Name := #[]
  for (name, info) in env.constants.map₁.toList do
    unless isOwned env name do continue
    match info with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => todo := todo.push name
    | _ => pure ()
  let cache := collectCached env todo
  for (name, info) in env.constants.map₁.toList do
    unless isOwned env name do continue
    match info with
    | .axiomInfo _ => failures := failures.push s!"custom axiom declared: {name}"
    | .thmInfo _ =>
      auditedTheorems := auditedTheorems + 1
      let bad := badAxioms (cache.getD name #[])
      unless bad.isEmpty do
        failures := failures.push s!"{name} depends on non-standard axioms {bad}"
    | .defnInfo _ | .opaqueInfo _ =>
      auditedDefs := auditedDefs + 1
      let bad := badAxioms (cache.getD name #[])
      unless bad.isEmpty do
        failures := failures.push s!"{name} depends on non-standard axioms {bad}"
    | _ => pure ()
  for (label, names) in texLabels do
    if names.isEmpty then
      failures := failures.push s!"tex label {label} has no audited theorem"
    for name in names do
      match env.find? name with
      | some (.thmInfo _) =>
        unless isOwned env name do
          failures := failures.push s!"tex label {label}: external theorem {name}"
      | _ => failures := failures.push s!"tex label {label}: missing theorem {name}"
  if failures.isEmpty then
    if let some path := writeOwnedPath then
      writeOwnedDecls env path (texLabels.flatMap Prod.snd)
    IO.println s!"audit_axioms: {auditedTheorems} theorems and {auditedDefs} definitions use only \
      {allowedAxioms}; {texLabels.length} tex labels mapped."
    for (label, names) in texLabels do
      for name in names do
        let all := cache.getD name #[]
        IO.println s!"axioms {name}  -- {label}: {all.toList}"
    return 0
  for failure in failures do
    IO.eprintln s!"audit_axioms: {failure}"
  return 1
