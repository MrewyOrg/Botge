/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.Marcinkiewicz
public import BotgeAnalysis3Lean.Core.Khintchine
public import BotgeAnalysis3Lean.Core.HardyLittlewood
public import BotgeAnalysis3Lean.Core.CalderonZygmund
public import BotgeAnalysis3Lean.Core.CalderonMellin
public import BotgeAnalysis3Lean.LittlewoodPaley.PoissonSummation
public import BotgeAnalysis3Lean.LittlewoodPaley.Bernstein
public import BotgeAnalysis3Lean.LittlewoodPaley.MihlinHormander
public import BotgeAnalysis3Lean.LittlewoodPaley.RieszTransforms
public import BotgeAnalysis3Lean.LittlewoodPaley.SquareFunction
public import BotgeAnalysis3Lean.Besov.BesovLifting
public import BotgeAnalysis3Lean.Besov.BesovEmbeddings
public import BotgeAnalysis3Lean.Besov.HolderZygmund
public import BotgeAnalysis3Lean.Besov.BesovDuality
public import BotgeAnalysis3Lean.TriebelLizorkin.PeetreMaximal
public import BotgeAnalysis3Lean.TriebelLizorkin.TriebelLizorkinSpace
public import BotgeAnalysis3Lean.TriebelLizorkin.ScaleIdentifications
public import BotgeAnalysis3Lean.Paradifferential.BonyParaproduct
public import BotgeAnalysis3Lean.Paradifferential.Paralinearization
public import BotgeAnalysis3Lean.Paradifferential.SymbolicCalculus
public import BotgeAnalysis3Lean.Paradifferential.EllipticRegularity
public import BotgeAnalysis3Lean.Paradifferential.TriebelLizorkinPara
public import BotgeAnalysis3Lean.Frontiers.MatrixEllipticSystems
public import BotgeAnalysis3Lean.Frontiers.GardingCoercivity
public import BotgeAnalysis3Lean.Frontiers.ParacontrolledAnderson
public import BotgeAnalysis3Lean.Frontiers.ParabolicTransportPDE

/-!
# Theorem-to-LaTeX Label Registry (`botge-analysis3-book.tex`)

Thin theorem aliases mapping each of the 25 capstone theorems (plus `cor:riesz-transforms`) in
`BotgeAnalysis3Lean` to its canonical `\label{...}` in `analysis3/docs/botge-analysis3-book.tex`
(matching `BotgeAnalysis3Lean.AuditAxioms.texLabels`).
-/

namespace BotgeAnalysis3Lean.Paper

@[expose] public section

/-- Label `thm:book-marcinkiewicz` (Spec 0.1). -/
alias thm_marcinkiewicz_interpolation :=
  BotgeAnalysis3Lean.Core.thm_marcinkiewicz_interpolation

/-- Label `thm:book-young-minkowski-khintchine` (Spec 0.2). -/
alias thm_young_minkowski_khintchine :=
  BotgeAnalysis3Lean.Core.thm_young_minkowski_khintchine

/-- Label `thm:book-hardy-littlewood` (Spec 0.3). -/
alias thm_hardy_littlewood_maximal :=
  BotgeAnalysis3Lean.Core.thm_hardy_littlewood_maximal

/-- Label `thm:book-calderon-zygmund` (Spec 0.4). -/
alias thm_calderon_zygmund :=
  BotgeAnalysis3Lean.Core.thm_calderon_zygmund

/-- Label `thm:book-calderon-mellin` (Spec 0.5). -/
alias thm_calderon_mellin_duality_pinching :=
  BotgeAnalysis3Lean.Core.thm_calderon_mellin_duality_pinching

/-- Label `thm:book-distributions-poisson` (Spec 1.1). -/
alias thm_periodic_distributions_poisson :=
  BotgeAnalysis3Lean.LittlewoodPaley.thm_periodic_distributions_poisson

/-- Label `thm:book-dyadic-bernstein` (Spec 1.2). -/
alias thm_dyadic_partition_bernstein :=
  BotgeAnalysis3Lean.LittlewoodPaley.thm_dyadic_partition_bernstein

/-- Label `thm:book-mihlin-hormander` (Spec 1.3). -/
alias thm_mihlin_hormander_torus :=
  BotgeAnalysis3Lean.LittlewoodPaley.thm_mihlin_hormander_torus

/-- Label `cor:riesz-transforms` (Corollary to Spec 1.3). -/
alias cor_riesz_transforms :=
  BotgeAnalysis3Lean.LittlewoodPaley.cor_riesz_transforms

/-- Label `thm:book-square-function` (Spec 1.4). -/
alias thm_littlewood_paley_square_function :=
  BotgeAnalysis3Lean.LittlewoodPaley.thm_littlewood_paley_square_function

/-- Label `thm:book-besov-core` (Spec 2.1). -/
alias thm_besov_banach_invariance :=
  BotgeAnalysis3Lean.Besov.thm_besov_banach_invariance

/-- Label `thm:book-besov-embeddings` (Spec 2.2). -/
alias thm_besov_embeddings_compactness :=
  BotgeAnalysis3Lean.Besov.thm_besov_embeddings_compactness

/-- Label `thm:book-holder-zygmund` (Spec 2.3). -/
alias thm_holder_zygmund_besov :=
  BotgeAnalysis3Lean.Besov.thm_holder_zygmund_besov

/-- Label `thm:book-besov-duality` (Spec 2.4). -/
alias thm_besov_duality :=
  BotgeAnalysis3Lean.Besov.thm_besov_duality

/-- Label `thm:book-fefferman-stein` (Spec 3.1). -/
alias thm_fefferman_stein_maximal :=
  BotgeAnalysis3Lean.TriebelLizorkin.thm_fefferman_stein_maximal

/-- Label `thm:book-triebel-lizorkin-core` (Spec 3.2). -/
alias thm_triebel_lizorkin_core :=
  BotgeAnalysis3Lean.TriebelLizorkin.thm_triebel_lizorkin_core

/-- Label `thm:book-scale-identifications` (Spec 3.3). -/
alias thm_triebel_lizorkin_identifications :=
  BotgeAnalysis3Lean.TriebelLizorkin.thm_triebel_lizorkin_identifications

/-- Label `thm:book-bony-paraproduct` (Spec 4.1). -/
alias thm_bony_decomposition_paraproduct :=
  BotgeAnalysis3Lean.Paradifferential.thm_bony_decomposition_paraproduct

/-- Label `thm:book-paralinearization` (Spec 4.2). -/
alias thm_bony_paralinearization :=
  BotgeAnalysis3Lean.Paradifferential.thm_bony_paralinearization

/-- Label `thm:book-paradifferential-calculus` (Spec 4.3). -/
alias thm_paradifferential_calculus :=
  BotgeAnalysis3Lean.Paradifferential.thm_paradifferential_calculus

/-- Label `thm:book-elliptic-regularity` (Spec 4.4). -/
alias thm_paralinear_elliptic_regularity :=
  BotgeAnalysis3Lean.Paradifferential.thm_paralinear_elliptic_regularity

/-- Label `thm:book-tl-paradifferential` (Spec 4.5). -/
alias thm_tl_paradifferential :=
  BotgeAnalysis3Lean.Paradifferential.thm_tl_paradifferential

/-- Label `thm:book-matrix-systems` (Spec 5.1). -/
alias thm_matrix_paradifferential_systems :=
  BotgeAnalysis3Lean.Frontiers.thm_matrix_paradifferential_systems

/-- Label `thm:book-garding-coercivity` (Spec 5.2). -/
alias thm_garding_coercivity :=
  BotgeAnalysis3Lean.Frontiers.thm_garding_coercivity

/-- Label `thm:book-paracontrolled-anderson` (Spec 5.3). -/
alias thm_paracontrolled_anderson :=
  BotgeAnalysis3Lean.Frontiers.thm_paracontrolled_anderson

/-- Label `thm:book-parabolic-transport` (Spec 5.4). -/
alias thm_parabolic_transport_pde :=
  BotgeAnalysis3Lean.Frontiers.thm_parabolic_transport_pde

end

end BotgeAnalysis3Lean.Paper
