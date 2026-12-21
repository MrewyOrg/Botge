/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Analytic
public import BotgeLean.BellTsirelson
public import BotgeLean.CertExtrema
public import BotgeLean.CertProfiles
public import BotgeLean.CertTalbot
public import BotgeLean.FejerAnalysis
public import BotgeLean.GroverMask
public import BotgeLean.HuckelTrotter
public import BotgeLean.MetaplecticClifford
public import BotgeLean.QaoaSchedule
public import BotgeLean.QuadGHZ
public import BotgeLean.QuadraticGauss
public import BotgeLean.RejectionMoments
public import BotgeLean.Schedule
public import BotgeLean.Service
public import BotgeLean.TalbotCircuit
public import BotgeLean.TalbotRevival
public import BotgeLean.WeylHeisenberg

/-!
# Paper theorem registry (`botge-quantum.tex`)

Exports one consolidated formal statement per numbered theorem, proposition, corollary,
definition, and remark in `quantum/docs/botge-quantum.tex` inside `BotgeLean.Paper`.
-/

namespace BotgeLean.Paper

open scoped ComplexOrder Matrix

@[expose] public section

/-- `def:spectral-bell`: spectral Bell state preparation for `1 ≤ L ≤ 6` uses shift
`s_L = (L + 9) / 40`, narrow filter equals `translationMatrix`, and wide normalization holds. -/
theorem def_spectral_bell (nmax nmin L : ℕ) (_h1 : 1 ≤ L) (h6 : L ≤ 6) :
    scheduleShift L = ((shiftNumerator L : ℝ)) / 40 ∧
      shiftNumerator L = L + 9 ∧
      (∀ k : ℤ, scheduleShift L ≠ k) ∧
      narrowFilterMatrix nmin (scheduleShift L) = translationMatrix nmin (scheduleShift L) ∧
      (0 < nmax → ((2 ^ (nmax - nmin) : ℕ) : ℝ) ≠ 0) := by
  refine ⟨by unfold scheduleShift shiftNumerator; push_cast; rfl, rfl, fun k hk => ?_,
    narrowFilterMatrix_eq_translation nmin _, fun _ => by positivity⟩
  have hlt0 : (0 : ℝ) < ((L : ℝ) + 9) / 40 := by positivity
  have hlt1 : ((L : ℝ) + 9) / 40 < 1 := by
    have : (L : ℝ) ≤ 6 := by exact_mod_cast h6
    linarith
  have heq : scheduleShift L = ((L : ℝ) + 9) / 40 := by
    unfold scheduleShift
    push_cast
    rfl
  rw [heq] at hk
  have hk0 : 0 < k := Int.cast_pos.mp (hk.symm ▸ hlt0)
  have hk1 : k < 1 := by exact_mod_cast (hk.symm ▸ hlt1 : (k : ℝ) < 1)
  omega

/-- `thm:qft-dft`: rotation-form `qftGates n` has no SWAP, factors as `bitrevPerm * fourierMatrix`,
has unitary `fourierMatrix`, matches `ZMod.dft`, and obeys `dft_delta`. -/
theorem thm_qft_dft (n : ℕ) (hn : 1 ≤ n) :
    (∀ g ∈ qftGates n, (∃ q, g = QGate.H q) ∨ (∃ c t k, g = QGate.CR c t k)) ∧
      circuitMatrix n (qftGates n) = bitrevPerm n * fourierMatrix n ∧
      (Matrix.conjTranspose (fourierMatrix n) * fourierMatrix n = 1 ∧
        fourierMatrix n * Matrix.conjTranspose (fourierMatrix n) = 1) ∧
      (∀ y x : Fin (2 ^ n),
        circuitMatrix n (qftGates n) y x = qftEntry (N := 2 ^ n) (↑(bitrev n y.1)) (↑x.1) ∧
          circuitMatrix n (qftGates n) y x =
            amplitudeScale (2 ^ n) *
              (ZMod.dft (Pi.single (↑x.1 : ZMod (2 ^ n)) (1 : ℂ)))
                (-(bitrev n y.1 : ZMod (2 ^ n)))) :=
  thm_qft_dft_circuit n hn

/-- `prop:compile`: exact gate count `gateCount nmax nmin ≤ 79`, canonical schedule achieving
`logicalDepth nmin = 4 n_min + 1 ≤ 29`, and sharpness across every legal schedule. -/
theorem prop_compile (nmax nmin level : ℕ) (hmax : nmax ≤ 10) (hmin : nmin ≤ 7)
    (hle : nmin ≤ nmax) (hn : 0 < nmin) (hsum : nmax + nmin ≤ 16)
    (h1 : 1 ≤ level) (h6 : level ≤ 6) :
    (fullCircuit nmax nmin ((shiftNumerator level : ℚ) / 40)).length = gateCount nmax nmin ∧
      gateCount nmax nmin ≤ 79 ∧
      (canonicalSchedule nmax nmin level hle hn).depth = logicalDepth nmin ∧
      logicalDepth nmin ≤ 29 ∧
      (∀ S : LegalSchedule nmax nmin level, logicalDepth nmin ≤ S.depth) ∧
      (gateCount 9 7 = 79 ∧ logicalDepth 7 = 29 ∧ gateCount 10 6 = 64) :=
  ⟨(prop_compile_circuit hmax hmin hle hn hsum h1 h6).1,
   (prop_compile_circuit hmax hmin hle hn hsum h1 h6).2.1,
   (prop_compile_circuit hmax hmin hle hn hsum h1 h6).2.2.1,
   (prop_compile_circuit hmax hmin hle hn hsum h1 h6).2.2.2.1,
   (prop_compile_circuit hmax hmin hle hn hsum h1 h6).2.2.2.2,
   prop_compile_sharp⟩

/-- `thm:spectral`: integer shifts yield Kronecker deltas, non-integer shifts yield the
Dirichlet phase amplitude and Fejér squared modulus, plus geometric-series core. -/
theorem thm_spectral (n : ℕ) :
    (∀ (k : ℤ) (y x : Fin (2 ^ n)),
      translationMatrix n k y x =
        if (y.1 : ZMod (2 ^ n)) = (x.1 : ZMod (2 ^ n)) + k then 1 else 0) ∧
    (∀ {s : ℝ} (_hs : ∀ k : ℤ, s ≠ k) (y x : Fin (2 ^ n)),
      ‖translationMatrix n s y x‖ ^ 2 = fejer (2 ^ n) (((y.1 : ℝ) - x.1) - s)) ∧
    (∀ (N : ℕ) (z : ℂ), z ≠ 1 → ∑ m ∈ Finset.range N, z ^ m = (z ^ N - 1) / (z - 1)) :=
  ⟨fun k y x => translationMatrix_int n k y x,
   fun hs y x => normSq_translationMatrix_eq_fejer hs y x,
   fun N z hz => thm_spectral_geom N z hz⟩

/-- `cor:entanglement`: maximally mixed narrow reduced state `I / N_min`, flat Schmidt
spectrum `N_min^{-1/2}`, entropy `n_min`, purity `1 / N_min`, Rényi-2 `n_min`, and slack. -/
theorem cor_entanglement (nmax nmin : ℕ) (hn : 0 < nmin) (_hle : nmin ≤ nmax) (s : ℝ) :
    narrowReduction (translationMatrix nmin s) =
      ((2 ^ nmin : ℕ) : ℂ)⁻¹ • (1 : Matrix (Fin (2 ^ nmin)) (Fin (2 ^ nmin)) ℂ) ∧
    (∀ k : Fin (2 ^ nmin), schmidtCoefficient (translationMatrix nmin s) k =
      Real.sqrt (((2 ^ nmin : ℕ) : ℝ)⁻¹)) ∧
    Real.log ((2 : ℝ) ^ nmin) / Real.log 2 = nmin ∧
    (Matrix.trace (narrowReduction (translationMatrix nmin s) *
      narrowReduction (translationMatrix nmin s)) = (((2 ^ nmin : ℕ) : ℂ))⁻¹ ∧
      -Real.log ((Matrix.trace (narrowReduction (translationMatrix nmin s) *
        narrowReduction (translationMatrix nmin s))).re) / Real.log 2 = nmin) ∧
    wideReduction nmax nmin s = (fun w₁ w₂ =>
      ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ *
        if w₁.2 = w₂.2 then ((2 ^ nmin : ℕ) : ℂ)⁻¹ else 0) := by
  have hu := translationMatrix_unitary nmin s
  have hce := BotgeLean.cor_entanglement nmin hn _ hu
  have hp := cor_entanglement_purity_and_s2 _ hce.1
  refine ⟨hce.1, hce.2.1, cor_entanglement_entropy nmin, ⟨hp.1, hp.2.1⟩,
    cor_entanglement_wide nmax nmin s⟩

/-- `cor:sampling`: joint Born law `P(b,o) = q_s(d) / N_max`, shift invariance, uniform marginals,
unit ratio, normalization, conditional entropy `H(O|B=b)`, and mutual information. -/
theorem cor_sampling {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) :
    (∀ b o, bornProb nb no s b o =
      fejer (2 ^ min nb no)
        (((narrowIdx nb no b o : ℝ) -
          ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s) /
        ((2 ^ max nb no : ℕ) : ℝ)) ∧
    (∀ b, (∑ o : Fin (2 ^ no), bornProb nb no s b o) = ((2 ^ nb : ℕ) : ℝ)⁻¹) ∧
    (∀ o, (∑ b : Fin (2 ^ nb), bornProb nb no s b o) = ((2 ^ no : ℕ) : ℝ)⁻¹) ∧
    (∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no), bornProb nb no s b o) = 1 ∧
    (∀ b, condEntGivenB nb no s b =
      ((no - min nb no : ℕ) : ℝ) +
        ∑ d ∈ Finset.range (2 ^ min nb no),
          negMulLogReal (fejer (2 ^ min nb no) ((d : ℝ) - s))) ∧
    mutualInfo nb no s =
      ((min nb no : ℕ) : ℝ) -
        ∑ d ∈ Finset.range (2 ^ min nb no),
          negMulLogReal (fejer (2 ^ min nb no) ((d : ℝ) - s)) :=
  ⟨fun b o => bornProb_eq_fejer hs b o,
   fun b => marginal_base_uniform hs b,
   fun o => marginal_overlay_uniform hs o,
   bornProb_sum_eq_one hs,
   fun b => condEntGivenB_eq hs b,
   mutualInfo_eq hs⟩

/-- `prop:budget`: register widths from pool sizes, half-occupancy, `16`-qubit cap, `69` reachable
width pairs, and `414` admissible triples. -/
theorem prop_budget :
    (∀ cb co : ℕ, 2 ≤ cb → 2 ≤ co →
      let Mb := min cb baseCap
      let nb := width Mb
      let Mo := min co (overlayCap nb)
      let no := width Mo
      1 ≤ nb ∧ nb ≤ 10 ∧ 1 ≤ no ∧ no ≤ 7 ∧ nb + no ≤ 16 ∧
        2 ^ (nb - 1) < Mb ∧ Mb ≤ 2 ^ nb ∧ 2 ^ (no - 1) < Mo ∧ Mo ≤ 2 ^ no ∧
        (nb = 1 → Mb = 2) ∧ (no = 1 → Mo = 2) ∧
        2 ^ nb * 2 ^ no = 2 ^ (nb + no) ∧ 2 ^ (nb + no) ≤ 65536) ∧
    (∀ nb no L : ℕ, (nb, no, L) ∈ admissibleTriples ↔ Admissible nb no L) ∧
    admissibleTriples.card = 414 ∧
    (∀ nb no : ℕ, nb ≤ 10 → no ≤ 7 → nb + no ≤ 16 →
      width (min (2 ^ nb) baseCap) = nb ∧
        width (min (2 ^ no) (overlayCap (width (min (2 ^ nb) baseCap)))) = no) ∧
    ((Finset.range 11 ×ˢ Finset.range 8).filter
      fun (nb, no) ↦ 1 ≤ nb ∧ 1 ≤ no ∧ nb + no ≤ 16).card = 69 :=
  ⟨fun cb co hcb hco => prop_4_1_budget cb co hcb hco,
   fun _ _ _ => mem_admissibleTriples,
   prop_4_1_card_admissible,
   fun nb no hb ho hs => prop_4_1_reachable nb no hb ho hs,
   prop_4_1_card_widths⟩

/-- `thm:rejection`: exact finite-cap output law, asymptotic limit `p_XY / p_A`, `𝔼[τ] = 1 / p_A`,
and Born acceptance floor `½ sinc²(3π/8) > 0.307495` (`𝔼[τ] < 3.2521`) with monotonicity. -/
theorem thm_rejection {nb no L Mb Mo : ℕ}
    (hadm : Admissible nb no L) (hMb1 : mmin nb ≤ Mb) (hMb2 : Mb ≤ 2 ^ nb)
    (hMo1 : mmin no ≤ Mo) (hMo2 : Mo ≤ 2 ^ no) :
    let pA : ℝ := ∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no),
      if b.1 < Mb ∧ o.1 < Mo then bornProb nb no (shiftVal L) b o else 0
    (307495 / 1000000 : ℝ) < (1 / 2 : ℝ) * (Real.sinc (Real.pi * (3 / 8))) ^ 2 ∧
      (1 / 2 : ℝ) * (Real.sinc (Real.pi * (3 / 8))) ^ 2 < pA ∧
      1 / pA < (32521 / 10000 : ℝ) ∧
      ((Mb = 2 ^ nb ∨ Mo = 2 ^ no) → (1 / 2 : ℝ) ≤ pA) ∧
      ((Mb = 2 ^ nb ∧ Mo = 2 ^ no) → pA = 1) ∧
      (∀ (pXY : ℝ) (k : ℕ), ∑ j ∈ Finset.range k, (1 - pA) ^ j * pXY = finiteAcceptLaw pXY pA k) ∧
      HasSum (tailProb pA) (1 / pA) ∧
      HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - pA) ^ k * pA) (1 / pA) := by
  intro pA
  have hf := bornProb_accept_ge_floor hadm hMb1 hMb2 hMo1 hMo2
  have hp0 : 0 < pA := lt_trans (by norm_num) (lt_trans hf.1 hf.2.1)
  have hsum_le : (∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no),
      if b.1 < Mb ∧ o.1 < Mo then bornProb nb no (shiftVal L) b o else 0) ≤
      ∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no), bornProb nb no (shiftVal L) b o := by
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun o _ => ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  rcases hadm with ⟨_, _, _, _, _, hL1, hL6⟩
  have hp1 : pA ≤ 1 := by
    dsimp only [pA]
    rw [← bornProb_sum_eq_one (nb := nb) (no := no) (shiftVal_nonint hL1 hL6)]
    exact hsum_le
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2,
    fun pXY k => finiteAcceptLaw_eq_sum hp0.ne' k,
    expectedDraws_tail_hasSum hp0 hp1,
    expectedDraws_pmf_hasSum hp0 hp1⟩

/-- `prop:certificate`: all 7 profile rows, all 8 strict global extrema across 414 triples /
42 kernels, floor/partner/shift-comparison rows in `tab:evaluated`, and Born bridge identities. -/
theorem prop_certificate :
    ProfileRowSpec 1 1 3 (26595 / 100000) (26605 / 100000) (26595 / 100000) (26605 / 100000)
      (73395 / 100000) (73405 / 100000) (99999 / 100000) (100001 / 100000)
      (10305 / 100000) (10315 / 100000) ∧
    ProfileRowSpec 2 2 3 (84935 / 100000) (84945 / 100000) (42465 / 100000) (42475 / 100000)
      (115055 / 100000) (115065 / 100000) (68765 / 100000) (68775 / 100000)
      (10815 / 1000000) (10825 / 1000000) ∧
    ProfileRowSpec 5 4 3 (251295 / 100000) (251305 / 100000) (62815 / 100000) (62825 / 100000)
      (148695 / 100000) (148705 / 100000) (50755 / 100000) (50765 / 100000)
      (80165 / 1000000000) (80175 / 1000000000) ∧
    ProfileRowSpec 10 2 6 (58415 / 100000) (58425 / 100000) (29205 / 100000) (29215 / 100000)
      (141575 / 100000) (141585 / 100000) (46895 / 100000) (46905 / 100000)
      (56885 / 1000000000) (56895 / 1000000000) ∧
    ProfileRowSpec 9 7 3 (541085 / 100000) (541095 / 100000) (77295 / 100000) (77305 / 100000)
      (158905 / 100000) (158915 / 100000) (49715 / 100000) (49725 / 100000)
      (78025 / 1000000000000) (78035 / 1000000000000) ∧
    ProfileRowSpec 10 6 3 (442555 / 100000) (442565 / 100000) (73755 / 100000) (73765 / 100000)
      (157435 / 100000) (157445 / 100000) (49335 / 100000) (49345 / 100000)
      (15605 / 100000000000) (15615 / 100000000000) ∧
    ProfileRowSpec 9 7 6 (501895 / 100000) (501905 / 100000) (71695 / 100000) (71705 / 100000)
      (198095 / 100000) (198105 / 100000) (49565 / 100000) (49575 / 100000)
      (10175 / 100000000000) (10185 / 100000000000) ∧
    pairAcceptProb 1 1 3 = 1 ∧
    ((4690305 / 10000000 : ℝ) < pairAcceptProb 10 2 6 ∧
      pairAcceptProb 10 2 6 < 4690315 / 10000000) ∧
    (∀ nb no L, Admissible nb no L → ¬ (nb = 10 ∧ no = 2 ∧ L = 6) →
      pairAcceptProb 10 2 6 < pairAcceptProb nb no L) ∧
    ((3456705 / 10000000 : ℝ) < quadProb 1 6 ∧ quadProb 1 6 < 3456715 / 10000000) ∧
    (∀ n L, 1 ≤ n → n ≤ 7 → 1 ≤ L → L ≤ 6 → ¬ (n = 1 ∧ L = 6) →
      quadProb 1 6 < quadProb n L) ∧
    ((1083805 / 10000000 : ℝ) < (1 : ℝ) - kernelEnt 1 6 ∧
      (1 : ℝ) - kernelEnt 1 6 < 1083815 / 10000000) ∧
    (∀ nb no L, Admissible nb no L → ¬ (min nb no = 1 ∧ L = 6) →
      (1 : ℝ) - kernelEnt 1 6 < pairInfo nb no L) ∧
    ((2920975 / 10000000 : ℝ) < ((2 : ℝ) - kernelEnt 2 6) / 2 ∧
      ((2 : ℝ) - kernelEnt 2 6) / 2 < 2920985 / 10000000) ∧
    (∀ nb no L, Admissible nb no L → 2 ≤ min nb no → ¬ (min nb no = 2 ∧ L = 6) →
      ((2 : ℝ) - kernelEnt 2 6) / 2 < pairNormInfo nb no L) ∧
    ((6008755 / 10000000 : ℝ) < kernelEnt 1 1 ∧ kernelEnt 1 1 < 6008765 / 10000000) ∧
    (∀ n L, 1 ≤ n → n ≤ 7 → 1 ≤ L → L ≤ 6 → ¬ (n = 1 ∧ L = 1) →
      kernelEnt 1 1 < kernelEnt n L) ∧
    ((19810155 / 10000000 : ℝ) < kernelEnt 7 6 ∧ kernelEnt 7 6 < 19810165 / 10000000) ∧
    (∀ n L, 1 ≤ n → n ≤ 7 → 1 ≤ L → L ≤ 6 → ¬ (n = 7 ∧ L = 6) →
      kernelEnt n L < kernelEnt 7 6) ∧
    ((68916185 / 10000000 : ℝ) < pairCondEnt 1 7 6 ∧
      pairCondEnt 1 7 6 < 68916195 / 10000000) ∧
    (∀ nb no L, Admissible nb no L → ¬ (nb = 1 ∧ no = 7 ∧ L = 6) →
      pairCondEnt nb no L < pairCondEnt 1 7 6) ∧
    ((59606885 / 1000000000000000 : ℝ) < pairMinProb 9 7 1 ∧
      pairMinProb 9 7 1 < 59606895 / 1000000000000000) ∧
    (∀ nb no L, Admissible nb no L → ¬ (nb = 9 ∧ no = 7 ∧ L = 1) →
      pairMinProb 9 7 1 < pairMinProb nb no L) ∧
    ((54108625 / 10000000 : ℝ) < pairInfo 9 7 3 ∧ pairInfo 9 7 3 < 54108635 / 10000000) ∧
    ((15891365 / 10000000 : ℝ) < pairCondEnt 9 7 3 ∧ pairCondEnt 9 7 3 < 15891375 / 10000000) ∧
    ((3008685 / 1000000 : ℝ) < (2 : ℝ) ^ pairCondEnt 9 7 3 ∧
      (2 : ℝ) ^ pairCondEnt 9 7 3 < 3008695 / 1000000) ∧
    ((50189835 / 10000000 : ℝ) < pairInfo 9 7 6 ∧ pairInfo 9 7 6 < 50189845 / 10000000) ∧
    ((8471205 / 10000000 : ℝ) < entShift316W7 ∧ entShift316W7 < 8471215 / 10000000) ∧
    ((1798905 / 1000000 : ℝ) < (2 : ℝ) ^ entShift316W7 ∧
      (2 : ℝ) ^ entShift316W7 < 1798915 / 1000000) ∧
    ((2845 / 10000 : ℝ) < normInfoShift038W2 ∧ normInfoShift038W2 < 2855 / 10000 ∧
      normInfoShift038W2 < 29 / 100) ∧
    ((21320545 / 10000000 : ℝ) < 1 / pairAcceptProb 10 2 6 ∧
      1 / pairAcceptProb 10 2 6 < 21320555 / 10000000) ∧
    ((41465 : ℝ) / 10 ^ 75 < (1 - pairAcceptProb 10 2 6) ^ 256 ∧
      (1 - pairAcceptProb 10 2 6) ^ 256 < (41475 : ℝ) / 10 ^ 75) ∧
    (∀ (nb no L : ℕ) (_hnb : 1 ≤ nb) (_hno : 1 ≤ no) (_hL1 : 1 ≤ L) (_hL6 : L ≤ 6),
      (∀ b₁ b₂ : Fin (2 ^ nb),
        (∑ o : Fin (2 ^ no), bornProb nb no (shiftVal L) b₁ o) /
          (∑ o : Fin (2 ^ no), bornProb nb no (shiftVal L) b₂ o) = 1) ∧
      (∀ o₁ o₂ : Fin (2 ^ no),
        (∑ b : Fin (2 ^ nb), bornProb nb no (shiftVal L) b o₁) /
          (∑ b : Fin (2 ^ nb), bornProb nb no (shiftVal L) b o₂) = 1)) :=
  ⟨profile_1_1_3, profile_2_2_3, profile_5_4_3, profile_10_2_6, profile_9_7_3, profile_10_6_3,
   profile_9_7_6, profile_1_1_3_accept_eq_one,
   extremum_min_pA_window, fun _ _ _ h hn => extremum_min_pA_unique h hn,
   extremum_min_quad_window, fun _ _ h1 h2 h3 h4 hn => extremum_min_quad_unique h1 h2 h3 h4 hn,
   extremum_min_info_window, fun _ _ _ h hn => extremum_min_info_unique h hn,
   extremum_min_normInfo_window, fun _ _ _ h hn2 hne => extremum_min_normInfo_unique h hn2 hne,
   extremum_min_kernelEnt_window,
   fun _ _ h1 h2 h3 h4 hn => extremum_min_kernelEnt_unique h1 h2 h3 h4 hn,
   extremum_max_kernelEnt_window,
   fun _ _ h1 h2 h3 h4 hn => extremum_max_kernelEnt_unique h1 h2 h3 h4 hn,
   extremum_max_condEnt_window, fun _ _ _ h hn => extremum_max_condEnt_unique h hn,
   extremum_min_pointMass_window, fun _ _ _ h hn => extremum_min_pointMass_unique h hn,
   eval_9_7_long.1, eval_9_7_long.2.1, eval_9_7_long.2.2.1, eval_9_7_long.2.2.2,
   eval_shift_3_16.1, eval_shift_3_16.2, eval_shift_038,
   eval_expected_tau_10_2_6, eval_tail_10_2_6_256,
   fun _ _ _ _ _ hL1 hL6 => marginal_ratio_one (shiftVal_nonint hL1 hL6)⟩

/-- `def:order`: `orderKey` is injective and induces a strict total order `orderLt` that ignores
display labels. -/
theorem def_order {α β : Type} [LinearOrder α] (hash : α → UInt64) :
    Function.Injective (orderKey hash) ∧
      (∀ a, ¬ orderLt hash a a) ∧
      (∀ a b c, orderLt hash a b → orderLt hash b c → orderLt hash a c) ∧
      (∀ a b, orderLt hash a b ∨ a = b ∨ orderLt hash b a) ∧
      (∀ (id : α) (l₁ l₂ : β),
        orderKey hash (LabeledId.mk id l₁).id = orderKey hash (LabeledId.mk id l₂).id) :=
  ⟨orderKey_injective hash, orderLt_irrefl hash, fun _ _ _ => orderLt_trans hash,
   orderLt_trichotomous hash, fun _ _ _ => rfl⟩

/-- `rem:operations`: non-ASCII bearer tokens can never match an ASCII bearer secret. -/
theorem rem_operations {expected supplied : List (Fin 256)}
    (hsecret : ∀ byte ∈ expected, asciiByte byte)
    (hauth : ∃ byte ∈ supplied, ¬ asciiByte byte) : supplied ≠ expected :=
  BotgeLean.rem_operations hsecret hauth

/-- `thm:weyl-heisenberg`: Weyl–Heisenberg algebra, Fourier intertwining, generalized Bell basis,
one-parameter shift group with Hermitian generator, and exact inter-level state fidelity. -/
theorem thm_weyl_heisenberg (n nmax nmin : ℕ) (s t : ℝ) :
    ((clockMatrix n)ᴴ * clockMatrix n = 1 ∧ clockMatrix n * (clockMatrix n)ᴴ = 1) ∧
    ((shiftMatrix n)ᴴ * shiftMatrix n = 1 ∧ shiftMatrix n * (shiftMatrix n)ᴴ = 1) ∧
    clockMatrix n ^ (2 ^ n) = 1 ∧
    shiftMatrix n ^ (2 ^ n) = 1 ∧
    shiftMatrix n * clockMatrix n =
      ZMod.stdAddChar (-1 : ZMod (2 ^ n)) • (clockMatrix n * shiftMatrix n) ∧
    fourierMatrix n * shiftMatrix n * (fourierMatrix n)ᴴ = clockMatrix n ∧
    fourierMatrix n * clockMatrix n * (fourierMatrix n)ᴴ = (shiftMatrix n)ᴴ ∧
    (∀ a b a' b' : Fin (2 ^ n),
      Matrix.trace ((weylOp n a b)ᴴ * weylOp n a' b') =
        if a = a' ∧ b = b' then ((2 ^ n : ℕ) : ℂ) else 0) ∧
    (∀ a b a' b' : Fin (2 ^ n),
      ∑ p : Fin (2 ^ n) × Fin (2 ^ n),
        star (generalizedBell n a b p) * generalizedBell n a' b' p =
          if a = a' ∧ b = b' then 1 else 0) ∧
    (∀ p q : Fin (2 ^ n) × Fin (2 ^ n),
      ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n),
        generalizedBell n a b p * star (generalizedBell n a b q) =
          if p = q then 1 else 0) ∧
    translationMatrix n (s + t) = translationMatrix n s * translationMatrix n t ∧
    (∀ y x : Fin (2 ^ n),
      HasDerivAt (fun u : ℝ => translationMatrix n u y x)
        (Complex.I * (shiftGenerator n * translationMatrix n s) y x) s) ∧
    (preparedStateInner nmax nmin s t =
        ((2 ^ nmin : ℕ) : ℂ)⁻¹ * Matrix.trace (translationMatrix nmin (t - s)) ∧
      preparedStateInner nmax nmin s t =
        translationMatrix nmin (t - s) ⟨0, Nat.two_pow_pos nmin⟩ ⟨0, Nat.two_pow_pos nmin⟩) ∧
    ((∀ k : ℤ, t - s ≠ k) →
      ‖preparedStateInner nmax nmin s t‖ ^ 2 = fejer (2 ^ nmin) (t - s) ∧
      Real.sqrt (1 - ‖preparedStateInner nmax nmin s t‖ ^ 2) =
        Real.sqrt (1 - fejer (2 ^ nmin) (t - s))) ∧
    (∀ k : ℤ, ‖preparedStateInner nmax nmin s (s + (k : ℝ))‖ ^ 2 =
      if (k : ZMod (2 ^ nmin)) = 0 then 1 else 0) :=
  ⟨clockMatrix_unitary n, shiftMatrix_unitary n, clockMatrix_pow_card n, shiftMatrix_pow_card n,
   shift_mul_clock n, fourier_conj_shift n, fourier_conj_clock n,
   weylOp_trace_orthog n, generalizedBell_orthonormal n, generalizedBell_complete n,
   translationMatrix_add n s t, hasDerivAt_translationMatrix n s,
   preparedStateInner_eq_trace nmax nmin s t,
   fun h => preparedState_fidelity_nonint nmax nmin h,
   preparedState_fidelity_int nmax nmin s⟩

/-- `thm:bell-tsirelson`: classical LHV bound, denominator-free Tsirelson SOS, Landau commutator
identity, exact saturation and no-signaling on `|Ψ_s⟩`, and `Z`-dephased separable separation. -/
theorem thm_bell_tsirelson (nmax nmin nb no : ℕ) (hn : 1 ≤ nmin) (s : ℝ)
    (hs : ∀ k : ℤ, s ≠ k)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ A₁ B₀ B₁ : Matrix ι ι ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1)
    (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁) :
    let r : ℂ := (Real.sqrt 2 : ℂ)
    let B := chshOp A₀ A₁ B₀ B₁
    let Q₀m := A₀ + A₁ - r • B₀
    let Q₁m := A₀ - A₁ - r • B₁
    let Q₀p := A₀ + A₁ + r • B₀
    let Q₁p := A₀ - A₁ + r • B₁
    let U₁ := A₀ * A₁ + B₁ * B₀
    let U₂ := A₀ * A₁ - B₀ * B₁
    let A₀s := aliceOp nmax nmin (lsbZ nmin)
    let A₁s := aliceOp nmax nmin (lsbX nmin hn)
    let B₀s := bobOp nmax nmin (bobB₀ nmin hn s)
    let B₁s := bobOp nmax nmin (bobB₁ nmin hn s)
    (∀ (Λ : Type) [Fintype Λ] (μ : Λ → ℝ),
      (∀ l, 0 ≤ μ l) → (∑ l, μ l = 1) →
      ∀ (a₀ a₁ b₀ b₁ : Λ → ℝ),
        (∀ l, |a₀ l| ≤ 1) → (∀ l, |a₁ l| ≤ 1) → (∀ l, |b₀ l| ≤ 1) → (∀ l, |b₁ l| ≤ 1) →
        |∑ l, μ l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| ≤ 2) ∧
    ((8 : ℂ) • 1 - (2 * r) • B = Q₀mᴴ * Q₀m + Q₁mᴴ * Q₁m ∧
      (8 : ℂ) • 1 + (2 * r) • B = Q₀pᴴ * Q₀p + Q₁pᴴ * Q₁p) ∧
    ((((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 - B).PosSemidef ∧
      (((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 + B).PosSemidef ∧
      ∀ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 →
        |(star ψ ⬝ᵥ (B *ᵥ ψ)).re| ≤ 2 * Real.sqrt 2 ∧ (star ψ ⬝ᵥ (B *ᵥ ψ)).im = 0) ∧
    (B * B = (4 : ℂ) • 1 - (A₀ * A₁ - A₁ * A₀) * (B₀ * B₁ - B₁ * B₀) ∧
      (8 : ℂ) • 1 - B * B = U₁ᴴ * U₁ + U₂ᴴ * U₂ ∧
      ((8 : ℂ) • 1 - B * B).PosSemidef) ∧
    ((A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) →
      ∀ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 →
        |(star ψ ⬝ᵥ (B *ᵥ ψ)).re| ≤ 2 ∧ (star ψ ⬝ᵥ (B *ᵥ ψ)).im = 0) ∧
    star (preparedVec nmax nmin s) ⬝ᵥ
        (chshOp A₀s A₁s B₀s B₁s *ᵥ preparedVec nmax nmin s) =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) ∧
    (∀ A Bp : Matrix (Fin (2 ^ nmin)) (Fin (2 ^ nmin)) ℂ,
      star (preparedVec nmax nmin s) ⬝ᵥ
          ((aliceOp nmax nmin A * bobOp nmax nmin 1) *ᵥ preparedVec nmax nmin s) =
        ((2 ^ nmin : ℕ) : ℂ)⁻¹ * Matrix.trace A ∧
      star (preparedVec nmax nmin s) ⬝ᵥ
          ((aliceOp nmax nmin 1 * bobOp nmax nmin Bp) *ᵥ preparedVec nmax nmin s) =
        ((2 ^ nmin : ℕ) : ℂ)⁻¹ * Matrix.trace Bp ∧
      Matrix.trace (lsbZ nmin) = 0 ∧
      Matrix.trace (lsbX nmin hn) = 0 ∧
      Matrix.trace (bobB₀ nmin hn s) = 0 ∧
      Matrix.trace (bobB₁ nmin hn s) = 0) ∧
    (∀ (Ad₀ Ad₁ : Matrix (Fin (2 ^ nb)) (Fin (2 ^ nb)) ℂ)
       (Bd₀ Bd₁ : Matrix (Fin (2 ^ no)) (Fin (2 ^ no)) ℂ),
      Ad₀.IsHermitian → Ad₁.IsHermitian → Bd₀.IsHermitian → Bd₁.IsHermitian →
      Ad₀ * Ad₀ = 1 → Ad₁ * Ad₁ = 1 → Bd₀ * Bd₀ = 1 → Bd₁ * Bd₁ = 1 →
      |∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no),
        bornProb nb no s b o *
          (expectHermInv Ad₀ (Pi.single b 1) * expectHermInv Bd₀ (Pi.single o 1) +
           expectHermInv Ad₀ (Pi.single b 1) * expectHermInv Bd₁ (Pi.single o 1) +
           expectHermInv Ad₁ (Pi.single b 1) * expectHermInv Bd₀ (Pi.single o 1) -
           expectHermInv Ad₁ (Pi.single b 1) * expectHermInv Bd₁ (Pi.single o 1))| ≤ 2) :=
  ⟨fun _ _ μ hμ0 hμ1 a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ =>
      chsh_classical_lhv_le_two μ hμ0 hμ1 a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁,
   chsh_sos_identity_denom_free hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq h00 h01 h10 h11,
   tsirelson_bound_finite_dim hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq h00 h01 h10 h11,
   landau_identity_and_int_sos hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq h00 h01 h10 h11,
   fun hc ψ hψ =>
     ⟨chsh_commuting_le_two hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq h00 h01 h10 h11 hc hψ,
      hermitian_expect_im_zero (chshOp_isHermitian hA₀ hA₁ hB₀ hB₁ h00 h01 h10 h11) ψ⟩,
   spectralBell_saturates_tsirelson nmax nmin hn s,
   fun A Bp => spectralBell_chsh_no_signaling nmax nmin hn s A Bp,
   fun _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 =>
      dephased_chsh_le_two hs h1 h2 h3 h4 h5 h6 h7 h8⟩

/-- `thm:fejer-analysis`: wrapped-triangle characteristic function, Parseval collision sum and
closed-form `H₂(O|B)`, `O(N⁻²)` continuum rates, symmetries, lobe ordering, Jordan tail,
Rényi-`α` entanglement spectrum, and strict `I(B;O) < n_min`. -/
theorem thm_fejer_analysis {n nb no : ℕ} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hnb : 1 ≤ nb) (hno : 1 ≤ no) :
    (∀ k : Fin (2 ^ n),
      fejerCharFun n s k =
        (((2 ^ n - k.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) +
          ((k.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) *
              ((k.1 : ℂ) - ((2 ^ n : ℕ) : ℂ)) / ((2 ^ n : ℕ) : ℂ))) ∧
    (∀ k : Fin (2 ^ n),
      ‖fejerCharFun n s k‖ ^ 2 =
        1 - 4 * (k.1 : ℝ) * ((2 ^ n - k.1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ 2 *
          Real.sin (Real.pi * s) ^ 2) ∧
    (∀ k : Fin (2 ^ n), 0 < k.1 → ‖fejerCharFun n s k‖ < 1) ∧
    ((∑ d : Fin (2 ^ n), fejer (2 ^ n) ((d.1 : ℝ) - s) ^ 2 =
        ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ k : Fin (2 ^ n), ‖fejerCharFun n s k‖ ^ 2) ∧
      (∑ d : Fin (2 ^ n), fejer (2 ^ n) ((d.1 : ℝ) - s) ^ 2 =
        1 - 2 * (((2 ^ n : ℕ) : ℝ) ^ 2 - 1) / (3 * ((2 ^ n : ℕ) : ℝ) ^ 2) *
          Real.sin (Real.pi * s) ^ 2)) ∧
    (∀ b : Fin (2 ^ nb), condRenyi2 nb no s b =
      ((no - min nb no : ℕ) : ℝ) -
        Real.log (1 - 2 * (((2 ^ min nb no : ℕ) : ℝ) ^ 2 - 1) /
          (3 * ((2 ^ min nb no : ℕ) : ℝ) ^ 2) * Real.sin (Real.pi * s) ^ 2) / Real.log 2) ∧
    (∀ (N : ℕ) (δ : ℝ), 1 ≤ N → 0 < |δ| → |δ| ≤ (N : ℝ) / 2 → Real.sin (Real.pi * δ) ≠ 0 →
      Real.sinc (Real.pi * δ) ^ 2 < fejer N δ) ∧
    (∀ (N : ℕ), 1 ≤ N → fejer (2 * N) (-s) < fejer N (-s)) ∧
    (∀ (N : ℕ) (d : ℤ), 1 ≤ N → |(d : ℝ) - s| ≤ (N : ℝ) / 2 →
      0 < fejer N ((d : ℝ) - s) - Real.sinc (Real.pi * ((d : ℝ) - s)) ^ 2 ∧
      fejer N ((d : ℝ) - s) - Real.sinc (Real.pi * ((d : ℝ) - s)) ^ 2 ≤
        (Real.pi ^ 2 / 12) * Real.sin (Real.pi * s) ^ 2 / (N : ℝ) ^ 2) ∧
    (∀ (N : ℕ) (d : ℤ), fejer N ((d : ℝ) - (1 - s)) = fejer N (((1 - d : ℤ) : ℝ) - s)) ∧
    (∀ (N : ℕ) (d : ℤ), fejer N ((d : ℝ) - 1 / 2) = fejer N (((1 - d : ℤ) : ℝ) - 1 / 2)) ∧
    (∀ N : ℕ, 4 ≤ N → s < 1 / 2 →
      fejer N (-1 - s) < fejer N (1 - s) ∧ fejer N (1 - s) < fejer N (0 - s)) ∧
    (∀ (N : ℕ) (δ : ℝ), 1 ≤ N → 0 < |δ| → |δ| ≤ (N : ℝ) / 2 →
      fejer N δ ≤ Real.sin (Real.pi * δ) ^ 2 / (4 * δ ^ 2)) ∧
    (∀ α : ℝ, 0 < α → α ≠ 1 →
      (1 - α)⁻¹ * Real.log (∑ _k : Fin (2 ^ n), (((2 ^ n : ℕ) : ℝ)⁻¹) ^ α) / Real.log 2 =
        (n : ℝ) ∧
      Real.log (Fintype.card (Fin (2 ^ n)) : ℝ) / Real.log 2 = (n : ℝ) ∧
      -Real.log (((2 ^ n : ℕ) : ℝ)⁻¹) / Real.log 2 = (n : ℝ)) ∧
    mutualInfo nb no s < (min nb no : ℝ) := by
  have hs : ∀ m : ℤ, s ≠ m := fun m hm => by
    have h0 : (0 : ℤ) < m := Int.cast_pos.mp (by rw [← hm]; exact hs0)
    have h1 : m < (1 : ℤ) := by exact_mod_cast (by rw [← hm]; exact hs1 : (m : ℝ) < 1)
    omega
  exact ⟨fun k => fejer_charFun_eq hs k,
    fun k => fejer_charFun_normSq hs k,
    fun k hk => fejer_charFun_norm_lt_one hs hk,
    fejer_sum_sq hs,
    fun b => condRenyi2_eq hs b,
    fun _ _ hN hδ0 hδN hsin => fejer_gt_sinc_sq hN hδ0 hδN hsin,
    fun N hN => fejer_zero_antitone_double hN hs0 hs1,
    fun N d hN habs => fejer_sub_sinc_sq_le hN hs0 hs1 d habs,
    fun N d => fejer_reflect_shift N s d,
    fun N d => fejer_half_symm N d,
    fun N hN hs2 => fejer_lobe_order hN hs0 hs2,
    fun N δ hN hδ0 hδN => fejer_tail_bound hN hδ0 hδN,
    fun α hα hne => renyiEntropy_narrow_eq n hα hne,
    mutualInfo_lt_narrowEntropy hnb hno hs0 hs1⟩

/-- `thm:rejection-moments`: rejection PGF, second moment, variance, exponential tail, and
sharper three-lobe quadrant lower bound exceeding `0.374` for all `N ≥ 4` and `1 ≤ L ≤ 6`. -/
theorem thm_rejection_moments (p z : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hz : |z| * (1 - p) < 1) (k wide narrow L : ℕ) (hge : narrow ≤ wide)
    (hn : 2 ≤ narrow) (hL1 : 1 ≤ L) (hL6 : L ≤ 6) :
    HasSum (fun m : ℕ => (1 - p) ^ m * p * z ^ (m + 1)) (p * z / (1 - (1 - p) * z)) ∧
    HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 2 * (1 - p) ^ m * p) ((2 - p) / p ^ 2) ∧
    (2 - p) / p ^ 2 - (1 / p) ^ 2 = (1 - p) / p ^ 2 ∧
    tailProb p k ≤ Real.exp (-p * (k : ℝ)) ∧
    ((1 / 2 : ℝ) * fejer (2 ^ narrow) ((0 : ℝ) - scheduleShift L) +
        ((1 / 2 : ℝ) - ((2 ^ narrow : ℕ) : ℝ)⁻¹) *
          (fejer (2 ^ narrow) ((1 : ℝ) - scheduleShift L) +
            fejer (2 ^ narrow) ((((2 ^ narrow - 1 : ℕ) : ℝ)) - scheduleShift L)) ≤
      quadrantSum narrow (scheduleShift L) / ((2 ^ narrow : ℕ) : ℝ)) ∧
    ((1 / 2 : ℝ) * fejer (2 ^ narrow) ((0 : ℝ) - scheduleShift L) +
        ((1 / 2 : ℝ) - ((2 ^ narrow : ℕ) : ℝ)⁻¹) *
          (fejer (2 ^ narrow) ((1 : ℝ) - scheduleShift L) +
            fejer (2 ^ narrow) ((((2 ^ narrow - 1 : ℕ) : ℝ)) - scheduleShift L)) ≤
      rectangleMass wide narrow (scheduleShift L) / ((2 ^ wide : ℕ) : ℝ)) ∧
    (374 / 1000 : ℝ) <
      (1 / 2 : ℝ) * fejer (2 ^ narrow) ((0 : ℝ) - scheduleShift L) +
        ((1 / 2 : ℝ) - ((2 ^ narrow : ℕ) : ℝ)⁻¹) *
          (fejer (2 ^ narrow) ((1 : ℝ) - scheduleShift L) +
            fejer (2 ^ narrow) ((((2 ^ narrow - 1 : ℕ) : ℝ)) - scheduleShift L)) :=
  ⟨rejectionPgf_hasSum hp0 hp1 hz,
   rejectionSecondMoment_hasSum hp0 hp1,
   rejectionVariance_eq hp0.ne',
   tailProb_le_exp hp0.le hp1 k,
   quadrant_ge_three_lobes narrow (scheduleShift L) (by omega),
   rectangle_ge_three_lobes wide narrow (scheduleShift L) hge (by omega),
   quadrant_three_lobes_gt_374 narrow L hn hL1 hL6⟩

/-- `thm:metaplectic`: metaplectic Clifford unitarity, conjugation of clock/shift operators,
half-Gauss sum, braid relation `(F S)³ = e^{iπ/4} I_N`, and projective `SL₂(ℤ/Nℤ)` covariance. -/
theorem thm_metaplectic (n : ℕ) (hn : 1 ≤ n) (w : MetaplecticWord) (a b : Fin (2 ^ n)) :
    let v : Fin 2 → ZMod (2 ^ n) :=
      symplecticMat n w *ᵥ ![((a.1 : ℕ) : ZMod (2 ^ n)), ((b.1 : ℕ) : ZMod (2 ^ n))]
    metaplecticS n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
    metaplecticS n * clockMatrix n * (metaplecticS n)ᴴ = clockMatrix n ∧
    metaplecticS n * shiftMatrix n * (metaplecticS n)ᴴ =
      omega2N n • (shiftMatrix n * clockMatrix n) ∧
    halfGaussSum n = Complex.exp (Real.pi * Complex.I / 4) * ((2 ^ n : ℕ) : ℝ).sqrt ∧
    fourierMatrix n * metaplecticS n * fourierMatrix n =
      Complex.exp (Real.pi * Complex.I / 4) •
        ((metaplecticS n)ᴴ * (fourierMatrix n)ᴴ * (metaplecticS n)ᴴ) ∧
    (fourierMatrix n * metaplecticS n) ^ 3 =
      Complex.exp (Real.pi * Complex.I / 4) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∧
    metaplecticMatrix n w ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
    Matrix.det (symplecticMat n w) = 1 ∧
    (∃ χ : ℂ, ‖χ‖ = 1 ∧
      metaplecticMatrix n w * weylOp n a b * (metaplecticMatrix n w)ᴴ =
        χ • weylOp n ⟨(v 0).val, ZMod.val_lt _⟩ ⟨(v 1).val, ZMod.val_lt _⟩) :=
  ⟨metaplecticS_unitary n,
   metaplecticS_conj_clock n,
   metaplecticS_conj_shift n hn,
   halfGaussSum_eq n hn,
   fourier_mul_metaplecticS_mul_fourier n hn,
   metaplectic_braid n hn,
   metaplecticMatrix_unitary n w,
   symplecticMat_det_one n w,
   metaplectic_weyl_covariance n hn w a b⟩

/-- `thm:talbot-gauss`: discrete quadratic propagator group/periodicity/half-period shift and
power-of-two quadratic Gauss sums, decimation, closed form, and Landsberg–Schaar reciprocity. -/
theorem thm_talbot_gauss (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r) (τ₁ τ₂ : ℝ) (p : ℤ) (hp : Odd p) :
    quadProp n 0 = 1 ∧
    quadProp n (τ₁ + τ₂) = quadProp n τ₁ * quadProp n τ₂ ∧
    quadProp n (τ₁ + 1) = quadProp n τ₁ ∧
    quadProp n τ₁ ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
    (∀ y x : Fin (2 ^ n),
      quadProp n τ₁ y x =
        quadProp n τ₁ ⟨(y.1 + (2 ^ n - x.1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
          ⟨0, Nat.two_pow_pos n⟩) ∧
    quadProp n (1 / 2) = shiftMatrix n ^ (2 ^ (n - 1)) ∧
    quadGaussSum p 2 = 0 ∧
    quadGaussSum p (2 ^ (r + 2)) = 2 * quadGaussSum p (2 ^ r) ∧
    quadGaussSum p 4 = 2 * (1 + if p % 4 = 1 then Complex.I else -Complex.I) ∧
    (quadGaussSum p 8 = 4 * Complex.exp (Real.pi * Complex.I * (p : ℂ) / 4) ∧
      quadGaussSum p 8 =
        (legendreTwo p : ℂ) * ((8 : ℝ).sqrt : ℂ) *
          (1 + if p % 4 = 1 then Complex.I else -Complex.I)) ∧
    quadGaussSum p (2 ^ r) =
      (legendreTwo p : ℂ) ^ r * (((2 ^ r : ℕ) : ℝ).sqrt : ℂ) *
        (1 + if p % 4 = 1 then Complex.I else -Complex.I) ∧
    ‖quadGaussSum p (2 ^ r)‖ ^ 2 = 2 * ((2 ^ r : ℕ) : ℝ) ∧
    (quadGaussSum 1 (2 ^ r) / (((2 ^ r : ℕ) : ℝ).sqrt : ℂ) =
        ((2 : ℝ).sqrt : ℂ) * Complex.exp (Real.pi * Complex.I / 4) ∧
      quadGaussSum p (2 ^ r) / quadGaussSum 1 (2 ^ r) =
        (legendreTwo p : ℂ) ^ r * (if p % 4 = 1 then 1 else -Complex.I)) :=
  ⟨quadProp_zero n,
   quadProp_add n τ₁ τ₂,
   quadProp_periodic n τ₁,
   quadProp_unitary n τ₁,
   quadProp_circulant n τ₁,
   quadProp_half n hn,
   quadGaussSum_two_odd p hp,
   quadGaussSum_decimation p r hp hr,
   quadGaussSum_four p hp,
   quadGaussSum_eight p hp,
   quadGaussSum_pow_two_closed p r hp hr,
   quadGaussSum_pow_two_normSq p r hp hr,
   landsberg_schaar_pow_two p r hp hr⟩

/-- `thm:talbot-revival`: normalization, time-reversal symmetry, dyadic revival zero leakage and
uniformity, `PR₂ = 4^r`, flat Rényi-`α` entropy, MUB chirp, Talbot–Bell maximal entanglement and
`I(B;O) = n - r`, momentum flatness, entropic uncertainty range, Faulhaber variance, and
Mandelstam–Tamm speed limit. -/
theorem thm_talbot_revival (n r : ℕ) (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (p : ℤ) (hp : Odd p) (τ : ℝ) (x y : Fin (2 ^ n)) (α : ℝ) (hα1 : α ≠ 1) :
    (∑ z : Fin (2 ^ n), talbotProb1D n τ z = 1) ∧
    (∑ u : Fin (2 ^ n), ∑ v : Fin (2 ^ n), talbotProb2D n τ u v = 1) ∧
    talbotPR2D n τ = ((∑ z : Fin (2 ^ n), talbotProb1D n τ z ^ 2)⁻¹) ^ 2 ∧
    talbotProb1D n (1 - τ) ⟨(2 ^ n - y.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ =
      talbotProb1D n τ y ∧
    talbotProb1D n (1 - τ) ⟨0, Nat.two_pow_pos n⟩ = talbotProb1D n τ ⟨0, Nat.two_pow_pos n⟩ ∧
    talbotPR2D n (1 - τ) = talbotPR2D n τ ∧
    talbotEntropy2D n (1 - τ) = talbotEntropy2D n τ ∧
    (¬ (2 ^ (n - r) ∣ y.1) →
      talbotProb1D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y = 0) ∧
    (2 ^ (n - r) ∣ y.1 →
      talbotProb1D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y = ((2 ^ r : ℕ) : ℝ)⁻¹) ∧
    talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) x y =
      (if 2 ^ (n - r) ∣ x.1 ∧ 2 ^ (n - r) ∣ y.1 then ((4 ^ r : ℕ) : ℝ)⁻¹ else 0) ∧
    talbotPR2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) = ((4 ^ r : ℕ) : ℝ) ∧
    talbotEntropy2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) = 2 * (r : ℝ) ∧
    Real.log (∑ u : Fin (2 ^ n), ∑ v : Fin (2 ^ n),
        if talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) u v = 0 then 0
        else talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) u v ^ α) /
      ((1 - α) * Real.log 2) = 2 * (r : ℝ) ∧
    talbotProb1D n ((1 : ℝ) / (2 * ((2 ^ n : ℕ) : ℝ))) y = ((2 ^ n : ℕ) : ℝ)⁻¹ ∧
    (narrowReduction (quadProp n τ) =
      (((2 ^ n : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ∧
    talbotBellMI n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) = ((n - r : ℕ) : ℝ) ∧
    talbotBellMI n ((1 : ℝ) / (2 * ((2 ^ n : ℕ) : ℝ))) = 0 ∧
    (∀ m : Fin (2 ^ n),
      ‖(fourierMatrix n * quadProp n τ) m ⟨0, Nat.two_pow_pos n⟩‖ ^ 2 = ((2 ^ n : ℕ) : ℝ)⁻¹) ∧
    ((n : ℝ) ≤ talbotEntropy1D n τ + (n : ℝ) ∧ talbotEntropy1D n τ + (n : ℝ) ≤ 2 * (n : ℝ)) ∧
    (((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (2 ^ n), (m : ℝ) ^ 2 = quadEnergyMean (2 ^ n) ∧
      ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ m ∈ Finset.range (2 ^ n), ((m : ℝ) ^ 2 - quadEnergyMean (2 ^ n)) ^ 2 =
        quadEnergyVar (2 ^ n)) ∧
    1 - talbotProb1D n τ ⟨0, Nat.two_pow_pos n⟩ ≤
      (2 * Real.pi * τ) ^ 2 * quadEnergyVar (2 ^ n) :=
  ⟨talbotProb1D_sum_eq_one n τ,
   talbotProb2D_sum_eq_one n τ,
   talbotPR2D_eq_sq n τ,
   talbotProb1D_one_sub_reflect n τ y,
   talbotProb1D_echo_sym n τ,
   talbotPR2D_one_sub n τ,
   talbotEntropy2D_one_sub n τ,
   fun hnd => (talbot_dyadic_zero_leakage n r hr1 hrn p y hnd).2,
   fun hd => talbot_dyadic_uniform n r hr1 hrn p hp y hd,
   talbotProb2D_dyadic n r hr1 hrn p hp x y,
   talbotPR2D_dyadic n r hr1 hrn p hp,
   talbotEntropy2D_dyadic n r hr1 hrn p hp,
   talbotRenyi2D_dyadic n r hr1 hrn p hp α hα1,
   talbot_mub_chirp n hn y,
   (talbotBell_maximal_entanglement n hn τ).1,
   talbotBellMI_dyadic n r hr1 hrn p hp,
   talbotBellMI_mub_zero n hn,
   talbot_momentum_flat n τ,
   talbot_entropic_uncertainty_range n τ,
   quad_energy_mean_var (2 ^ n) (Nat.two_pow_pos n),
   talbot_mandelstam_tamm n τ⟩

/-- `thm:talbot-circuit`: binary-expansion compilation without ancillas, localized-start `Q|0⟩`,
optimal `K_n` round-robin edge-coloring depth, dyadic gate cancellation, exact `n = 4` 2D logical
and Base QIR gate counts, and Hoeffding upper-tail concentration. -/
theorem thm_talbot_circuit (n m j k M : ℕ) (hm : m < 2 ^ n) (τ : ℝ) (p : ℤ) (r : ℕ)
    (y : Fin (2 ^ n)) (hjk : j < k) (hkn : k < n) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    m ^ 2 =
      (∑ i ∈ Finset.range n, bit i m * 2 ^ (2 * i)) +
        2 * ∑ i ∈ Finset.range n, ∑ l ∈ Finset.Ioo i n, bit i m * bit l m * 2 ^ (i + l) ∧
    (bitrevPerm n * bitrevQuadDiag n τ * bitrevPerm n = diagQuad n τ ∧
      (bitrevPerm n * fourierMatrix n)ᴴ * bitrevQuadDiag n τ *
          (bitrevPerm n * fourierMatrix n) = quadProp n τ) ∧
    ((bitrevPerm n * fourierMatrix n) *ᵥ Pi.single ⟨0, Nat.two_pow_pos n⟩ (1 : ℂ)) y =
      amplitudeScale (2 ^ n) ∧
    optimalQuadDepth 4 = 3 ∧
    edgeLayer n j k < optimalQuadDepth n ∧
    (∀ j₁ k₁ j₂ k₂, j₁ < k₁ → k₁ < n → j₂ < k₂ → k₂ < n →
      (j₁, k₁) ≠ (j₂, k₂) → (j₁ = j₂ ∨ j₁ = k₂ ∨ k₁ = j₂ ∨ k₁ = k₂) →
      edgeLayer n j₁ k₁ ≠ edgeLayer n j₂ k₂) ∧
    (∀ (d : ℕ) (c : ℕ → ℕ → ℕ),
      (∀ j' k', j' < k' → k' < n → c j' k' < d) →
      (∀ j₁ k₁ j₂ k₂, j₁ < k₁ → k₁ < n → j₂ < k₂ → k₂ < n →
        (j₁, k₁) ≠ (j₂, k₂) → (j₁ = j₂ ∨ j₁ = k₂ ∨ k₁ = j₂ ∨ k₁ = k₂) →
        c j₁ k₁ ≠ c j₂ k₂) →
      optimalQuadDepth n ≤ d) ∧
    ((r ≤ j + k →
        Complex.exp (-4 * Real.pi * Complex.I * ((p : ℂ) / ((2 ^ (r + 1) : ℕ) : ℂ)) *
          ((2 ^ (j + k) : ℕ) : ℂ)) = 1) ∧
      (r + 1 ≤ 2 * j →
        Complex.exp (-2 * Real.pi * Complex.I * ((p : ℂ) / ((2 ^ (r + 1) : ℕ) : ℂ)) *
          ((2 ^ (2 * j) : ℕ) : ℂ)) = 1)) ∧
    (talbot2DHadamards 4 = 16 ∧ talbot2DR1 4 = 8 ∧ talbot2DCR1 4 = 24 ∧
      talbot2DBaseCX 4 = 48 ∧ talbot2DBaseRZ 4 = 80 ∧ talbot2DBaseM 4 = 8) ∧
    (∑ s ∈ Finset.range (M + 1),
      if (s : ℝ) ≥ (M : ℝ) * (q + ε) then
        (Nat.choose M s : ℝ) * q ^ s * (1 - q) ^ (M - s)
      else 0) ≤ Real.exp (-2 * (M : ℝ) * ε ^ 2) :=
  ⟨sq_binary_expansion n m hm,
   bitrevQuadDiag_compiles n τ,
   qft_apply_zero n y,
   optimalQuadDepth_four,
   edgeLayer_lt_optimalQuadDepth n j k hjk hkn,
   edgeLayer_proper n,
   optimalQuadDepth_lower_bound n,
   talbot_dyadic_gate_cancellation p r j k,
   talbot2D_gate_counts_four,
   hoeffding_binomial_upper M hq0 hq1 hε⟩

/-- `prop:talbot-certificate`: three exact zero sites, strict positivity at `τ = 1/7`, and
kernel-checked `2⁻⁸⁰` `PR₂` / `H₂` enclosures at `τ ∈ {1/3, 1/5, 1/7, 1/10}` for `N = 16`
(`n = 4`). -/
theorem prop_talbot_certificate :
    talbotProb1D 4 (1 / 3 : ℝ) ⟨8, by decide⟩ = 0 ∧
    talbotProb1D 4 (1 / 5 : ℝ) ⟨8, by decide⟩ = 0 ∧
    talbotProb1D 4 (1 / 10 : ℝ) ⟨0, by decide⟩ = 0 ∧
    (∀ y : Fin 16, 0 < talbotProb1D 4 (1 / 7 : ℝ) y) ∧
    (((187472515 / 10000000 : ℝ) < talbotPR2D 4 (1 / 3 : ℝ) ∧
        talbotPR2D 4 (1 / 3 : ℝ) < 187472525 / 10000000) ∧
      ((5041651 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 3 : ℝ) ∧
        talbotEntropy2D 4 (1 / 3 : ℝ) < 5041652 / 1000000)) ∧
    (((459437555 / 10000000 : ℝ) < talbotPR2D 4 (1 / 5 : ℝ) ∧
        talbotPR2D 4 (1 / 5 : ℝ) < 459437565 / 10000000) ∧
      ((6092864 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 5 : ℝ) ∧
        talbotEntropy2D 4 (1 / 5 : ℝ) < 6092865 / 1000000)) ∧
    (((828973715 / 10000000 : ℝ) < talbotPR2D 4 (1 / 7 : ℝ) ∧
        talbotPR2D 4 (1 / 7 : ℝ) < 828973725 / 10000000) ∧
      ((6835764 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 7 : ℝ) ∧
        talbotEntropy2D 4 (1 / 7 : ℝ) < 6835765 / 1000000)) ∧
    (((439696645 / 10000000 : ℝ) < talbotPR2D 4 (1 / 10 : ℝ) ∧
        talbotPR2D 4 (1 / 10 : ℝ) < 439696655 / 10000000) ∧
      ((6143570 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 10 : ℝ) ∧
        talbotEntropy2D 4 (1 / 10 : ℝ) < 6143571 / 1000000)) :=
  BotgeLean.prop_talbot_certificate

/-- `thm:quad-ghz`: four-party spectral GHZ 3-Fejér product law, uniform `w₁` marginal,
quad register budget, and exact native gate counts. -/
theorem thm_quad_ghz (nmax nmin : ℕ) (hle : nmin ≤ nmax) :
    (∀ {s : ℝ} (_hs : ∀ k : ℤ, s ≠ k) (w1 w2 : Fin (2 ^ nmax)) (n1 n2 : Fin (2 ^ nmin)),
      ‖quadAmplitude nmax nmin hle s w1 w2 n1 n2‖ ^ 2 =
        ((2 ^ nmax : ℕ) : ℝ)⁻¹ *
          fejer (2 ^ nmin) ((((n1.1 : ℝ) - (wideHighSlice hle w1).1) - s)) *
          fejer (2 ^ nmax) (((w2.1 : ℝ) - w1.1) - (1 + s)) *
          fejer (2 ^ nmin) ((((n2.1 : ℝ) - (wideHighSlice hle w1).1) - (1 + s)))) ∧
    (∀ (s : ℝ) (w1 : Fin (2 ^ nmax)),
      ∑ n1 : Fin (2 ^ nmin), ∑ w2 : Fin (2 ^ nmax), ∑ n2 : Fin (2 ^ nmin),
        ‖quadAmplitude nmax nmin hle s w1 w2 n1 n2‖ ^ 2 = ((2 ^ nmax : ℕ) : ℝ)⁻¹) ∧
    (∀ nb no : ℕ, 1 ≤ nb → nb ≤ 5 → 1 ≤ no → no ≤ min 7 (8 - nb) → 2 * (nb + no) ≤ 16) ∧
    (quadHadamards 4 4 = 28 ∧ quadCX 4 4 = 84 ∧ quadRZ 4 4 = 120 ∧ quadM 4 4 = 16) :=
  thm_quad_ghz_proof nmax nmin hle

/-- `thm:qaoa-schedule`: depth-1 Grover-mixer QAOA normalization, universal expected-cost
advantage at `γ = 3/4, β = -π/2`, and zero-ancilla Gray-code gate counts. -/
theorem thm_qaoa_schedule {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ)
    (hc : ∀ x : Fin N, 0 ≤ c x ∧ c x ≤ 1) :
    (∀ γ β : ℝ, (∀ x : Fin N, 0 ≤ qaoaProb c γ β x) ∧ ∑ x : Fin N, qaoaProb c γ β x = 1) ∧
      ∑ x : Fin N, c x * qaoaProb c (3 / 4) (-(Real.pi / 2)) x ≤
        uniformMean c - (15 / 64 : ℝ) * costVariance c ∧
      (qaoaHadamards 3 = 9 ∧ qaoaRZ 3 = 14 ∧ qaoaCX 3 = 12 ∧ qaoaM 3 = 3) :=
  thm_qaoa_schedule_proof hN c hc

/-- `thm:grover-mask`: 5-qubit Grover rotation recurrence, Chebyshev hit probabilities for
`k ≤ 4`, exact unit hit at `M = 8`, chemistry floor `≥ 63/100` on `1..=12`, universal floor
`≥ 7/16` on `1..=32`, and Base QIR gate counts. -/
theorem thm_grover_mask (θ : ℝ) (k : ℕ) (hk : k ≤ 4) :
    (groverAmp θ k = (Real.sin ((2 * k + 1 : ℕ) * θ), Real.cos ((2 * k + 1 : ℕ) * θ)) ∧
      groverPoly k (Real.sin θ ^ 2) = Real.sin ((2 * k + 1 : ℕ) * θ) ^ 2) ∧
    groverHitProb 8 = 1 ∧
    (∀ M : ℕ, 1 ≤ M → M ≤ 12 → (63 / 100 : ℝ) ≤ groverHitProb M) ∧
    (∀ M : ℕ, 1 ≤ M → M ≤ 32 → (7 / 16 : ℝ) ≤ groverHitProb M) ∧
    (groverQirH k = 5 + 10 * k ∧ groverQirRZ k = 62 * k ∧
      groverQirCX k = 60 * k ∧ groverQirM = 5) :=
  thm_grover_mask_proof θ k hk

/-- `thm:huckel-trotter`: 4-qubit half-filled subspace size `6`, exact particle-number invariance
under nearest-neighbor XY hopping, 1,3-butadiene characteristic factorization and positive
delocalization energy `2√5 - 4 > 0`, and Base QIR gate counts. -/
theorem thm_huckel_trotter (s : ℕ) :
    (Finset.univ.filter (fun b : Fin 16 => weight4 b = 2)).card = 6 ∧
    (∀ (j : Fin 3) (b : Fin 16), weight4 (xyHopFlip j b) = weight4 b) ∧
    (∀ lam : ℝ, lam ^ 4 - 3 * lam ^ 2 + 1 = (lam ^ 2 - lam - 1) * (lam ^ 2 + lam - 1)) ∧
    (let r1 : ℝ := (1 + Real.sqrt 5) / 2
     let r2 : ℝ := (-1 + Real.sqrt 5) / 2
     (r1 ^ 4 - 3 * r1 ^ 2 + 1 = 0 ∧ r2 ^ 4 - 3 * r2 ^ 2 + 1 = 0) ∧
     2 * (r1 + r2) - 4 = 2 * Real.sqrt 5 - 4 ∧
     0 < 2 * Real.sqrt 5 - 4) ∧
    (huckelQirX = 2 ∧ huckelQirRZ s = 22 * s ∧ huckelQirH s = 24 * s ∧
      huckelQirCX s = 12 * s ∧ huckelQirM = 4) :=
  thm_huckel_trotter_proof s

end

end BotgeLean.Paper
