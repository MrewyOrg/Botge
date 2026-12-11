/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Circuit
public import BotgeLean.Compile
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Depth schedule (`prop:compile`)

Number the forward Fourier layers from `0`. The Hadamard on qubit `i` lies in layer
`2 (n - 1 - i)`, and the controlled phase from control `c` onto target `t < c` lies in
layer `2 (n - 1 - c) + (c - t)`. The last layer index is `2 (n - 1)`, so the block has
depth `2 n - 1`. Gates in one layer are disjoint. The diagonal phases occupy layer
`2 n - 1`, and the adjoint block is the time reversal on layers `2 n, …, 4 n - 2`.
One wide Hadamard layer and one layer of controlled-NOT gates precede that filter, so
the logical depth of this layering is exactly `4 n + 1`. `prop:compile` also says that
the same gate set admits no shorter schedule, because each controlled phase on the spine
fails to commute with the Hadamard on either of its qubits. Those pairs do not commute, so
the `2 n - 1` forward spine gates occupy strictly increasing layers in every schedule that
preserves the product. The diagonal phase on qubit `0` is `exp (I * π * s)`, and for each
scheduled shift it fails to commute with the Hadamard on that qubit. The adjoint spine is
the conjugate transpose of the forward spine, so the same pairs fail to commute in reverse.
Both spines and that phase therefore occupy `4 n - 1` layers, and the two leading layers
make the depth at least `4 n + 1`.
-/

namespace BotgeLean

@[expose] public section

/-- Layer of the Hadamard on qubit `i` inside a forward block of width `n`. -/
def hadamardLayer (n i : ℕ) : ℕ :=
  2 * (n - 1 - i)

/-- Layer of the controlled phase from `c` onto `t` inside a forward block of width `n`. -/
def phaseLayer (n c t : ℕ) : ℕ :=
  2 * (n - 1 - c) + (c - t)

/-- Forward-block layer of one Fourier gate. -/
def forwardLayer (n : ℕ) : QGate → ℕ
  | QGate.H q => hadamardLayer n q
  | QGate.CR c t _ => phaseLayer n c t

/-- Qubits touched by one Fourier gate. -/
def gateQubits : QGate → Finset ℕ
  | QGate.H q => {q}
  | QGate.CR c t _ => {c, t}

/-- `qftGates m` is a suffix of `qftGates n` whenever `m ≤ n`. -/
theorem qftGates_suffix (m n : ℕ) (hmn : m ≤ n) :
    ∃ p : List QGate, qftGates n = p ++ qftGates m := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨[], by simp [qftGates]⟩
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact ⟨[], rfl⟩
    · obtain ⟨p, hp⟩ := ih m (Nat.le_of_lt_succ hlt)
      refine ⟨([QGate.H n] ++ phasePrefix n n) ++ p, ?_⟩
      rw [qftGates_succ_append, hp, ← List.append_assoc]

/-- The target of a controlled phase lies below its control. -/
def targetBelow : QGate → Prop
  | QGate.H _ => True
  | QGate.CR c t _ => t < c

/-- Every controlled phase in `qftGates` has its target below its control. -/
theorem qftGates_target_lt (n : ℕ) (g : QGate) (hg : g ∈ qftGates n) : targetBelow g := by
  induction n generalizing g with
  | zero => simp [qftGates] at hg
  | succ n ih =>
    simp only [qftGates, List.mem_append, List.mem_cons, List.mem_map] at hg
    rcases hg with hg | hg
    · rcases hg with h | ⟨j, hj, h⟩
      · rw [h]
        simp [targetBelow]
      · rw [← h]
        have hj' : j < n := List.mem_range.mp hj
        simp [targetBelow]
        omega
    · exact ih g hg

/-- The controlled-phase power in `qftGates` is the distance between its qubits. -/
theorem qftGates_power (n c t k : ℕ) (hg : QGate.CR c t k ∈ qftGates n) : k = c - t := by
  induction n generalizing c t k with
  | zero => simp [qftGates] at hg
  | succ n ih =>
    simp only [qftGates, List.mem_append, List.mem_cons, List.mem_map] at hg
    rcases hg with hg | hg
    · rcases hg with h | ⟨j, hj, h⟩
      · cases h
      · cases h
        have hj' : j < n := List.mem_range.mp hj
        omega
    · exact ih c t k hg

/-- The Hadamard on qubit `q` belongs to every wider rotation-form list. -/
theorem hadamard_mem (q n : ℕ) (hq : q < n) : QGate.H q ∈ qftGates n := by
  have hhead : QGate.H q ∈ qftGates (q + 1) := by simp [qftGates]
  obtain ⟨p, hp⟩ := qftGates_suffix (q + 1) n hq
  rw [hp]
  exact List.mem_append_right p hhead

/-- The adjacent phase `CR q (q - 1)` belongs to `phasePrefix q q`. -/
theorem adjacent_in_prefix (q : ℕ) (hq : 0 < q) :
    QGate.CR q (q - 1) 1 ∈ phasePrefix q q := by
  refine List.mem_map.mpr ⟨0, List.mem_range.mpr hq, ?_⟩
  simp

/-- The adjacent phase on control `q` belongs to every list wider than `q`. -/
theorem adjacent_mem (q n : ℕ) (hq : 0 < q) (hn : q < n) :
    QGate.CR q (q - 1) 1 ∈ qftGates n := by
  have hphase : QGate.CR q (q - 1) 1 ∈ qftGates (q + 1) := by
    rw [qftGates_succ_append]
    exact List.mem_append_left _ (List.mem_append_right _ (adjacent_in_prefix q hq))
  obtain ⟨p, hp⟩ := qftGates_suffix (q + 1) n (Nat.succ_le_of_lt hn)
  rw [hp]
  exact List.mem_append_right p hphase

/-- A Hadamard layer plus twice the qubit index recovers `2 (n - 1)`. -/
theorem hadamard_layer_sum (n i : ℕ) (hi : i < n) :
    hadamardLayer n i + 2 * i = 2 * (n - 1) := by
  unfold hadamardLayer
  omega

/-- A phase layer plus the two qubit indices recovers `2 (n - 1)`. -/
theorem phase_layer_sum (n c t : ℕ) (ht : t ≤ c) (hc : c < n) :
    phaseLayer n c t + (c + t) = 2 * (n - 1) := by
  unfold phaseLayer
  omega

/-- Every forward gate lies in a layer at most `2 n - 2`. -/
theorem forward_layer_le (n : ℕ) (hn : 0 < n) (g : QGate) (hg : g ∈ qftGates n) :
    forwardLayer n g ≤ 2 * n - 2 := by
  cases g with
  | H q =>
    have hq : q < n := by simpa [QGate.below] using qftGates_below n (QGate.H q) hg
    have hsum := hadamard_layer_sum n q hq
    calc
      forwardLayer n (QGate.H q) = hadamardLayer n q := rfl
      _ ≤ 2 * (n - 1) := by omega
      _ = 2 * n - 2 := by omega
  | CR c t k =>
    have hbelow := qftGates_below n (QGate.CR c t k) hg
    have ht : t < c := qftGates_target_lt n (QGate.CR c t k) hg
    have hsum := phase_layer_sum n c t (Nat.le_of_lt ht) hbelow.1
    calc
      forwardLayer n (QGate.CR c t k) = phaseLayer n c t := rfl
      _ ≤ 2 * (n - 1) := by omega
      _ = 2 * n - 2 := by omega

/-- The Hadamard on qubit `0` occupies the last forward layer. -/
theorem hadamard_zero_layer (n : ℕ) (hn : 0 < n) :
    forwardLayer n (QGate.H 0) = 2 * n - 2 := by
  simp only [forwardLayer, hadamardLayer, Nat.sub_zero]
  omega

/-- Equal Hadamard layers are the same qubit. -/
theorem hadamard_layer_injective (n i j : ℕ) (hi : i < n) (hj : j < n)
    (hl : hadamardLayer n i = hadamardLayer n j) : i = j := by
  have hi' := hadamard_layer_sum n i hi
  have hj' := hadamard_layer_sum n j hj
  omega

/-- Equal phase layers have the same qubit-index sum. -/
theorem phase_layer_sum_eq (n c t c' t' : ℕ) (ht : t ≤ c) (ht' : t' ≤ c')
    (hc : c < n) (hc' : c' < n) (hl : phaseLayer n c t = phaseLayer n c' t') :
    c + t = c' + t' := by
  have h := phase_layer_sum n c t ht hc
  have h' := phase_layer_sum n c' t' ht' hc'
  omega

/-- Two forward gates in one layer touch disjoint qubits. -/
theorem forward_layer_disjoint (n : ℕ) (g g' : QGate) (hg : g ∈ qftGates n)
    (hg' : g' ∈ qftGates n) (hne : g ≠ g') (hl : forwardLayer n g = forwardLayer n g') :
    Disjoint (gateQubits g) (gateQubits g') := by
  cases g with
  | H q =>
    cases g' with
    | H q' =>
      have hq : q < n := by simpa [QGate.below] using qftGates_below n (QGate.H q) hg
      have hq' : q' < n := by simpa [QGate.below] using qftGates_below n (QGate.H q') hg'
      have hqq : q = q' :=
        hadamard_layer_injective n q q' hq hq' (by simpa [forwardLayer] using hl)
      subst hqq
      exact False.elim (hne rfl)
    | CR c t k =>
      have hq : q < n := by simpa [QGate.below] using qftGates_below n (QGate.H q) hg
      have hbelow := qftGates_below n (QGate.CR c t k) hg'
      have ht : t < c := qftGates_target_lt n (QGate.CR c t k) hg'
      have hsumH := hadamard_layer_sum n q hq
      have hsumP := phase_layer_sum n c t (Nat.le_of_lt ht) hbelow.1
      have hl' : hadamardLayer n q = phaseLayer n c t := by simpa [forwardLayer] using hl
      have hidx : 2 * q = c + t := by omega
      refine Finset.disjoint_left.mpr ?_
      intro a ha hb
      simp only [gateQubits, Finset.mem_singleton] at ha
      simp only [gateQubits, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · omega
      · omega
  | CR c t k =>
    cases g' with
    | H q =>
      have hq : q < n := by simpa [QGate.below] using qftGates_below n (QGate.H q) hg'
      have hbelow := qftGates_below n (QGate.CR c t k) hg
      have ht : t < c := qftGates_target_lt n (QGate.CR c t k) hg
      have hsumH := hadamard_layer_sum n q hq
      have hsumP := phase_layer_sum n c t (Nat.le_of_lt ht) hbelow.1
      have hl' : phaseLayer n c t = hadamardLayer n q := by simpa [forwardLayer] using hl
      have hidx : c + t = 2 * q := by omega
      refine Finset.disjoint_left.mpr ?_
      intro a ha hb
      simp only [gateQubits, Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [gateQubits, Finset.mem_singleton] at hb
      rcases ha with rfl | rfl
      · omega
      · omega
    | CR c' t' k' =>
      have hbelow := qftGates_below n (QGate.CR c t k) hg
      have hbelow' := qftGates_below n (QGate.CR c' t' k') hg'
      have ht : t < c := qftGates_target_lt n (QGate.CR c t k) hg
      have ht' : t' < c' := qftGates_target_lt n (QGate.CR c' t' k') hg'
      have hsum := phase_layer_sum_eq n c t c' t' (Nat.le_of_lt ht) (Nat.le_of_lt ht')
        hbelow.1 hbelow'.1 (by simpa [forwardLayer] using hl)
      have hk := qftGates_power n c t k hg
      have hk' := qftGates_power n c' t' k' hg'
      by_cases hpair : c = c' ∧ t = t'
      · rcases hpair with ⟨rfl, rfl⟩
        have : k = k' := by omega
        subst this
        exact False.elim (hne rfl)
      · refine Finset.disjoint_left.mpr ?_
        intro a ha hb
        simp only [gateQubits, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

/-- Gate `j` of the dependency spine, for `j < 2 n - 1`. -/
def spineGate (n j : ℕ) : QGate :=
  if j % 2 = 0 then QGate.H (n - 1 - j / 2)
  else QGate.CR (n - 1 - j / 2) (n - 2 - j / 2) 1

/-- The spine gate at index `j` lies in forward layer `j`. -/
theorem spine_layer (n j : ℕ) (hn : 0 < n) (hj : j < 2 * n - 1) :
    forwardLayer n (spineGate n j) = j := by
  unfold spineGate
  by_cases he : j % 2 = 0
  · simp only [he, ite_true, forwardLayer, hadamardLayer]
    have hm : j / 2 ≤ n - 1 := by omega
    omega
  · simp only [he, ite_false, forwardLayer, phaseLayer]
    have hm : j / 2 ≤ n - 2 := by omega
    omega

/-- Every spine gate belongs to `qftGates n`. -/
theorem spine_mem (n j : ℕ) (hn : 0 < n) (hj : j < 2 * n - 1) :
    spineGate n j ∈ qftGates n := by
  unfold spineGate
  by_cases he : j % 2 = 0
  · simp only [he, ite_true]
    exact hadamard_mem (n - 1 - j / 2) n (by omega)
  · simp only [he, ite_false]
    have htarget : n - 1 - j / 2 - 1 = n - 2 - j / 2 := by omega
    rw [← htarget]
    exact adjacent_mem (n - 1 - j / 2) n (by omega) (by omega)

/-- Consecutive spine gates share a qubit. -/
theorem spine_share (n j : ℕ) :
    ¬ Disjoint (gateQubits (spineGate n j)) (gateQubits (spineGate n (j + 1))) := by
  unfold spineGate
  by_cases he : j % 2 = 0
  · have ho : (j + 1) % 2 ≠ 0 := by omega
    have hdiv : (j + 1) / 2 = j / 2 := by omega
    simp only [he, ho, hdiv, ite_true, ite_false]
    refine fun h => ?_
    have hmem : (n - 1 - j / 2) ∈ gateQubits (QGate.H (n - 1 - j / 2)) := by
      simp [gateQubits]
    have hmem' : (n - 1 - j / 2) ∈
        gateQubits (QGate.CR (n - 1 - j / 2) (n - 2 - j / 2) 1) := by
      simp [gateQubits]
    exact Finset.disjoint_left.mp h hmem hmem'
  · have ho : (j + 1) % 2 = 0 := by omega
    have hidx : n - 2 - j / 2 = n - 1 - (j + 1) / 2 := by omega
    simp only [he, ho, ite_false, ite_true]
    refine fun h => ?_
    have hmem : (n - 1 - (j + 1) / 2) ∈
        gateQubits (QGate.CR (n - 1 - j / 2) (n - 2 - j / 2) 1) := by
      simp [gateQubits, hidx]
    have hmem' : (n - 1 - (j + 1) / 2) ∈
        gateQubits (QGate.H (n - 1 - (j + 1) / 2)) := by
      simp [gateQubits]
    exact Finset.disjoint_left.mp h hmem hmem'

/-- Layer of one narrow-filter step: forward block, diagonal phase, then the reversed adjoint. -/
def sandwichLayer (n : ℕ) : FilterStep → ℕ
  | FilterStep.forward g => forwardLayer n g
  | FilterStep.phase _ _ => 2 * n - 1
  | FilterStep.adjoint g => 4 * n - 2 - forwardLayer n g

/-- The diagonal phase sits one layer after the last forward Hadamard. -/
theorem phase_after_forward (n : ℕ) (hn : 0 < n) (s : ℚ) :
    sandwichLayer n (FilterStep.phase 0 s) = forwardLayer n (QGate.H 0) + 1 := by
  simp only [sandwichLayer, hadamard_zero_layer n hn]
  omega

/-- Reversing a forward layer lands in `2 n, …, 4 n - 2`. -/
theorem adjoint_layer_range (n : ℕ) (hn : 0 < n) (g : QGate) (hg : g ∈ qftGates n) :
    2 * n ≤ sandwichLayer n (FilterStep.adjoint g) ∧
      sandwichLayer n (FilterStep.adjoint g) ≤ 4 * n - 2 := by
  have hle := forward_layer_le n hn g hg
  constructor
  · simp only [sandwichLayer]
    omega
  · simp only [sandwichLayer]
    omega

/-- Every narrow-filter step occupies a layer below `4 n - 1`. -/
theorem sandwich_layer_lt (n : ℕ) (hn : 0 < n) (shift : ℚ) (s : FilterStep)
    (hs : s ∈ narrowFilter n shift) : sandwichLayer n s < 4 * n - 1 := by
  rcases List.mem_append.mp hs with hleft | hadj
  · rcases List.mem_append.mp hleft with hforward | hphase
    · rcases List.mem_map.mp hforward with ⟨g, hg, rfl⟩
      have hle := forward_layer_le n hn g hg
      simp only [sandwichLayer]
      omega
    · rcases List.mem_map.mp hphase with ⟨q, _, rfl⟩
      simp only [sandwichLayer]
      omega
  · rcases List.mem_map.mp hadj with ⟨g, hg, rfl⟩
    have hg' : g ∈ qftGates n := List.mem_reverse.mp hg
    have hle := forward_layer_le n hn g hg'
    simp only [sandwichLayer]
    omega

/-- The reversed top Hadamard occupies the last narrow layer. -/
theorem adjoint_top_layer (n : ℕ) (hn : 0 < n) :
    sandwichLayer n (FilterStep.adjoint (QGate.H (n - 1))) = 4 * n - 2 := by
  have hzero : forwardLayer n (QGate.H (n - 1)) = 0 := by
    simp only [forwardLayer, hadamardLayer]
    omega
  simp only [sandwichLayer, hzero, Nat.sub_zero]

/-- The last narrow layer is attained. -/
theorem adjoint_top_mem (n : ℕ) (hn : 0 < n) (s : ℚ) :
    FilterStep.adjoint (QGate.H (n - 1)) ∈ narrowFilter n s := by
  have hg : QGate.H (n - 1) ∈ qftGates n := hadamard_mem (n - 1) n (by omega)
  simp only [narrowFilter]
  refine List.mem_append_right _ ?_
  exact List.mem_map.mpr ⟨QGate.H (n - 1), List.mem_reverse.mpr hg, rfl⟩

/-- Two leading layers plus the narrow filter are the logical depth `4 n + 1`. -/
theorem depth_eq_logical (n : ℕ) (hn : 0 < n) :
    2 + (4 * n - 1) = logicalDepth n := by
  unfold logicalDepth
  omega

/-- The forward block, the diagonal, and the adjoint use `4 n - 1` layers. -/
theorem narrow_depth (n : ℕ) (hn : 0 < n) :
    (4 * n - 2) + 1 = 4 * n - 1 := by
  omega

/-- `2 ^ (c + 1) = 4 * 2 ^ (c - 1)` and `2 ^ c = 2 * 2 ^ (c - 1)`. -/
theorem pow_pair (c : ℕ) (hc : 0 < c) :
    2 ^ (c + 1) = 4 * 2 ^ (c - 1) ∧ 2 ^ c = 2 * 2 ^ (c - 1) := by
  cases c with
  | zero => omega
  | succ k =>
    refine ⟨?_, ?_⟩
    · simp only [Nat.pow_succ]
      have hk : k + 1 - 1 = k := by omega
      rw [hk]
      have hfour : 2 ^ k * 2 * 2 = 2 ^ k * 4 := by
        rw [Nat.mul_assoc]
      rw [hfour, Nat.mul_comm]
    · simp [Nat.pow_succ, Nat.mul_comm]

/-- Bit `q` of `2 ^ q` is `1`. -/
theorem bit_pow (q : ℕ) : bit q (2 ^ q) = 1 := by
  simp [bit, Nat.div_self (Nat.two_pow_pos q)]

/-- Both high bits of `2 ^ c + 2 ^ (c - 1)` are `1`. -/
theorem bit_pair (c : ℕ) (hc : 0 < c) :
    bit c (2 ^ c + 2 ^ (c - 1)) = 1 ∧ bit (c - 1) (2 ^ c + 2 ^ (c - 1)) = 1 := by
  have htwo : 2 ^ c = 2 * 2 ^ (c - 1) := by
    cases c with
    | zero => omega
    | succ c =>
      simp [Nat.pow_succ, Nat.mul_comm]
  have hp : 0 < 2 ^ (c - 1) := Nat.two_pow_pos _
  have hsum : 2 ^ c + 2 ^ (c - 1) = 3 * 2 ^ (c - 1) := by
    rw [htwo]
    ring
  refine ⟨?_, ?_⟩
  · rw [bit, hsum, htwo, Nat.mul_div_mul_right 3 2 hp]
  · rw [bit, hsum, Nat.mul_div_left _ hp]

/-- A Hadamard followed by a diagonal phase multiplies the column phase. -/
theorem hadamard_mul_phase (n q c t k : ℕ) (y x : Fin (2 ^ n)) :
    (gateMatrix n (QGate.H q) * gateMatrix n (QGate.CR c t k)) y x =
      hAmp q x.1 y.1 * crPhase c t k x.1 := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single x ?_ ?_).trans ?_
  · intro z _ hzx
    have hval : z.1 ≠ x.1 := fun h => hzx (Fin.ext h)
    simp [gateMatrix, gateEntry, hval]
  · intro hx
    exact absurd (Finset.mem_univ x) hx
  · simp [gateMatrix, gateEntry]

/-- A diagonal phase followed by a Hadamard multiplies the row phase. -/
theorem phase_mul_hadamard (n q c t k : ℕ) (y x : Fin (2 ^ n)) :
    (gateMatrix n (QGate.CR c t k) * gateMatrix n (QGate.H q)) y x =
      crPhase c t k y.1 * hAmp q x.1 y.1 := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single y ?_ ?_).trans ?_
  · intro z _ hzy
    have hval : y.1 ≠ z.1 := fun h => hzy (Fin.ext h.symm)
    simp [gateMatrix, gateEntry, hval]
  · intro hy
    exact absurd (Finset.mem_univ y) hy
  · simp [gateMatrix, gateEntry]

/-- The adjacent power-`1` phase does not commute with the Hadamard on its control. -/
theorem phase_not_commute_control (n c : ℕ) (hc : 0 < c) (hn : c < n) :
    gateMatrix n (QGate.H c) * gateMatrix n (QGate.CR c (c - 1) 1) ≠
      gateMatrix n (QGate.CR c (c - 1) 1) * gateMatrix n (QGate.H c) := by
  let xNat := 2 ^ c + 2 ^ (c - 1)
  let yNat := 2 ^ (c - 1)
  have hpow := pow_pair c hc
  have hxlt : xNat < 2 ^ n := by
    have hsum : 2 ^ c + 2 ^ (c - 1) = 3 * 2 ^ (c - 1) := by
      rw [hpow.2]
      ring
    have hlt : xNat < 2 ^ (c + 1) := by
      dsimp [xNat]
      rw [hsum, hpow.1]
      exact Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.two_pow_pos _)
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  have hylt : yNat < 2 ^ n := by
    dsimp [yNat]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  let x : Fin (2 ^ n) := ⟨xNat, hxlt⟩
  let y : Fin (2 ^ n) := ⟨yNat, hylt⟩
  intro hcomm
  have hentry := congr_fun (congr_fun hcomm y) x
  rw [hadamard_mul_phase, phase_mul_hadamard] at hentry
  have hbits := bit_pair c hc
  have hybit : bit c yNat = 0 := by
    dsimp [yNat]
    simp only [bit]
    have hlt : 2 ^ (c - 1) < 2 ^ c :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    rw [Nat.div_eq_of_lt hlt]
  have hphaseX : crPhase c (c - 1) 1 xNat = Complex.I := by
    dsimp [xNat, crPhase]
    rw [hbits.1, hbits.2]
    simp only [and_self, ↓reduceIte]
    have harg : Complex.I * ↑Real.pi / 2 = ↑Real.pi / 2 * Complex.I := by ring
    rw [harg]
    exact Complex.exp_pi_div_two_mul_I
  have hphaseY : crPhase c (c - 1) 1 yNat = 1 := by
    simp [crPhase, hybit]
  have hamp : hAmp c xNat yNat = amplitudeScale 2 := by
    have hmod : xNat % 2 ^ c = yNat % 2 ^ c := by
      dsimp [xNat, yNat]
      have hlt : 2 ^ (c - 1) < 2 ^ c :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hlt]
      exact Nat.mod_eq_of_lt hlt
    have hdiv : xNat / 2 ^ (c + 1) = yNat / 2 ^ (c + 1) := by
      dsimp [xNat, yNat]
      have hx : xNat < 2 ^ (c + 1) := by
        have hsum : 2 ^ c + 2 ^ (c - 1) = 3 * 2 ^ (c - 1) := by
          rw [hpow.2]
          ring
        dsimp [xNat]
        rw [hsum, hpow.1]
        exact Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.two_pow_pos _)
      have hy : yNat < 2 ^ (c + 1) := by
        dsimp [yNat]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      rw [Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]
    have hsign : bit c yNat * bit c xNat = 0 := by simp [hybit]
    simp [hAmp, hmod, hdiv, hsign]
  rw [hamp, hphaseX, hphaseY] at hentry
  have hscale : amplitudeScale 2 ≠ 0 := by
    unfold amplitudeScale
    change ((2 : ℂ)⁻¹) ^ (1 / 2 : ℂ) ≠ 0
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have hdiff : (Complex.I - 1) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [Complex.sub_re, Complex.I_re, Complex.one_re] at this
  rw [one_mul] at hentry
  nth_rw 2 [← mul_one (amplitudeScale 2)] at hentry
  have hzero : amplitudeScale 2 * Complex.I - amplitudeScale 2 * 1 = 0 :=
    sub_eq_zero.mpr hentry
  rw [← mul_sub] at hzero
  exact mul_ne_zero hscale hdiff hzero

/-- A nonzero scale times `I` is not the scale itself. -/
theorem amp_phase_ne (a : ℂ) (ha : a ≠ 0) : a * Complex.I ≠ a := by
  intro h
  nth_rw 2 [← mul_one a] at h
  have hzero : a * Complex.I - a * 1 = 0 := sub_eq_zero.mpr h
  rw [← mul_sub] at hzero
  have hdiff : Complex.I - 1 ≠ 0 := by
    intro hI
    have := congrArg Complex.re hI
    simp [Complex.sub_re, Complex.I_re, Complex.one_re] at this
  exact mul_ne_zero ha hdiff hzero

/-- The adjacent power-`1` phase does not commute with the Hadamard on its target. -/
theorem phase_not_commute_target (n c : ℕ) (hc : 0 < c) (hn : c < n) :
    gateMatrix n (QGate.H (c - 1)) * gateMatrix n (QGate.CR c (c - 1) 1) ≠
      gateMatrix n (QGate.CR c (c - 1) 1) * gateMatrix n (QGate.H (c - 1)) := by
  let xNat := 2 ^ c + 2 ^ (c - 1)
  let yNat := 2 ^ c
  have hpow := pow_pair c hc
  have hxlt : xNat < 2 ^ n := by
    have hsum : 2 ^ c + 2 ^ (c - 1) = 3 * 2 ^ (c - 1) := by
      rw [hpow.2]
      ring
    have hlt : xNat < 2 ^ (c + 1) := by
      dsimp [xNat]
      rw [hsum, hpow.1]
      exact Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.two_pow_pos _)
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  have hylt : yNat < 2 ^ n := by
    dsimp [yNat]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_le_of_lt (Nat.le_refl c) hn)
  let x : Fin (2 ^ n) := ⟨xNat, hxlt⟩
  let y : Fin (2 ^ n) := ⟨yNat, hylt⟩
  intro hcomm
  have hentry := congr_fun (congr_fun hcomm y) x
  rw [hadamard_mul_phase, phase_mul_hadamard] at hentry
  have hbits := bit_pair c hc
  have hybit : bit (c - 1) yNat = 0 := by
    dsimp [yNat]
    have htwo : 2 ^ c = 2 * 2 ^ (c - 1) := hpow.2
    simp only [bit, htwo]
    have hp := Nat.two_pow_pos (c - 1)
    rw [Nat.div_eq_of_eq_mul_left hp rfl]
  have hphaseX : crPhase c (c - 1) 1 xNat = Complex.I := by
    dsimp [xNat, crPhase]
    rw [hbits.1, hbits.2]
    simp only [and_self, ↓reduceIte]
    have harg : Complex.I * ↑Real.pi / 2 = ↑Real.pi / 2 * Complex.I := by ring
    rw [harg]
    exact Complex.exp_pi_div_two_mul_I
  have hphaseY : crPhase c (c - 1) 1 yNat = 1 := by
    have hneg : ¬ (bit c yNat = 1 ∧ bit (c - 1) yNat = 1) := by
      rw [hybit]
      intro hcond
      exact Nat.zero_ne_one hcond.2
    simpa only [crPhase] using ite_eq_right hneg
  have hamp : hAmp (c - 1) xNat yNat = amplitudeScale 2 := by
    have hp : 0 < 2 ^ (c - 1) := Nat.two_pow_pos _
    have h3 : 2 ^ c + 2 ^ (c - 1) = 3 * 2 ^ (c - 1) := by
      rw [hpow.2]
      ring
    have hmod : xNat % 2 ^ (c - 1) = yNat % 2 ^ (c - 1) := by
      dsimp [xNat, yNat]
      rw [h3, Nat.mul_mod_left, hpow.2, Nat.mul_mod_left]
    have hc1 : c - 1 + 1 = c := by omega
    have hdiv : xNat / 2 ^ (c - 1 + 1) = yNat / 2 ^ (c - 1 + 1) := by
      dsimp [xNat, yNat]
      rw [hc1, h3, hpow.2, Nat.mul_div_mul_right 3 2 hp]
      have hpos : 0 < 2 * 2 ^ (c - 1) := Nat.mul_pos (by decide) hp
      rw [Nat.div_self hpos]
    have hsign : bit (c - 1) yNat * bit (c - 1) xNat = 0 := by
      rw [hybit, Nat.zero_mul]
    simp only [hAmp, hmod, hdiv, hsign, pow_zero, mul_one, and_self, ite_true]
  rw [hamp, hphaseX, hphaseY, one_mul] at hentry
  have hscale : amplitudeScale 2 ≠ 0 := by
    unfold amplitudeScale
    change ((2 : ℂ)⁻¹) ^ (1 / 2 : ℂ) ≠ 0
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  exact amp_phase_ne _ hscale hentry

/-- Consecutive spine gates do not commute. -/
theorem spine_not_commute (n j : ℕ) (hn : 1 < n) (hj : j + 1 < 2 * n - 1) :
    gateMatrix n (spineGate n j) * gateMatrix n (spineGate n (j + 1)) ≠
      gateMatrix n (spineGate n (j + 1)) * gateMatrix n (spineGate n j) := by
  unfold spineGate
  by_cases he : j % 2 = 0
  · have ho : (j + 1) % 2 ≠ 0 := by omega
    have hdiv : (j + 1) / 2 = j / 2 := by omega
    simp only [he, ho, hdiv, ite_true, ite_false]
    have hc : 0 < n - 1 - j / 2 := by omega
    have hlt : n - 1 - j / 2 < n := by omega
    have htarget : n - 2 - j / 2 = n - 1 - j / 2 - 1 := by omega
    rw [htarget]
    exact phase_not_commute_control n _ hc hlt
  · have ho : (j + 1) % 2 = 0 := by omega
    have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
    simp only [he, ho, hdiv, ite_false, ite_true]
    have hc : 0 < n - 1 - j / 2 := by omega
    have hlt : n - 1 - j / 2 < n := by omega
    have hCR : n - 2 - j / 2 = n - 1 - j / 2 - 1 := by omega
    have hH : n - 1 - (j / 2 + 1) = n - 1 - j / 2 - 1 := by omega
    rw [hCR, hH]
    exact (phase_not_commute_target n _ hc hlt).symm

/-- A strictly increasing spine uses at least `2 n - 1` layers. -/
theorem spine_depth_lower (n : ℕ) (hn : 0 < n) (layer : ℕ → ℕ)
    (hinc : ∀ j, j + 1 < 2 * n - 1 → layer j < layer (j + 1)) :
    layer 0 + (2 * n - 2) ≤ layer (2 * n - 2) := by
  have hstep : ∀ j, j < 2 * n - 1 → layer 0 + j ≤ layer j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : j < 2 * n - 1 := by omega
      have hprev := ih hlt
      have hup := hinc j (by omega)
      omega
  exact hstep (2 * n - 2) (by omega)

open Complex
open scoped ComplexConjugate

/-- A nonzero scale times `z` is not the scale when `z` is not `1`. -/
theorem scale_ne_mul (a z : ℂ) (ha : a ≠ 0) (hz : z ≠ 1) : a * z ≠ a := by
  intro h
  nth_rw 2 [← mul_one a] at h
  have hzero : a * z - a * 1 = 0 := sub_eq_zero.mpr h
  rw [← mul_sub] at hzero
  exact mul_ne_zero ha (sub_ne_zero.mpr hz) hzero

/-- `N^{-1/2}` is real. -/
theorem amplitudeScale_conj (N : ℕ) : star (amplitudeScale N) = amplitudeScale N := by
  unfold amplitudeScale
  have hpow : (((N : ℝ)⁻¹ ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      ((N : ℂ)⁻¹) ^ (1 / 2 : ℂ) := by
    rw [Complex.ofReal_cpow (inv_nonneg.mpr (Nat.cast_nonneg N))]
    push_cast
    rfl
  rw [← hpow]
  simp [Complex.conj_ofReal]

/-- A Hadamard amplitude is real. -/
theorem hAmp_conj (q x y : ℕ) : star (hAmp q x y) = hAmp q x y := by
  unfold hAmp
  split_ifs with h
  · rw [star_mul, amplitudeScale_conj, star_pow, star_neg, star_one, mul_comm]
  · rw [star_zero]

/-- Swapping the Hadamard indices does not change the amplitude. -/
theorem hAmp_symm (q x y : ℕ) : hAmp q x y = hAmp q y x := by
  unfold hAmp
  by_cases h : x % 2 ^ q = y % 2 ^ q ∧ x / 2 ^ (q + 1) = y / 2 ^ (q + 1)
  · have h' : y % 2 ^ q = x % 2 ^ q ∧ y / 2 ^ (q + 1) = x / 2 ^ (q + 1) :=
      ⟨h.1.symm, h.2.symm⟩
    rw [ite_eq_left h, ite_eq_left h']
    rw [Nat.mul_comm (bit q y) (bit q x)]
  · have h' : ¬ (y % 2 ^ q = x % 2 ^ q ∧ y / 2 ^ (q + 1) = x / 2 ^ (q + 1)) :=
      fun hc => h ⟨hc.1.symm, hc.2.symm⟩
    rw [ite_eq_right h, ite_eq_right h']

/-- The Hadamard matrix is equal to its conjugate transpose. -/
theorem hadamard_self_adjoint (n q : ℕ) :
    (gateMatrix n (QGate.H q)).conjTranspose = gateMatrix n (QGate.H q) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, gateMatrix, gateEntry]
  rw [hAmp_conj, hAmp_symm]

/-- Diagonal entry `exp (I * π * s / 2 ^ q)` when bit `q` is `1`, otherwise `1`. -/
noncomputable def phaseFactor (q : ℕ) (s : ℚ) (x : ℕ) : ℂ :=
  if bit q x = 1 then exp (I * ↑Real.pi * (s : ℂ) / ((2 ^ q : ℕ) : ℂ)) else 1

/-- Diagonal phase matrix carried by `FilterStep.phase`. -/
noncomputable def phaseMatrix (n q : ℕ) (s : ℚ) : Amp n :=
  fun y x => if y = x then phaseFactor q s x.1 else 0

/-- A Hadamard followed by a diagonal phase multiplies the column factor. -/
theorem hadamard_mul_diag (n q : ℕ) (s : ℚ) (y x : Fin (2 ^ n)) :
    (gateMatrix n (QGate.H q) * phaseMatrix n q s) y x =
      hAmp q x.1 y.1 * phaseFactor q s x.1 := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single x ?_ ?_).trans ?_
  · intro z _ hzx
    simp [phaseMatrix, hzx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx
  · simp [gateMatrix, gateEntry, phaseMatrix]

/-- A diagonal phase followed by a Hadamard multiplies the row factor. -/
theorem diag_mul_hadamard (n q : ℕ) (s : ℚ) (y x : Fin (2 ^ n)) :
    (phaseMatrix n q s * gateMatrix n (QGate.H q)) y x =
      phaseFactor q s y.1 * hAmp q x.1 y.1 := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single y ?_ ?_).trans ?_
  · intro z _ hzy
    simp [phaseMatrix, Ne.symm hzy]
  · intro hy
    exact absurd (Finset.mem_univ y) hy
  · simp [gateMatrix, gateEntry, phaseMatrix]

/-- The scheduled shifts are `s_L = (L + 9) / 40`, and `exp (I * π * s_L)` is not `1`. -/
theorem schedule_phase_ne_one (level : ℕ) (h1 : 1 ≤ level) (h6 : level ≤ 6) :
    exp (I * ↑Real.pi * ((shiftNumerator level : ℂ) / 40)) ≠ 1 := by
  intro h
  have hform : I * ↑Real.pi * ((shiftNumerator level : ℂ) / 40) =
      2 * ↑Real.pi * I * (shiftNumerator level : ℂ) / (80 : ℂ) := by ring
  rw [hform] at h
  have hdiv := (exp_two_pi_mul_I_mul_div_eq_one_iff (by decide : (80 : ℕ) ≠ 0)).1 h
  have hpos : 0 < shiftNumerator level := by
    have hk := (shift_in_range level h1 h6).1
    omega
  have hle := Nat.le_of_dvd hpos hdiv
  have hhi := (shift_in_range level h1 h6).2
  omega

/-- The diagonal phase on qubit `0` does not commute with the Hadamard on qubit `0`. -/
theorem diag_not_commute_hadamard (n : ℕ) (hn : 0 < n) (s : ℚ)
    (hs : exp (I * ↑Real.pi * (s : ℂ)) ≠ 1) :
    gateMatrix n (QGate.H 0) * phaseMatrix n 0 s ≠
      phaseMatrix n 0 s * gateMatrix n (QGate.H 0) := by
  let x : Fin (2 ^ n) := ⟨1, Nat.one_lt_pow hn.ne' (by decide : 1 < 2)⟩
  let y : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  intro hcomm
  have hentry := congr_fun (congr_fun hcomm y) x
  rw [hadamard_mul_diag, diag_mul_hadamard] at hentry
  have hamp : hAmp 0 1 0 = amplitudeScale 2 := by
    simp only [hAmp, bit, pow_zero, Nat.mod_one]
    norm_num
  have hfx : phaseFactor 0 s 1 = exp (I * ↑Real.pi * (s : ℂ)) := by
    simp only [phaseFactor, bit, pow_zero, Nat.div_self (by decide : 0 < 1), ite_true,
      Nat.cast_one, div_one]
  have hfy : phaseFactor 0 s 0 = 1 := by
    simp only [phaseFactor, bit, pow_zero, Nat.zero_div, Nat.zero_mod]
    rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
  have hscale : amplitudeScale 2 ≠ 0 := by
    unfold amplitudeScale
    change ((2 : ℂ)⁻¹) ^ (1 / 2 : ℂ) ≠ 0
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  rw [hamp, hfx, hfy, one_mul] at hentry
  exact scale_ne_mul _ _ hscale hs hentry

/-- The forward spine ends at the Hadamard on qubit `0`. -/
theorem spine_bottom (n : ℕ) (hn : 0 < n) : spineGate n (2 * n - 2) = QGate.H 0 := by
  have he : (2 * n - 2) % 2 = 0 := by omega
  simp only [spineGate, he, ite_true]
  have hdiv : (2 * n - 2) / 2 = n - 1 := by omega
  have hsub : n - 1 - (n - 1) = 0 := Nat.sub_self _
  simp only [hdiv, hsub]

/-- Conjugate transpose reverses a failure to commute. -/
theorem conjTranspose_mul_ne {α : Type} [Fintype α] (A B : Matrix α α ℂ)
    (h : A * B ≠ B * A) :
    B.conjTranspose * A.conjTranspose ≠ A.conjTranspose * B.conjTranspose := by
  intro hcomm
  apply h
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose hcomm

/-- Matrices of the narrow chain: forward spine, the qubit-`0` phase, then the adjoint spine. -/
noncomputable def chainMatrix (n j : ℕ) (s : ℚ) : Amp n :=
  if j + 1 < 2 * n then gateMatrix n (spineGate n j)
  else if j + 1 = 2 * n then phaseMatrix n 0 s
  else (gateMatrix n (spineGate n (4 * n - 2 - j))).conjTranspose

/-- Consecutive matrices in the narrow chain do not commute at a scheduled shift. -/
theorem chain_not_commute (n j level : ℕ) (hn : 0 < n) (h1 : 1 ≤ level) (h6 : level ≤ 6)
    (hj : j + 1 < 4 * n - 1) :
    let s : ℚ := (shiftNumerator level : ℚ) / 40
    chainMatrix n j s * chainMatrix n (j + 1) s ≠
      chainMatrix n (j + 1) s * chainMatrix n j s := by
  intro s
  have hs := schedule_phase_ne_one level h1 h6
  have hsc : (shiftNumerator level : ℂ) / 40 = (s : ℂ) := by
    simp only [s]
    push_cast
    rfl
  rw [hsc] at hs
  by_cases hspine : j + 1 < 2 * n - 1
  · have hleft : j + 1 < 2 * n := by omega
    have hright : j + 1 + 1 < 2 * n := by omega
    have hL : chainMatrix n j s = gateMatrix n (spineGate n j) := by
      rw [chainMatrix, ite_eq_left hleft]
    have hR : chainMatrix n (j + 1) s = gateMatrix n (spineGate n (j + 1)) := by
      rw [chainMatrix, ite_eq_left hright]
    rw [hL, hR]
    exact spine_not_commute n j (by omega) hspine
  · by_cases hjoin : j + 1 = 2 * n - 1
    · have hleft : j + 1 < 2 * n := by omega
      have hright : ¬ (j + 1 + 1 < 2 * n) := by omega
      have heq : j + 1 + 1 = 2 * n := by omega
      have hgate : spineGate n j = QGate.H 0 := by
        have hj' : j = 2 * n - 2 := by omega
        simpa [hj'] using spine_bottom n hn
      have hL : chainMatrix n j s = gateMatrix n (QGate.H 0) := by
        rw [chainMatrix, ite_eq_left hleft, hgate]
      have hR : chainMatrix n (j + 1) s = phaseMatrix n 0 s := by
        rw [chainMatrix, ite_eq_right hright, ite_eq_left heq]
      rw [hL, hR]
      exact diag_not_commute_hadamard n hn s hs
    · by_cases hphase : j = 2 * n - 1
      · have hleft : ¬ (j + 1 < 2 * n) := by omega
        have hleftEq : j + 1 = 2 * n := by omega
        have hright : ¬ (j + 1 + 1 < 2 * n) := by omega
        have hrightEq : ¬ (j + 1 + 1 = 2 * n) := by omega
        have hidx : 4 * n - 2 - (j + 1) = 2 * n - 2 := by omega
        have hL : chainMatrix n j s = phaseMatrix n 0 s := by
          rw [chainMatrix, ite_eq_right hleft, ite_eq_left hleftEq]
        have hR : chainMatrix n (j + 1) s =
            (gateMatrix n (spineGate n (2 * n - 2))).conjTranspose := by
          rw [chainMatrix, ite_eq_right hright, ite_eq_right hrightEq, hidx]
        rw [hL, hR, spine_bottom n hn, hadamard_self_adjoint]
        exact (diag_not_commute_hadamard n hn s hs).symm
      · have hleft : ¬ (j + 1 < 2 * n) := by omega
        have hleftEq : ¬ (j + 1 = 2 * n) := by omega
        have hright : ¬ (j + 1 + 1 < 2 * n) := by omega
        have hrightEq : ¬ (j + 1 + 1 = 2 * n) := by omega
        have hL : chainMatrix n j s =
            (gateMatrix n (spineGate n (4 * n - 2 - j))).conjTranspose := by
          rw [chainMatrix, ite_eq_right hleft, ite_eq_right hleftEq]
        have hR : chainMatrix n (j + 1) s =
            (gateMatrix n (spineGate n (4 * n - 2 - (j + 1)))).conjTranspose := by
          rw [chainMatrix, ite_eq_right hright, ite_eq_right hrightEq]
        rw [hL, hR]
        have hi : 4 * n - 2 - (j + 1) + 1 = 4 * n - 2 - j := by omega
        have hlt : 4 * n - 2 - (j + 1) + 1 < 2 * n - 1 := by omega
        have hn' : 1 < n := by omega
        have hpair := spine_not_commute n (4 * n - 2 - (j + 1)) hn' hlt
        rw [hi] at hpair
        exact conjTranspose_mul_ne _ _ hpair

/-- A strictly increasing narrow chain uses at least `4 n - 1` layers. -/
theorem chain_depth_lower (n : ℕ) (hn : 0 < n) (layer : ℕ → ℕ)
    (hinc : ∀ j, j + 1 < 4 * n - 1 → layer j < layer (j + 1)) :
    layer 0 + (4 * n - 2) ≤ layer (4 * n - 2) := by
  have hstep : ∀ j, j < 4 * n - 1 → layer 0 + j ≤ layer j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : j < 4 * n - 1 := by omega
      have hprev := ih hlt
      have hup := hinc j (by omega)
      omega
  exact hstep (4 * n - 2) (by omega)

/-- `prop:compile`: the two leading layers plus the narrow chain have depth at least `4 n + 1`. -/
theorem no_shorter_schedule (n : ℕ) (hn : 0 < n) (layer : ℕ → ℕ) (hstart : 2 ≤ layer 0)
    (hinc : ∀ j, j + 1 < 4 * n - 1 → layer j < layer (j + 1)) :
    logicalDepth n ≤ layer (4 * n - 2) + 1 := by
  have hspan := chain_depth_lower n hn layer hinc
  unfold logicalDepth
  omega

/-- Step `j` of the narrow-filter critical chain for `j < 4 n - 1`. -/
def chainStep (n j : ℕ) (s : ℚ) : FilterStep :=
  if j + 1 < 2 * n then FilterStep.forward (spineGate n j)
  else if j + 1 = 2 * n then FilterStep.phase 0 s
  else FilterStep.adjoint (spineGate n (4 * n - 2 - j))

/-- Unitary matrix of a single narrow-filter step on `n` qubits. -/
noncomputable def stepMatrix (n : ℕ) : FilterStep → Amp n
  | FilterStep.forward g => gateMatrix n g
  | FilterStep.phase q s => phaseMatrix n q s
  | FilterStep.adjoint g => (gateMatrix n g).conjTranspose

theorem stepMatrix_chainStep (n j : ℕ) (s : ℚ) :
    stepMatrix n (chainStep n j s) = chainMatrix n j s := by
  unfold chainStep chainMatrix
  split_ifs <;> rfl

private theorem mem_phasePrefix_iff (n m : ℕ) (g : QGate) :
    g ∈ phasePrefix n m ↔ ∃ j < m, g = QGate.CR n (n - 1 - j) (j + 1) := by
  simp only [phasePrefix, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- Adjacent spine gates occur in forward order inside `qftGates n`. -/
theorem spine_precedes_qftGates (n j : ℕ) (hn : 1 < n) (hj : j + 1 < 2 * n - 1) :
    listPrecedes (qftGates n) (spineGate n j) (spineGate n (j + 1)) := by
  induction n generalizing j with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · omega
    · have hk : 1 ≤ k + 1 := by omega
      have hsplit : qftGates (k + 2) =
          ([QGate.H (k + 1)] ++ phasePrefix (k + 1) (k + 1)) ++ qftGates (k + 1) := rfl
      by_cases hj0 : j = 0
      · subst hj0
        have hs0 : spineGate (k + 2) 0 = QGate.H (k + 1) := by simp [spineGate]
        have hs1 : spineGate (k + 2) 1 = QGate.CR (k + 1) k 1 := by simp [spineGate]
        rw [hs0, hs1, hsplit]
        refine listPrecedes_append_left _ _ _ _ ?_
        exact listPrecedes_append_split [QGate.H (k + 1)] (phasePrefix (k + 1) (k + 1)) _ _
          (by simp) ((mem_phasePrefix_iff (k + 1) (k + 1) _).mpr ⟨0, by omega, by simp⟩)
      · by_cases hj1 : j = 1
        · subst hj1
          have hs1 : spineGate (k + 2) 1 = QGate.CR (k + 1) k 1 := by simp [spineGate]
          have hs2 : spineGate (k + 2) 2 = QGate.H k := by simp [spineGate]
          rw [hs1, hs2, hsplit]
          exact listPrecedes_append_split _ _ _ _
            (List.mem_append_right _
              ((mem_phasePrefix_iff (k + 1) (k + 1) _).mpr ⟨0, by omega, by simp⟩))
            (hadamard_mem k (k + 1) (by omega))
        · have hj2 : 2 ≤ j := by omega
          have hsub : listPrecedes (qftGates (k + 1)) (spineGate (k + 1) (j - 2))
              (spineGate (k + 1) (j - 2 + 1)) :=
            ih (j - 2) (by omega) (by omega)
          have hspine1 : spineGate (k + 2) j = spineGate (k + 1) (j - 2) := by
            unfold spineGate
            have he : j % 2 = (j - 2) % 2 := by omega
            have hd : j / 2 = (j - 2) / 2 + 1 := by omega
            simp only [he, hd]
            split_ifs <;> congr 1 <;> omega
          have hspine2 : spineGate (k + 2) (j + 1) = spineGate (k + 1) (j - 2 + 1) := by
            unfold spineGate
            have he : (j + 1) % 2 = (j - 2 + 1) % 2 := by omega
            have hd : (j + 1) / 2 = (j - 2 + 1) / 2 + 1 := by omega
            simp only [he, hd]
            split_ifs <;> congr 1 <;> omega
          rw [hspine1, hspine2, hsplit]
          exact listPrecedes_append_right _ _ _ _ hsub

theorem chainStep_precedes_narrowFilter (n j : ℕ) (hn : 0 < n) (hj : j + 1 < 4 * n - 1) (s : ℚ) :
    listPrecedes (narrowFilter n s) (chainStep n j s) (chainStep n (j + 1) s) := by
  by_cases hspine : j + 1 < 2 * n - 1
  · have hn1 : 1 < n := by omega
    have h1 : chainStep n j s = FilterStep.forward (spineGate n j) := by
      simp [chainStep, (by omega : j + 1 < 2 * n)]
    have h2 : chainStep n (j + 1) s = FilterStep.forward (spineGate n (j + 1)) := by
      simp [chainStep, (by omega : j + 1 + 1 < 2 * n)]
    rw [h1, h2, narrowFilter]
    refine listPrecedes_append_left _ _ _ _ (listPrecedes_append_left _ _ _ _ ?_)
    exact listPrecedes_map FilterStep.forward (spine_precedes_qftGates n j hn1 hspine)
  · by_cases hjoin : j + 1 = 2 * n - 1
    · have h1 : chainStep n j s = FilterStep.forward (spineGate n j) := by
        simp [chainStep, (by omega : j + 1 < 2 * n)]
      have h2 : chainStep n (j + 1) s = FilterStep.phase 0 s := by
        rw [chainStep, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h1, h2, narrowFilter]
      refine listPrecedes_append_left _ _ _ _ (listPrecedes_append_split _ _ _ _ ?_ ?_)
      · exact List.mem_map.mpr ⟨spineGate n j, spine_mem n j hn (by omega), rfl⟩
      · exact List.mem_map.mpr ⟨0, List.mem_range.mpr hn, rfl⟩
    · by_cases hphase : j = 2 * n - 1
      · have h1 : chainStep n j s = FilterStep.phase 0 s := by
          rw [chainStep, ite_eq_right (by omega), ite_eq_left (by omega)]
        have h2 : chainStep n (j + 1) s =
            FilterStep.adjoint (spineGate n (4 * n - 2 - (j + 1))) := by
          rw [chainStep, ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [h1, h2, narrowFilter]
        refine listPrecedes_append_split _ _ _ _ ?_ ?_
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨0, List.mem_range.mpr hn, rfl⟩)
        · exact List.mem_map.mpr ⟨_, List.mem_reverse.mpr (spine_mem n _ hn (by omega)), rfl⟩
      · have h1 : chainStep n j s = FilterStep.adjoint (spineGate n (4 * n - 2 - j)) := by
          rw [chainStep, ite_eq_right (by omega), ite_eq_right (by omega)]
        have h2 : chainStep n (j + 1) s =
            FilterStep.adjoint (spineGate n (4 * n - 2 - (j + 1))) := by
          rw [chainStep, ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [h1, h2, narrowFilter]
        refine listPrecedes_append_right _ _ _ _ ?_
        have hn1 : 1 < n := by omega
        have hi : 4 * n - 2 - (j + 1) + 1 = 4 * n - 2 - j := by omega
        have hlt : 4 * n - 2 - (j + 1) + 1 < 2 * n - 1 := by omega
        have hfw := spine_precedes_qftGates n (4 * n - 2 - (j + 1)) hn1 hlt
        rw [hi] at hfw
        exact listPrecedes_map FilterStep.adjoint (listPrecedes_reverse hfw)

private theorem phase_comm_phase (n q₁ q₂ : ℕ) (s₁ s₂ : ℚ) :
    phaseMatrix n q₁ s₁ * phaseMatrix n q₂ s₂ = phaseMatrix n q₂ s₂ * phaseMatrix n q₁ s₁ := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
  · simp [phaseMatrix]; split_ifs <;> ring
  · intro z _ hzx; simp [phaseMatrix, hzx]
  · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro z _ hzx; simp [phaseMatrix, hzx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Inside `qftGates n`, any ordered non-commuting pair has strictly increasing `forwardLayer`. -/
theorem qftGates_noncomm_layer_lt {n : ℕ} {g₁ g₂ : QGate}
    (hprec : listPrecedes (qftGates n) g₁ g₂)
    (hnc : gateMatrix n g₁ * gateMatrix n g₂ ≠ gateMatrix n g₂ * gateMatrix n g₁) :
    forwardLayer n g₁ < forwardLayer n g₂ := by
  have ⟨hg₁, hg₂⟩ := listPrecedes_mem hprec
  have hb₁ := qftGates_below n g₁ hg₁
  have hb₂ := qftGates_below n g₂ hg₂
  cases g₁ with
  | H q₁ =>
    cases g₂ with
    | H q₂ =>
      exact False.elim (hnc (hadamard_comm_hadamard n q₁ q₂ hb₁ hb₂))
    | CR c₂ t₂ k₂ =>
      have ht₂ := qftGates_target_lt n _ hg₂
      have hq₁c : q₁ = c₂ := by
        by_contra hne
        by_cases hqt : q₁ = t₂
        · subst hqt
          exact qftGates_no_h_target_before_cr n c₂ q₁ k₂ ht₂ hprec
        · exact hnc (hadamard_comm_cr_of_ne n q₁ c₂ t₂ k₂ hne hqt)
      subst hq₁c
      dsimp only [targetBelow] at ht₂
      simp only [forwardLayer, hadamardLayer, phaseLayer]
      omega
  | CR c₁ t₁ k₁ =>
    cases g₂ with
    | H q₂ =>
      have ht₁ := qftGates_target_lt n _ hg₁
      have hq₂t : q₂ = t₁ := by
        by_contra hne
        by_cases hqc : q₂ = c₁
        · subst hqc
          exact qftGates_no_cr_before_h n q₂ t₁ k₁ hprec
        · exact hnc (hadamard_comm_cr_of_ne n q₂ c₁ t₁ k₁ hqc hne).symm
      subst hq₂t
      dsimp only [targetBelow] at ht₁
      rcases hb₁ with ⟨hc₁, _⟩
      simp only [forwardLayer, hadamardLayer, phaseLayer]
      omega
    | CR c₂ t₂ k₂ =>
      exact False.elim (hnc (cr_comm_cr n c₁ t₁ k₁ c₂ t₂ k₂))

/-- Inside `narrowFilter n s`, any ordered non-commuting pair increases `sandwichLayer`. -/
theorem narrowFilter_noncomm_layer_lt {n : ℕ} (hn : 0 < n) (s : ℚ) {f₁ f₂ : FilterStep}
    (hprec : listPrecedes (narrowFilter n s) f₁ f₂)
    (hnc : stepMatrix n f₁ * stepMatrix n f₂ ≠ stepMatrix n f₂ * stepMatrix n f₁) :
    sandwichLayer n f₁ < sandwichLayer n f₂ := by
  have ⟨hf₁, hf₂⟩ := listPrecedes_mem hprec
  have hlt1 := sandwich_layer_lt n hn s f₁ hf₁
  have hlt2 := sandwich_layer_lt n hn s f₂ hf₂
  cases f₁ with
  | forward g₁ =>
    have hfl₁ := forward_layer_le n hn g₁ (mem_narrowFilter_forward hf₁)
    cases f₂ with
    | forward g₂ =>
      have hnotA : FilterStep.forward g₂ ∉ ((qftGates n).reverse.map FilterStep.adjoint) := by simp
      have hl1 := listPrecedes_append_left_of_not_right hnotA hprec
      have hnotP : FilterStep.forward g₂ ∉
          (List.range n).map (fun q => FilterStep.phase q s) := by simp
      have hl2 := listPrecedes_append_left_of_not_right hnotP hl1
      have hqg : listPrecedes (qftGates n) g₁ g₂ :=
        (listPrecedes_map_iff FilterStep.forward (fun _ _ h => by cases h; rfl)).mp hl2
      exact qftGates_noncomm_layer_lt hqg hnc
    | phase _ _ => simp only [sandwichLayer]; omega
    | adjoint g₂ =>
      have hfl₂ := forward_layer_le n hn g₂ (mem_narrowFilter_adjoint hf₂)
      simp only [sandwichLayer]; omega
  | phase q₁ s₁ =>
    cases f₂ with
    | forward g₂ =>
      have hnotA : FilterStep.forward g₂ ∉ ((qftGates n).reverse.map FilterStep.adjoint) := by simp
      have hl1 := listPrecedes_append_left_of_not_right hnotA hprec
      have hnotP : FilterStep.phase q₁ s₁ ∉ (qftGates n).map FilterStep.forward := by simp
      have hl2 := listPrecedes_append_right_of_not_left hnotP hl1
      have hm := (listPrecedes_mem hl2).2
      simp at hm
    | phase q₂ s₂ => exact False.elim (hnc (phase_comm_phase n q₁ q₂ s₁ s₂))
    | adjoint g₂ =>
      have hfl₂ := forward_layer_le n hn g₂ (mem_narrowFilter_adjoint hf₂)
      simp only [sandwichLayer]; omega
  | adjoint g₁ =>
    have hfl₁ := forward_layer_le n hn g₁ (mem_narrowFilter_adjoint hf₁)
    cases f₂ with
    | forward g₂ =>
      have hnot : FilterStep.adjoint g₁ ∉
          (qftGates n).map FilterStep.forward ++
            (List.range n).map (fun q => FilterStep.phase q s) := by simp
      have hm := (listPrecedes_mem (listPrecedes_append_right_of_not_left hnot hprec)).2
      simp at hm
    | phase _ _ =>
      have hnot : FilterStep.adjoint g₁ ∉
          (qftGates n).map FilterStep.forward ++
            (List.range n).map (fun q => FilterStep.phase q s) := by simp
      have hm := (listPrecedes_mem (listPrecedes_append_right_of_not_left hnot hprec)).2
      simp at hm
    | adjoint g₂ =>
      have hfl₂ := forward_layer_le n hn g₂ (mem_narrowFilter_adjoint hf₂)
      have hnot : FilterStep.adjoint g₁ ∉
          (qftGates n).map FilterStep.forward ++
            (List.range n).map (fun q => FilterStep.phase q s) := by simp
      have hl1 := listPrecedes_append_right_of_not_left hnot hprec
      have hrev : listPrecedes (qftGates n).reverse g₁ g₂ :=
        (listPrecedes_map_iff FilterStep.adjoint (fun _ _ h => by cases h; rfl)).mp hl1
      have hqg := listPrecedes_reverse_iff.mp hrev
      have hnc' : gateMatrix n g₂ * gateMatrix n g₁ ≠ gateMatrix n g₁ * gateMatrix n g₂ := by
        intro hcomm
        apply hnc
        simpa [stepMatrix, ← Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hcomm
      have hflt := qftGates_noncomm_layer_lt hqg hnc'
      simp only [sandwichLayer]; omega

/-- A gate in the complete state-preparation circuit across wide and narrow registers. -/
inductive FullGate
  /-- Hadamard on wide qubit `q`. -/
  | wideH (q : ℕ)
  /-- Controlled-NOT from wide qubit `c` onto narrow qubit `t`. -/
  | cnot (c t : ℕ)
  /-- Filter gate on narrow qubits. -/
  | narrow (step : FilterStep)

/-- Qubits touched by one `FullGate`, tagged left (wide) and right (narrow). -/
def fullGateQubits : FullGate → Finset (ℕ ⊕ ℕ)
  | FullGate.wideH q => {Sum.inl q}
  | FullGate.cnot c t => {Sum.inl c, Sum.inr t}
  | FullGate.narrow (FilterStep.forward g) => (gateQubits g).image Sum.inr
  | FullGate.narrow (FilterStep.phase q _) => {Sum.inr q}
  | FullGate.narrow (FilterStep.adjoint g) => (gateQubits g).image Sum.inr

/-- Complete state-preparation gate sequence: wide Hadamards, high CNOTs, and narrow filter. -/
def fullCircuit (nmax nmin : ℕ) (s : ℚ) : List FullGate :=
  ((List.range nmax).map FullGate.wideH ++
    (List.range nmin).map (fun q => FullGate.cnot (nmax - nmin + q) q)) ++
    (narrowFilter nmin s).map FullGate.narrow

/-- The complete circuit has exact logical gate count `n_max + n_min² + 3 n_min`. -/
theorem fullCircuit_length (nmax nmin : ℕ) (s : ℚ) :
    (fullCircuit nmax nmin s).length = gateCount nmax nmin := by
  simp only [fullCircuit, List.length_append, List.length_map, List.length_range,
    narrowFilter_length, gateCount]
  ring

/-- Two-qubit Hadamard on the wide wire tensored with identity on the narrow wire. -/
noncomputable def twoQWideH : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | (w', r'), (w, r) => if r' = r then (if w' = 1 ∧ w = 1 then -amplitudeScale 2 else
      amplitudeScale 2) else 0

/-- Two-qubit CNOT from the wide control wire onto the narrow target wire. -/
noncomputable def twoQCnot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | (w', r'), (w, r) => if w' = w ∧ r' = w + r then 1 else 0

/-- Two-qubit identity on the wide wire tensored with Hadamard on the narrow wire. -/
noncomputable def twoQNarrowH : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | (w', r'), (w, r) => if w' = w then (if r' = 1 ∧ r = 1 then -amplitudeScale 2 else
      amplitudeScale 2) else 0

/-- The wide Hadamard and coupling CNOT do not commute on their shared control wire. -/
theorem wideH_cnot_not_commute : twoQWideH * twoQCnot ≠ twoQCnot * twoQWideH := by
  intro hcomm
  have hentry := congr_fun (congr_fun hcomm ((1 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (0 : Fin 2))
  have h1 : (twoQWideH * twoQCnot) ((1 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) =
      amplitudeScale 2 := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, twoQWideH, twoQCnot]
  have h2 : (twoQCnot * twoQWideH) ((1 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) = 0 := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, twoQWideH, twoQCnot]
  rw [h1, h2] at hentry
  have hscale : amplitudeScale 2 ≠ 0 := by
    unfold amplitudeScale
    change ((2 : ℂ)⁻¹) ^ (1 / 2 : ℂ) ≠ 0
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  exact hscale hentry

/-- The coupling CNOT and leading narrow Hadamard do not commute on their shared target wire. -/
theorem cnot_narrowH_not_commute : twoQCnot * twoQNarrowH ≠ twoQNarrowH * twoQCnot := by
  intro hcomm
  have hentry := congr_fun (congr_fun hcomm ((1 : Fin 2), (1 : Fin 2))) ((1 : Fin 2), (0 : Fin 2))
  have h1 : (twoQCnot * twoQNarrowH) ((1 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) =
      amplitudeScale 2 := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, twoQCnot, twoQNarrowH]
  have h3 : (twoQNarrowH * twoQCnot) ((1 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) =
      -amplitudeScale 2 := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, twoQCnot, twoQNarrowH]
  rw [h1, h3] at hentry
  have hscale : amplitudeScale 2 ≠ 0 := by
    unfold amplitudeScale
    change ((2 : ℂ)⁻¹) ^ (1 / 2 : ℂ) ≠ 0
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have h2 : (2 : ℂ) * amplitudeScale 2 = 0 := by
    calc
      (2 : ℂ) * amplitudeScale 2 = amplitudeScale 2 - (-amplitudeScale 2) := by ring
      _ = 0 := sub_eq_zero.mpr hentry
  rcases mul_eq_zero.mp h2 with hz | hsz
  · norm_num at hz
  · exact hscale hsz

/-- Pairs of gates in `fullCircuit nmax nmin _s` that fail to commute. -/
def fullNonCommutes (nmax nmin : ℕ) (_s : ℚ) (g₁ g₂ : FullGate) : Prop :=
  (g₁ = FullGate.wideH (nmax - 1) ∧ g₂ = FullGate.cnot (nmax - 1) (nmin - 1)) ∨
    (g₁ = FullGate.cnot (nmax - 1) (nmin - 1) ∧
      g₂ = FullGate.narrow (FilterStep.forward (QGate.H (nmin - 1)))) ∨
    (∃ f₁ f₂, g₁ = FullGate.narrow f₁ ∧ g₂ = FullGate.narrow f₂ ∧
      stepMatrix nmin f₁ * stepMatrix nmin f₂ ≠ stepMatrix nmin f₂ * stepMatrix nmin f₁)

/-- A valid layered schedule of `fullCircuit nmax nmin s_level`. -/
structure LegalSchedule (nmax nmin level : ℕ) where
  /-- Total number of parallel layers. -/
  depth : ℕ
  /-- Layer assigned to each gate. -/
  layer : FullGate → ℕ
  /-- Every gate in the circuit lies strictly below `depth`. -/
  lt_depth : ∀ g ∈ fullCircuit nmax nmin ((shiftNumerator level : ℚ) / 40), layer g < depth
  /-- Distinct gates in the same layer act on disjoint qubits. -/
  disjoint_same_layer :
    ∀ g₁ ∈ fullCircuit nmax nmin ((shiftNumerator level : ℚ) / 40),
      ∀ g₂ ∈ fullCircuit nmax nmin ((shiftNumerator level : ℚ) / 40),
        g₁ ≠ g₂ → layer g₁ = layer g₂ → Disjoint (fullGateQubits g₁) (fullGateQubits g₂)
  /-- Non-commuting pairs preserve circuit order across layers. -/
  order_noncomm :
    ∀ g₁ g₂, listPrecedes (fullCircuit nmax nmin ((shiftNumerator level : ℚ) / 40)) g₁ g₂ →
      fullNonCommutes nmax nmin ((shiftNumerator level : ℚ) / 40) g₁ g₂ →
        layer g₁ < layer g₂

private theorem wideH_inj : Function.Injective FullGate.wideH := by
  intro a b h; cases h; rfl

private theorem narrow_inj : Function.Injective FullGate.narrow := by
  intro a b h; cases h; rfl

/-- Canonical layer assignment achieving exact depth `logicalDepth nmin = 4 * nmin + 1`. -/
def canonicalSchedule (nmax nmin level : ℕ) (_hle : nmin ≤ nmax) (hn : 0 < nmin) :
    LegalSchedule nmax nmin level where
  depth := logicalDepth nmin
  layer g := match g with
    | FullGate.wideH _ => 0
    | FullGate.cnot _ _ => 1
    | FullGate.narrow step => 2 + sandwichLayer nmin step
  lt_depth g hg := by
    cases g with
    | wideH q => simp [logicalDepth]
    | cnot c t => simp [logicalDepth]; omega
    | narrow step =>
      have hs : step ∈ narrowFilter nmin ((shiftNumerator level : ℚ) / 40) := by
        simp only [fullCircuit, List.mem_append, List.mem_map] at hg
        rcases hg with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨a, ha, h⟩
        · cases h
        · cases h
        · cases h; exact ha
      have hlt := sandwich_layer_lt nmin hn ((shiftNumerator level : ℚ) / 40) step hs
      dsimp only
      unfold logicalDepth
      omega
  disjoint_same_layer g₁ hg₁ g₂ hg₂ hne hl := by
    cases g₁ with
    | wideH q₁ =>
      cases g₂ with
      | wideH q₂ =>
        have hq : q₁ ≠ q₂ := fun h => hne (by subst h; rfl)
        simp [fullGateQubits, hq]
      | cnot _ _ => dsimp only at hl; simp at hl
      | narrow _ => dsimp only at hl; omega
    | cnot c₁ t₁ =>
      cases g₂ with
      | wideH _ => simp at hl
      | cnot c₂ t₂ =>
        have hmem (c t : ℕ) (hm : FullGate.cnot c t ∈
            fullCircuit nmax nmin ((shiftNumerator level : ℚ) / 40)) :
            c = nmax - nmin + t := by
          simp only [fullCircuit, List.mem_append, List.mem_map] at hm
          rcases hm with (⟨_, _, h⟩ | ⟨q, _, h⟩) | ⟨_, _, h⟩
          · cases h
          · cases h; rfl
          · cases h
        have h1 := hmem c₁ t₁ hg₁
        have h2 := hmem c₂ t₂ hg₂
        have ht : t₁ ≠ t₂ := fun h => hne (by subst h; rw [h1, h2])
        have hc : c₁ ≠ c₂ := fun h => ht (by omega)
        simp [fullGateQubits, Finset.disjoint_left, hc, ht]
      | narrow _ => dsimp only at hl; omega
    | narrow s₁ =>
      cases g₂ with
      | wideH _ => simp at hl
      | cnot _ _ => dsimp only at hl; omega
      | narrow s₂ =>
        have hsmem (s : FilterStep) (hm : FullGate.narrow s ∈
            fullCircuit nmax nmin ((shiftNumerator level : ℚ) / 40)) :
            s ∈ narrowFilter nmin ((shiftNumerator level : ℚ) / 40) := by
          simp only [fullCircuit, List.mem_append, List.mem_map] at hm
          rcases hm with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨a, ha, h⟩
          · cases h
          · cases h
          · cases h; exact ha
        have hs₁ := hsmem s₁ hg₁
        have hs₂ := hsmem s₂ hg₂
        have hseq : sandwichLayer nmin s₁ = sandwichLayer nmin s₂ := by
          simpa using hl
        cases s₁ with
        | forward a =>
          have ha := mem_narrowFilter_forward hs₁
          have hla := forward_layer_le nmin hn a ha
          cases s₂ with
          | forward b =>
            have hb := mem_narrowFilter_forward hs₂
            have hdis := forward_layer_disjoint nmin a b ha hb (fun h => hne (by subst h; rfl))
              (by simpa [sandwichLayer] using hseq)
            rw [fullGateQubits, fullGateQubits, Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_image] at hx1 hx2
            rcases hx1 with ⟨u, hu, rfl⟩
            rcases hx2 with ⟨v, hv, hEq⟩
            cases hEq
            exact Finset.disjoint_left.mp hdis hu hv
          | phase _ _ => simp [sandwichLayer] at hseq; omega
          | adjoint b =>
            have hlb := forward_layer_le nmin hn b (mem_narrowFilter_adjoint hs₂)
            simp [sandwichLayer] at hseq; omega
        | phase q₁ sh₁ =>
          cases s₂ with
          | forward b =>
            have hlb := forward_layer_le nmin hn b (mem_narrowFilter_forward hs₂)
            simp [sandwichLayer] at hseq; omega
          | phase q₂ sh₂ =>
            have he1 := (mem_narrowFilter_phase hs₁).2
            have he2 := (mem_narrowFilter_phase hs₂).2
            have hq : q₁ ≠ q₂ := fun heq => hne (by subst heq; subst he1; subst he2; rfl)
            simp [fullGateQubits, hq]
          | adjoint b =>
            have hlb := forward_layer_le nmin hn b (mem_narrowFilter_adjoint hs₂)
            simp [sandwichLayer] at hseq; omega
        | adjoint a =>
          have ha := mem_narrowFilter_adjoint hs₁
          have hla := forward_layer_le nmin hn a ha
          cases s₂ with
          | forward b =>
            have hlb := forward_layer_le nmin hn b (mem_narrowFilter_forward hs₂)
            simp [sandwichLayer] at hseq; omega
          | phase _ _ => simp [sandwichLayer] at hseq; omega
          | adjoint b =>
            have hb := mem_narrowFilter_adjoint hs₂
            have hlb := forward_layer_le nmin hn b hb
            have hfl : forwardLayer nmin a = forwardLayer nmin b := by
              simp [sandwichLayer] at hseq; omega
            have hdis := forward_layer_disjoint nmin a b ha hb (fun h => hne (by subst h; rfl)) hfl
            rw [fullGateQubits, fullGateQubits, Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_image] at hx1 hx2
            rcases hx1 with ⟨u, hu, rfl⟩
            rcases hx2 with ⟨v, hv, hEq⟩
            cases hEq
            exact Finset.disjoint_left.mp hdis hu hv
  order_noncomm g₁ g₂ hprec hnc := by
    rcases hnc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨f₁, f₂, rfl, rfl, hnc'⟩
    · simp
    · simp [sandwichLayer, forwardLayer, hadamardLayer]
    · have hnot : ∀ f, FullGate.narrow f ∉
          ((List.range nmax).map FullGate.wideH ++
            (List.range nmin).map (fun q => FullGate.cnot (nmax - nmin + q) q)) := by
        intro f hm
        simp only [List.mem_append, List.mem_map] at hm
        rcases hm with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      have hnr := listPrecedes_append_right_of_not_left (hnot f₁) hprec
      have hnf := (listPrecedes_map_iff FullGate.narrow narrow_inj).mp hnr
      have hlt := narrowFilter_noncomm_layer_lt hn ((shiftNumerator level : ℚ) / 40) hnf hnc'
      simpa using hlt

private theorem chainStep_mem (n j : ℕ) (hn : 0 < n) (_hj : j < 4 * n - 1) (s : ℚ) :
    chainStep n j s ∈ narrowFilter n s := by
  unfold chainStep
  by_cases h1 : j + 1 < 2 * n
  · rw [ite_eq_left h1]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_, spine_mem n j hn (by omega), rfl⟩))
  · rw [ite_eq_right h1]
    by_cases h2 : j + 1 = 2 * n
    · rw [ite_eq_left h2]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨0, List.mem_range.mpr hn, rfl⟩))
    · rw [ite_eq_right h2]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,
        List.mem_reverse.mpr (spine_mem n _ hn (by omega)), rfl⟩)

/-- `prop:compile`: no legal schedule of `fullCircuit` achieves depth below `4 n_min + 1`. -/
theorem legalSchedule_depth_ge {nmax nmin level : ℕ} (hle : nmin ≤ nmax) (hn : 0 < nmin)
    (h1 : 1 ≤ level) (h6 : level ≤ 6) (S : LegalSchedule nmax nmin level) :
    logicalDepth nmin ≤ S.depth := by
  let s : ℚ := (shiftNumerator level : ℚ) / 40
  let wGate := FullGate.wideH (nmax - 1)
  let cGate := FullGate.cnot (nmax - 1) (nmin - 1)
  have hwMem : wGate ∈ (List.range nmax).map FullGate.wideH :=
    List.mem_map.mpr ⟨nmax - 1, List.mem_range.mpr (by omega), rfl⟩
  have hcMem : cGate ∈ (List.range nmin).map (fun q => FullGate.cnot (nmax - nmin + q) q) := by
    refine List.mem_map.mpr ⟨nmin - 1, List.mem_range.mpr (by omega), ?_⟩
    congr 1; omega
  have hwcPrec : listPrecedes (fullCircuit nmax nmin s) wGate cGate := by
    rw [fullCircuit]
    exact listPrecedes_append_left _ _ _ _ (listPrecedes_append_split _ _ _ _ hwMem hcMem)
  have h0_lt_1 : S.layer wGate < S.layer cGate :=
    S.order_noncomm wGate cGate hwcPrec (Or.inl ⟨rfl, rfl⟩)
  have hcStep0 : chainStep nmin 0 s = FilterStep.forward (QGate.H (nmin - 1)) := by
    simp [chainStep, spineGate, (by omega : 0 + 1 < 2 * nmin)]
  have hcnPrec : listPrecedes (fullCircuit nmax nmin s) cGate
      (FullGate.narrow (chainStep nmin 0 s)) := by
    rw [fullCircuit]
    refine listPrecedes_append_split _ _ _ _ (List.mem_append_right _ hcMem) ?_
    exact List.mem_map.mpr ⟨_, chainStep_mem nmin 0 hn (by omega) s, rfl⟩
  have h1_lt_2 : S.layer cGate < S.layer (FullGate.narrow (chainStep nmin 0 s)) := by
    refine S.order_noncomm cGate (FullGate.narrow (chainStep nmin 0 s)) hcnPrec ?_
    exact Or.inr (Or.inl ⟨rfl, by rw [hcStep0]⟩)
  have hstart : 2 ≤ S.layer (FullGate.narrow (chainStep nmin 0 s)) := by omega
  have hinc : ∀ j, j + 1 < 4 * nmin - 1 →
      S.layer (FullGate.narrow (chainStep nmin j s)) <
        S.layer (FullGate.narrow (chainStep nmin (j + 1) s)) := by
    intro j hj
    have hp : listPrecedes (fullCircuit nmax nmin s) (FullGate.narrow (chainStep nmin j s))
        (FullGate.narrow (chainStep nmin (j + 1) s)) := by
      rw [fullCircuit]
      exact listPrecedes_append_right _ _ _ _
        (listPrecedes_map FullGate.narrow (chainStep_precedes_narrowFilter nmin j hn hj s))
    have hnc : stepMatrix nmin (chainStep nmin j s) *
        stepMatrix nmin (chainStep nmin (j + 1) s) ≠
        stepMatrix nmin (chainStep nmin (j + 1) s) *
          stepMatrix nmin (chainStep nmin j s) := by
      rw [stepMatrix_chainStep, stepMatrix_chainStep]
      exact chain_not_commute nmin j level hn h1 h6 hj
    exact S.order_noncomm _ _ hp (Or.inr (Or.inr ⟨_, _, rfl, rfl, hnc⟩))
  have hlastMem : FullGate.narrow (chainStep nmin (4 * nmin - 2) s) ∈ fullCircuit nmax nmin s := by
    rw [fullCircuit]
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨_, chainStep_mem nmin (4 * nmin - 2) hn (by omega) s, rfl⟩)
  have hlastLt : S.layer (FullGate.narrow (chainStep nmin (4 * nmin - 2) s)) < S.depth :=
    S.lt_depth _ hlastMem
  have hbot := no_shorter_schedule nmin hn
    (fun j => S.layer (FullGate.narrow (chainStep nmin j s))) hstart hinc
  omega

/-- Combined `prop:compile` summary over every admissible `(nmax, nmin, level)`. -/
theorem prop_compile_circuit {nmax nmin level : ℕ} (hmax : nmax ≤ 10) (hmin : nmin ≤ 7)
    (hle : nmin ≤ nmax) (hn : 0 < nmin) (hsum : nmax + nmin ≤ 16)
    (h1 : 1 ≤ level) (h6 : level ≤ 6) :
    (fullCircuit nmax nmin ((shiftNumerator level : ℚ) / 40)).length = gateCount nmax nmin ∧
      gateCount nmax nmin ≤ 79 ∧
      (canonicalSchedule nmax nmin level hle hn).depth = logicalDepth nmin ∧
      logicalDepth nmin ≤ 29 ∧
      (∀ S : LegalSchedule nmax nmin level, logicalDepth nmin ≤ S.depth) :=
  ⟨fullCircuit_length nmax nmin _,
   (prop_compile nmax nmin hmax hmin hle hsum).1,
   rfl,
   (prop_compile nmax nmin hmax hmin hle hsum).2,
   fun S => legalSchedule_depth_ge hle hn h1 h6 S⟩

end

end BotgeLean
