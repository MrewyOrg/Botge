/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Circuit
public import BotgeLean.Compile
public import Mathlib.Data.Finset.Basic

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
preserves the product. The paper's lower bound then continues through the diagonal phase
on qubit `0` and the adjoint spine. That phase is not a `QGate`, so the full claim that
nothing shorter than `4 n + 1` exists is not a theorem in this file.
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
  | FilterStep.phase _ => 2 * n - 1
  | FilterStep.adjoint g => 4 * n - 2 - forwardLayer n g

/-- The diagonal phase sits one layer after the last forward Hadamard. -/
theorem phase_after_forward (n : ℕ) (hn : 0 < n) :
    sandwichLayer n (FilterStep.phase 0) = forwardLayer n (QGate.H 0) + 1 := by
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
theorem sandwich_layer_lt (n : ℕ) (hn : 0 < n) (s : FilterStep) (hs : s ∈ narrowFilter n) :
    sandwichLayer n s < 4 * n - 1 := by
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
theorem adjoint_top_mem (n : ℕ) (hn : 0 < n) :
    FilterStep.adjoint (QGate.H (n - 1)) ∈ narrowFilter n := by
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

end

end BotgeLean
