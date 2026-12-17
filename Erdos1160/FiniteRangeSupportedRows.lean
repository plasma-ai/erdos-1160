module

public import Erdos1160.FiniteRangeCertifiedRows
public import Erdos1160.Order17408Count
public import Erdos1160.Order18432CoreCount
public import Erdos1160.Order20480SharpCount
public import Erdos1160.Order22528Count
public import Erdos1160.Order28672Count
public import Erdos1160.Order31744Count
import all Erdos1160.FiniteRangeTransferSieve

/-! # The weighted dyadic budget on its remaining support -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

/-- An upper-half row occurs once, with an extra occurrence for even orders and for the carry. -/
def dyadicRowWeight (b n : ℕ) : ℕ :=
  1 + (if Even n then 1 else 0) + (if n = 3 * 2 ^ b then 1 else 0)

theorem weightedDyadicHalf_eq_sum_on_support {b : ℕ} {f : ℕ → ℕ} {s : Finset ℕ}
    (hs : ∀ n ∈ dyadicOpenHalf b, n ∉ s → f n = 0) :
    weightedDyadicHalf b f = ∑ n ∈ dyadicOpenHalf b ∩ s, dyadicRowWeight b n * f n := by
  have hlo : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
  have hhi : 2 ^ (b + 2) = 2 ^ b * 4 := by rw [pow_add]; rfl
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hcarry : 3 * 2 ^ b ∈ dyadicOpenHalf b := by
    apply mem_Ico.mpr
    constructor <;> omega
  have hfull : (∑ n ∈ dyadicOpenHalf b, dyadicRowWeight b n * f n) = weightedDyadicHalf b f := by
    simp only [dyadicRowWeight, Nat.add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib]
    rw [← sum_filter, sum_ite_eq', ite_eq_left hcarry]
    rfl
  rw [← hfull]
  exact (sum_subset inter_subset_left (fun n hn he => by
    rw [hs n hn (fun hm => he (mem_inter.mpr ⟨hn, hm⟩)), mul_zero])).symm

private theorem lookup_uniform_bounds (orders : List ℕ) (cap n : ℕ) :
    (orders.map fun a => (a, cap)).lookup n = if n ∈ orders then some cap else none := by
  induction orders with
  | nil => simp
  | cons a orders ih =>
    by_cases h : n = a
    · subst a
      simp
    · simp [List.lookup, ih, h, beq_eq_false_iff_ne.mpr h]

/-- A checked order that fits the uniform cap can be removed from any certified residual support. -/
theorem cumulative_fifteen_lt_of_remaining_supported_rows
    {s : Finset ℕ} {paid : List ℕ}
    (hpaid : ∀ n ∈ paid, g n ≤ 2 ^ 138)
    (hs : ∀ n ∈ dyadicOpenHalf 13, n ∉ s → remainder 15 (2 ^ 138) n = 0)
    (hbudget : (∑ n ∈ dyadicOpenHalf 13 ∩ (s \ paid.toFinset),
        dyadicRowWeight 13 n * remainder 15 (2 ^ 138) n) ≤
      142530366221502029519740485956760301250701675113) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  let cap := 2 ^ 138
  let rows := paid.map fun n => (n, cap)
  have hrow (n : ℕ) :
      remainderAfterRows rows 15 cap n = if n ∈ paid then 0 else remainder 15 cap n := by
    unfold remainderAfterRows
    rw [lookup_uniform_bounds]
    by_cases h : n ∈ paid <;> simp [h]
  have hzero (n : ℕ) (hn : n ∈ dyadicOpenHalf 13) (hnot : n ∉ s \ paid.toFinset) :
      remainderAfterRows rows 15 cap n = 0 := by
    rw [hrow]
    by_cases h : n ∈ paid
    · simp [h]
    · exact (ite_eq_right h).trans (hs n hn (fun he => hnot (mem_sdiff.mpr ⟨he, by simpa using h⟩)))
  apply cumulative_fifteen_lt_of_certified_rows (rows := rows)
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
    exact hpaid n hn
  rw [weightedDyadicHalf_eq_sum_on_support hzero]
  refine (le_of_eq (sum_congr rfl ?_)).trans hbudget
  intro n hn
  rw [hrow, ite_eq_right (by simpa using (mem_sdiff.mp (mem_inter.mp hn).2).2)]

/-- The verified exponent-fifteen rows that fit the uniform cap. -/
def certifiedFifteenOrders : List ℕ := [17408, 18432, 20480, 22528, 28672, 31744]

private theorem certifiedFifteenOrders_le_cap (n : ℕ) (hn : n ∈ certifiedFifteenOrders) :
    g n ≤ 2 ^ 138 := by
  simp only [certifiedFifteenOrders, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact order17408_count_le_two_pow_138
  · exact Order18432.order18432_count_le.trans (by decide)
  · exact order20480_le_two_pow_138
  · exact order22528_count_le_two_pow_138
  · exact order28672_count_le_two_pow_138
  · exact order31744_count_le_two_pow_138

theorem cumulative_fifteen_lt_of_reduced_support {s : Finset ℕ}
    (hs : ∀ n ∈ dyadicOpenHalf 13, n ∉ s → remainder 15 (2 ^ 138) n = 0)
    (hbudget : (∑ n ∈ dyadicOpenHalf 13 ∩ (s \ certifiedFifteenOrders.toFinset),
        dyadicRowWeight 13 n * remainder 15 (2 ^ 138) n) ≤
      142530366221502029519740485956760301250701675113) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  exact cumulative_fifteen_lt_of_remaining_supported_rows certifiedFifteenOrders_le_cap hs hbudget

private theorem ternary_fifteen_le_cap {n t : ℕ} (hn : n ∈ dyadicOpenHalf 13)
    (ht : ternaryBound n = some t) : t ≤ 2 ^ 138 := by
  by_cases h : n = 19683
  · have he : 2 ^ 135 = t := by simpa [ternaryBound, h] using ht
    rw [← he]
    decide +kernel
  have hu : n < 32768 := (mem_Ico.mp hn).2
  have h10 : n ≠ 59049 := by omega
  have h11 : n ≠ 177147 := by omega
  simp [ternaryBound, h, h10, h11] at ht

private theorem remainder_fifteen_le_class_terms {n : ℕ} (hn : n ∈ dyadicOpenHalf 13) :
    remainder 15 (2 ^ 138) n ≤
      (if 2 ^ 138 < solvableCost 15 n then gWith (fun G => Group.IsSolvable G) n else 0) +
      (if SeedFourteen.remainingNonsolvable n then gWith (fun G => ¬ Group.IsSolvable G) n else 0) := by
  cases ht : ternaryBound n with
  | some t =>
    simp only [remainder, ht, Nat.sub_eq_zero_of_le (ternary_fifteen_le_cap hn ht), Nat.zero_le]
  | none =>
    simp only [remainder, ht]
    split
    · exact Nat.zero_le _
    · exact le_rfl

/-- Separate the remaining exponent-fifteen budget into its solvable and nonsolvable parts. -/
theorem cumulative_fifteen_lt_of_supported_class_subtotals {s : Finset ℕ}
    (hs : ∀ n ∈ dyadicOpenHalf 13, n ∉ s → remainder 15 (2 ^ 138) n = 0)
    (hbudget :
      let t := dyadicOpenHalf 13 ∩ (s \ certifiedFifteenOrders.toFinset)
      (∑ n ∈ t.filter (fun n => 2 ^ 138 < solvableCost 15 n),
        dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ t.filter SeedFourteen.remainingNonsolvable,
        dyadicRowWeight 13 n * gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      142530366221502029519740485956760301250701675113) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  apply cumulative_fifteen_lt_of_reduced_support hs
  let t := dyadicOpenHalf 13 ∩ (s \ certifiedFifteenOrders.toFinset)
  have hd (n : ℕ) (hn : n ∈ t) : n ∈ dyadicOpenHalf 13 := (mem_inter.mp hn).1
  refine (sum_le_sum (s := t) (fun n hn =>
    Nat.mul_le_mul_left _ (remainder_fifteen_le_class_terms (hd n hn)))).trans ?_
  simpa only [t, Nat.mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_filter] using hbudget

/-- A full-order bound for the carry pays its excess once for each of its three occurrences. -/
theorem cumulative_fifteen_lt_of_carry_and_class_subtotals {s : Finset ℕ} {c : ℕ}
    (hc : g 24576 ≤ c)
    (hs : ∀ n ∈ dyadicOpenHalf 13, n ∉ s → remainder 15 (2 ^ 138) n = 0)
    (hbudget :
      let t := dyadicOpenHalf 13 ∩ (s \ insert 24576 certifiedFifteenOrders.toFinset)
      3 * (c - 2 ^ 138) +
      (∑ n ∈ t.filter (fun n => 2 ^ 138 < solvableCost 15 n),
        dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ t.filter SeedFourteen.remainingNonsolvable,
        dyadicRowWeight 13 n * gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      142530366221502029519740485956760301250701675113) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  let cap := 2 ^ 138
  let paid := certifiedFifteenOrders
  let rows := (24576, c) :: paid.map (fun n => (n, cap))
  let t := dyadicOpenHalf 13 ∩ (s \ insert 24576 paid.toFinset)
  let f := remainderAfterRows rows 15 cap
  have hcarry : 24576 ∈ dyadicOpenHalf 13 := by decide +kernel
  have ht : 24576 ∉ t := by simp [t]
  have hrow {n : ℕ} (hn : n ≠ 24576) : f n = if n ∈ paid then 0 else remainder 15 cap n := by
    dsimp only [f, rows]
    unfold remainderAfterRows
    rw [List.lookup]
    simp only [beq_eq_false_iff_ne.mpr hn, lookup_uniform_bounds]
    by_cases h : n ∈ paid <;> simp [h]
  have hrowCarry : f 24576 = c - cap := by
    dsimp only [f, rows]
    unfold remainderAfterRows
    rw [List.lookup]
    rfl
  have hzero (n : ℕ) (hn : n ∈ dyadicOpenHalf 13) (hnot : n ∉ insert 24576 t) : f n = 0 := by
    have hne : n ≠ 24576 := fun he => hnot (he ▸ mem_insert_self ..)
    rw [hrow hne]
    by_cases hp : n ∈ paid
    · simp [hp]
    rw [ite_eq_right hp]
    apply hs n hn
    intro hmem
    exact hnot (mem_insert_of_mem (mem_inter.mpr ⟨hn, mem_sdiff.mpr ⟨hmem, by simp [hne, hp]⟩⟩))
  have hsupport : dyadicOpenHalf 13 ∩ insert 24576 t = insert 24576 t := by
    apply inter_eq_right.mpr
    intro n hn
    rcases mem_insert.mp hn with rfl | hn
    · exact hcarry
    · exact (mem_inter.mp hn).1
  have hcost : (∑ n ∈ t, dyadicRowWeight 13 n * f n) ≤
      (∑ n ∈ t.filter (fun n => cap < solvableCost 15 n),
        dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ t.filter SeedFourteen.remainingNonsolvable,
        dyadicRowWeight 13 n * gWith (fun G => ¬ Group.IsSolvable G) n) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    obtain ⟨hd, he⟩ := mem_inter.mp hn
    have hout := (mem_sdiff.mp he).2
    have hne : n ≠ 24576 := fun he => hout (he ▸ mem_insert_self ..)
    have hp : n ∉ paid := fun hp => hout (mem_insert_of_mem (by simpa using hp))
    rw [hrow hne, ite_eq_right hp]
    simpa only [Nat.mul_add, mul_ite, mul_zero] using
      Nat.mul_le_mul_left (dyadicRowWeight 13 n) (remainder_fifteen_le_class_terms hd)
  apply cumulative_fifteen_lt_of_certified_rows (rows := rows)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hc
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
      exact certifiedFifteenOrders_le_cap n hn
  change weightedDyadicHalf 13 f ≤ _
  rw [weightedDyadicHalf_eq_sum_on_support hzero, hsupport, sum_insert ht, hrowCarry]
  have hw : dyadicRowWeight 13 24576 = 3 := by decide +kernel
  rw [hw]
  exact (Nat.add_le_add_left hcost _).trans (by simpa only [t, paid, cap, add_assoc] using hbudget)

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_remaining_supported_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_remaining_supported_rows

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_reduced_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_reduced_support

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_supported_class_subtotals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_supported_class_subtotals

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_carry_and_class_subtotals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_carry_and_class_subtotals
