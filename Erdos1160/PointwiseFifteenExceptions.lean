module

public import Erdos1160.FifteenProperSocleBounds
public import Erdos1160.FifteenSimpleCensus
public import Erdos1160.Order20160Reduction
import all Erdos1160.FiniteRangeSupportedRows

/-!
# The remaining simple group count at exponent fifteen

The orderwise comparison needs a bound only at the order under consideration.
The cumulative estimate also accounts for the other orders in the interval
and counts each even order twice in the upper half.
-/

@[expose] public section

open Finset Erdos1160.SeedFifteen

namespace Erdos1160.FiniteRange

/-- For the strict comparison at a single order it suffices to bound the simple
groups at that order, and only for orders in the explicit finite list. -/
theorem pointwise_fifteen_lt_of_simple_count {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 15)
    (h : n ∈ fifteenSimpleOrders → gWith (fun G => IsSimpleGroup G) n ≤ 2 ^ 155) :
    g n < g (2 ^ 15) := by
  apply pointwise_fifteen_lt_of_single_socle_bound hn hlt
  intro hm
  obtain ⟨hc, hp, _⟩ := fifteen_candidate_of_remaining hm
  refine (single_socle_le_simple_add_proper_cap hc hp).trans ?_
  have hs : gWith (fun G => IsSimpleGroup G) n ≤ 2 ^ 155 := by
    by_cases he : n ∈ fifteenSimpleOrders
    · exact h he
    · exact (simple_count_le_of_not_mem hm he).trans (by
        unfold knownSimpleCap simpleCap
        split_ifs <;> decide)
  have hcap : properSocleCap n ≤ 2 ^ 153 := by
    unfold properSocleCap
    split <;> decide +kernel
  exact (Nat.add_le_add hs hcap).trans (by decide +kernel)

/-- Even at the possible exceptions, the nonsimple classes alone satisfy
the strict comparison. -/
theorem nonsimple_pointwise_fifteen_lt {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 15) :
    gWith (fun G => ¬ IsSimpleGroup G) n < g (2 ^ 15) := by
  let c := gWith (fun G => IsSimpleGroup G) n
  have h : g n < g (2 ^ 15) + c := by
    apply pointwise_fifteen_lt_add_of_single_socle_bound hn hlt
    intro hm
    obtain ⟨hc, hp, _⟩ := fifteen_candidate_of_remaining hm
    refine (single_socle_le_simple_add_proper_cap hc hp).trans ?_
    rw [Nat.add_comm _ c]
    exact Nat.add_le_add_left (by unfold properSocleCap; split <;> decide +kernel) _
  have hsplit := g_eq_gWith_add_gWith (fun G => IsSimpleGroup G) (by
    rintro G H ⟨e⟩ hi
    let : IsSimpleGroup G := hi
    let : Nontrivial H := e.injective.nontrivial
    exact IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective) n
  rw [hsplit, Nat.add_comm _ c] at h
  exact Nat.add_lt_add_iff_left.mp h

/-- At most one positive order below the cutoff can fail the strict comparison. -/
theorem card_fifteen_exceptions_le :
    #{n ∈ Ico 1 (2 ^ 15) | g (2 ^ 15) ≤ g n} ≤ 1 := by
  apply le_trans _ (show fifteenSimpleOrders.card ≤ 1 by decide +kernel)
  apply card_le_card
  intro n hn
  obtain ⟨hm, hle⟩ := mem_filter.mp hn
  obtain ⟨hpos, hlt⟩ := mem_Ico.mp hm
  by_contra h
  exact hle.not_gt (pointwise_fifteen_lt_of_simple_count hpos hlt (fun he => (h he).elim))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem sum_known_caps :
    ∑ n ∈ fifteenCandidates, (knownSimpleCap n + properSocleCap n) ≤ 579 * 2 ^ 144 := by
  decide +kernel

/-- The cumulative comparison follows from one aggregate bound on the simple groups. -/
theorem cumulative_fifteen_of_remaining_total
    (h : (∑ n ∈ fifteenSimpleOrders, gWith (fun G => IsSimpleGroup G) n) ≤ 2 ^ 152) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  apply cumulative_fifteen_lt_of_remaining_inverse_fusion_subtotal
  let c (n : ℕ) := gWith (fun G => IsSimpleGroup G) n
  let b (n : ℕ) := knownSimpleCap n + properSocleCap n
  let extra (n : ℕ) := if n ∈ fifteenSimpleOrders then c n else 0
  have hsub : fifteenPointwiseNonsolvableOrders ⊆ fifteenCandidates :=
    fun _ hn => (fifteen_candidate_of_remaining hn).1
  have hb : ∑ n ∈ fifteenPointwiseNonsolvableOrders, b n ≤ 579 * 2 ^ 144 :=
    (sum_le_sum_of_subset hsub).trans sum_known_caps
  have he : ∑ n ∈ fifteenPointwiseNonsolvableOrders, extra n ≤ 2 ^ 152 := by
    unfold extra
    rw [← sum_filter]
    exact (sum_le_sum_of_subset (fun _ hn => (mem_filter.mp hn).2)).trans h
  have hsum :
      ∑ n ∈ fifteenPointwiseNonsolvableOrders, 2 * (extra n + b n) ≤
        38422369760812955181901706144845408621067417638 := by
    rw [← mul_sum, sum_add_distrib]
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add he hb)).trans (by decide +kernel)
  refine le_trans (sum_le_sum fun n hn => ?_) hsum
  obtain ⟨hc, hp, hne⟩ := fifteen_candidate_of_remaining hn
  have hw : dyadicRowWeight 13 n ≤ 2 := by
    rw [dyadicRowWeight, ite_eq_right (show n ≠ 3 * 2 ^ 13 from hne)]
    split <;> decide
  refine Nat.mul_le_mul hw ((single_socle_le_simple_add_proper_cap hc hp).trans ?_)
  unfold b extra
  rw [← Nat.add_assoc]
  apply Nat.add_le_add_right
  split
  · exact Nat.le_add_right _ _
  · next hn' => simpa using simple_count_le_of_not_mem hn hn'

/-- A bound of `2^152` on the simple group count at the listed order implies
the strict cumulative comparison at exponent fifteen. -/
theorem cumulative_fifteen_lt_of_simple_count
    (h : ∀ n ∈ fifteenSimpleOrders, gWith (fun G => IsSimpleGroup G) n ≤ 2 ^ 152) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  apply cumulative_fifteen_of_remaining_total
  refine le_trans (sum_le_sum h) ?_
  rw [sum_const, smul_eq_mul]
  decide +kernel

/-- One proper subgroup of order greater than 360 in each simple group
of order 20160 suffices for the strict cumulative comparison. -/
theorem cumulative_fifteen_of_subgroup
    (h : ∀ G : FiniteGrp.{0}, Nat.card G = 20160 → IsSimpleGroup G →
      ∃ H : Subgroup G, H ≠ ⊤ ∧ 360 < Nat.card H) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  apply cumulative_fifteen_of_remaining_total
  simpa [fifteenSimpleOrders] using
    (Order20160.simple_count_of_subgroup h).trans (by decide : 2 ^ 150 ≤ (2 : ℕ) ^ 152)

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.pointwise_fifteen_lt_of_simple_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.pointwise_fifteen_lt_of_simple_count

/-- info: 'Erdos1160.FiniteRange.card_fifteen_exceptions_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.card_fifteen_exceptions_le

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_simple_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_simple_count

/-- info: 'Erdos1160.FiniteRange.nonsimple_pointwise_fifteen_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.nonsimple_pointwise_fifteen_lt

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_of_remaining_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_of_remaining_total

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_of_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_of_subgroup
