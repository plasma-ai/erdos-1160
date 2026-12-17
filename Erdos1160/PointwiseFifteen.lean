module

public import Erdos1160.CumulativeFourteen
public import Erdos1160.FifteenInverseFusionSubtotal
public import Erdos1160.HigmanClassTwoEffective
public import Erdos1160.Order24576Count
import all Erdos1160.FiniteRangeSupportedRows
import all Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.SeedFourteenTwoSocleRows

/-!
# Pointwise bounds at exponent fifteen

We use the solvable subtotal one order at a time. At each even order the sum
counts the solvable classes at least twice. This leaves room for the groups
whose quotient by the solvable radical has a simple socle.
-/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem fifteen_pointwise_cap_lt : 2 ^ 156 + 2 ^ 154 < g (2 ^ 15) :=
  (show 2 ^ 156 + 2 ^ 154 < Higman.higmanLowerBoundEval 15 by decide +kernel).trans_le
    (Higman.higmanLowerBoundEval_le 15)

private theorem order24576_le_two_pow_154 : g 24576 ≤ 2 ^ 154 :=
  order24576_count_le.trans (by decide +kernel)

/-- The upper-half orders with a single-socle contribution still to be bounded. -/
noncomputable def fifteenPointwiseNonsolvableOrders : Finset ℕ :=
  (((fifteenUnpaidCandidateOrders.filter SeedFourteen.remainingNonsolvable) \
    fifteenPaidNonsolvableOrders).filter (fun n => HasFrobeniusPrimeWitness n 2)) \
      fifteenInverseFusionOrders

private theorem g_lt_fifteen_of_le_fourteen {n : ℕ} (hn : 0 < n) (hhi : n ≤ 2 ^ 14) :
    g n < g (2 ^ 15) := by
  rcases hhi.lt_or_eq with hlt | rfl
  · have hmem : n ∈ Ico 1 (2 ^ 14) := mem_Ico.mpr ⟨hn, hlt⟩
    have hsum := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
    exact (hsum.trans_lt cumulative_fourteen_lt_proved).trans
      (g_pow_strictMono (by decide) (by decide))
  · exact g_pow_strictMono (by decide) (by decide)

private theorem dyadicRowWeight_pos (b n : ℕ) : 0 < dyadicRowWeight b n := by
  unfold dyadicRowWeight
  omega

private theorem weighted_solvable_le_fifteen_subtotal {n : ℕ}
    (hn : n ∈ fifteenUnpaidCandidateOrders) :
    dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n ≤
      42777946463715207977764818517799671866168929090 := by
  have h := sum_fifteenUnpaidCandidateOrders_solvable_le (singleton_subset_iff.mpr hn)
  simpa only [sum_singleton] using h

private theorem g_le_fifteen_cap_of_not_mem_unpaid {n : ℕ} (hn : n ∈ dyadicOpenHalf 13)
    (hout : n ∉ fifteenUnpaidCandidateOrders) : g n ≤ 2 ^ 156 + 2 ^ 154 := by
  by_cases hc : n ∈ fifteenCandidates
  · have hpaid : n ∈ insert 24576 certifiedFifteenOrders.toFinset := by
      by_contra h
      exact hout (mem_inter.mpr ⟨hn, mem_sdiff.mpr ⟨hc, h⟩⟩)
    rcases mem_insert.mp hpaid with rfl | hcert
    · exact order24576_le_two_pow_154.trans (by decide +kernel)
    · exact (certifiedFifteenOrders_le_cap n (List.mem_toFinset.mp hcert)).trans
        (by decide +kernel)
  · have hlo : 16384 < n := (mem_Ico.mp hn).1
    have hhi : n < 32768 := (mem_Ico.mp hn).2
    have h := g_le_cap_add_remainder (m := 15) (2 ^ 138) (by omega) hhi.le
    rw [remainder_eq_zero_of_not_mem_fifteenCandidates hn hc, add_zero] at h
    exact h.trans (by decide +kernel)

private theorem gWith_solvable_le_g (n : ℕ) : gWith (fun G => Group.IsSolvable G) n ≤ g n := by
  rw [g_eq_solvable_add_nonsolvable n]
  exact Nat.le_add_right _ _

/-- Every positive order up to `2 ^ 15` has at most `g (2 ^ 15)` solvable groups. -/
theorem solvable_pointwise_fifteen {n : ℕ} (hn : 0 < n) (hhi : n ≤ 2 ^ 15) :
    gWith (fun G => Group.IsSolvable G) n ≤ g (2 ^ 15) := by
  by_cases hprev : n ≤ 2 ^ 14
  · exact (gWith_solvable_le_g n).trans (g_lt_fifteen_of_le_fourteen hn hprev).le
  rcases hhi.lt_or_eq with hlt | rfl
  · have hu : n ∈ dyadicOpenHalf 13 := mem_Ico.mpr ⟨by omega, hlt⟩
    by_cases hmem : n ∈ fifteenUnpaidCandidateOrders
    · have hs := (Nat.le_mul_of_pos_left _ (dyadicRowWeight_pos 13 n)).trans
        (weighted_solvable_le_fifteen_subtotal hmem)
      exact hs.trans (le_trans (by decide +kernel) fifteen_pointwise_cap_lt.le)
    · exact (gWith_solvable_le_g n).trans
        ((g_le_fifteen_cap_of_not_mem_unpaid hu hmem).trans fifteen_pointwise_cap_lt.le)
  · exact gWith_solvable_le_g _

private theorem single_socle_le_of_mem_fifteenPaidNonsolvableOrders {n : ℕ}
    (hn : n ∈ fifteenPaidNonsolvableOrders) :
    gWith SeedFourteen.HasSimpleRadicalSocle n ≤ 2 ^ 156 := by
  have h := sum_single_socle_le_of_fifteenPaidNonsolvableOrders {n}
  have hz : ({n} : Finset ℕ) \ fifteenPaidNonsolvableOrders = ∅ := by simp [hn]
  rw [hz, sum_empty, zero_add, sum_singleton] at h
  exact (Nat.le_mul_of_pos_left _ (dyadicRowWeight_pos 13 n)).trans (h.trans (by decide +kernel))

private theorem fifteen_single_socle_le {n c : ℕ} (hn : n ∈ fifteenUnpaidCandidateOrders)
    (hrem : SeedFourteen.remainingNonsolvable n)
    (hcount : n ∈ fifteenPointwiseNonsolvableOrders →
      gWith SeedFourteen.HasSimpleRadicalSocle n ≤ 2 ^ 156 + c) :
    gWith SeedFourteen.HasSimpleRadicalSocle n ≤ 2 ^ 156 + c := by
  by_cases hp : n ∈ fifteenPaidNonsolvableOrders
  · exact (single_socle_le_of_mem_fifteenPaidNonsolvableOrders hp).trans (Nat.le_add_right _ _)
  have hs : gWith SeedFourteen.HasSimpleRadicalSocle n ≤
      gWith (fun G => ¬ Group.IsSolvable G) n :=
    Higman.gWith_le_of_order_cover fun _ _ h => h.1
  by_cases hf : HasFrobeniusPrimeWitness n 2
  · by_cases hi : n ∈ fifteenInverseFusionOrders
    · rw [nonsolvable_eq_zero_of_mem_fifteenInverseFusionOrders hi] at hs
      exact hs.trans (Nat.zero_le _)
    · apply hcount
      exact mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hn, hrem⟩, hp⟩, hf⟩, hi⟩
  · rw [gWith_nonsolvable_eq_zero_of_no_binary_witness hf] at hs
    exact hs.trans (Nat.zero_le _)

private theorem twoSocleRowCharge_le (n : ℕ) :
    SeedFifteen.twoSocleRowCharge n ≤ 9712687978119259938128 := by
  unfold SeedFifteen.twoSocleRowCharge
  repeat' first | split | decide +kernel

private theorem g_le_fifteen_cap {n c : ℕ} (hn : n ∈ dyadicOpenHalf 13)
    (hcount : n ∈ fifteenPointwiseNonsolvableOrders →
      gWith SeedFourteen.HasSimpleRadicalSocle n ≤ 2 ^ 156 + c) :
    g n ≤ 2 ^ 156 + 2 ^ 154 + c := by
  by_cases hmem : n ∈ fifteenUnpaidCandidateOrders
  · have hlo : 16384 < n := (mem_Ico.mp hn).1
    have hhi : n < 32768 := (mem_Ico.mp hn).2
    have hs := weighted_solvable_le_fifteen_subtotal hmem
    rw [g_eq_solvable_add_nonsolvable n]
    by_cases hrem : SeedFourteen.remainingNonsolvable n
    · have hw : 2 ≤ dyadicRowWeight 13 n := by
        rw [dyadicRowWeight, ite_eq_left hrem.1]
        omega
      have hsolv := (Nat.mul_le_mul_right (gWith (fun G => Group.IsSolvable G) n) hw).trans hs
      have hc := fifteen_single_socle_le hmem hrem hcount
      have htwo := twoSocleRowCharge_le n
      have hns := SeedFifteen.nonsolvable_le_single_socle_add_row hlo hhi.le
      omega
    · rw [nonsolvable_eq_zero (by omega) hrem, add_zero]
      exact ((Nat.le_mul_of_pos_left _ (dyadicRowWeight_pos 13 n)).trans hs).trans
        (le_trans (by decide +kernel) (Nat.le_add_right (2 ^ 156 + 2 ^ 154) c))
  · exact (g_le_fifteen_cap_of_not_mem_unpaid hn hmem).trans (Nat.le_add_right _ _)

/-- Any excess in the estimate for the simple socle contribution can be
carried through to the pointwise comparison at the same order. -/
theorem pointwise_fifteen_lt_add_of_single_socle_bound {n c : ℕ} (hn : 0 < n) (hhi : n < 2 ^ 15)
    (hcount : n ∈ fifteenPointwiseNonsolvableOrders →
      gWith SeedFourteen.HasSimpleRadicalSocle n ≤ 2 ^ 156 + c) :
    g n < g (2 ^ 15) + c := by
  by_cases hprev : n ≤ 2 ^ 14
  · exact (g_lt_fifteen_of_le_fourteen hn hprev).trans_le (Nat.le_add_right _ _)
  · have hu : n ∈ dyadicOpenHalf 13 := mem_Ico.mpr ⟨by omega, hhi⟩
    exact (g_le_fifteen_cap hu hcount).trans_lt
      (Nat.add_lt_add_right fifteen_pointwise_cap_lt c)

/-- Below the cutoff, it suffices to count the classes with simple socle modulo the
solvable radical at the given order, and only if it belongs to the remaining set. -/
theorem pointwise_fifteen_lt_of_single_socle_bound {n : ℕ} (hn : 0 < n) (hhi : n < 2 ^ 15)
    (hcount : n ∈ fifteenPointwiseNonsolvableOrders →
      gWith SeedFourteen.HasSimpleRadicalSocle n ≤ 2 ^ 156) :
    g n < g (2 ^ 15) := by
  simpa using pointwise_fifteen_lt_add_of_single_socle_bound (c := 0) hn hhi hcount

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.solvable_pointwise_fifteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.solvable_pointwise_fifteen

/-- info: 'Erdos1160.FiniteRange.pointwise_fifteen_lt_of_single_socle_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.pointwise_fifteen_lt_of_single_socle_bound
