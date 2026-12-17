module

public import Erdos1160.JointFiniteSeed

import all Erdos1160.CumulativeElevenUpperHalfRegular
import all Erdos1160.CumulativeTwelveNonpowers
import Erdos1160.CumulativePredecessor

/-!
# Normal prime Sylow counts for the exponent-twelve residual

Each order has a normal prime-order Sylow subgroup. The exponent-ten
subtotal with order 512 omitted bounds each cofactor count.
-/

public section

open Finset

namespace Erdos1160

private def expandedPrimeRows : Array (ℕ × ℕ) :=
  #[
    (2079, 11), (2142, 7), (2145, 13), (2156, 11), (2210, 17), (2223, 13),
    (2244, 17), (2288, 13), (2295, 17), (2340, 13), (2431, 17), (2470, 19),
    (2496, 13), (2508, 19), (2527, 7), (2535, 5), (2541, 7), (2565, 19),
    (2645, 5), (2652, 13), (2695, 11), (2717, 19), (2736, 19), (2750, 11),
    (2805, 17), (2812, 19), (2816, 11), (2856, 17), (2860, 13), (2890, 5),
    (2925, 13), (2964, 13), (2992, 17), (3003, 13), (3036, 23), (3059, 23),
    (3105, 23), (3135, 19), (3146, 13), (3185, 13), (3192, 19), (3213, 17),
    (3230, 19), (3234, 11), (3250, 13), (3264, 17), (3289, 23), (3315, 17),
    (3328, 13), (3332, 17), (3344, 19), (3400, 17), (3496, 23), (3519, 23),
    (3536, 13), (3542, 23), (3575, 13), (3588, 23), (3591, 19), (3703, 7),
    (3705, 13), (3718, 11), (3724, 19), (3740, 17), (3741, 29), (3762, 19),
    (3770, 29), (3784, 11), (3795, 23), (3808, 17), (3825, 17), (3828, 29),
    (3850, 11), (3857, 29), (3861, 11), (3876, 19), (3906, 7), (3915, 29),
    (3927, 17), (3933, 23), (3952, 19), (3971, 11), (3978, 13), (4002, 29),
    (4030, 31), (4046, 7), (4048, 23), (4092, 31)
  ]

private def expandedPrimeOrder (i : Fin expandedPrimeRows.size) : ℕ :=
  expandedPrimeRows[i].1

private def expandedPrime (i : Fin expandedPrimeRows.size) : ℕ :=
  expandedPrimeRows[i].2

private def expandedPrimeCofactor (i : Fin expandedPrimeRows.size) : ℕ :=
  expandedPrimeOrder i / expandedPrime i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem expandedPrimeOrder_injective : Function.Injective expandedPrimeOrder := by
  have h : ∀ i j : Fin expandedPrimeRows.size,
      expandedPrimeOrder i = expandedPrimeOrder j → i = j := by
    decide +kernel
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem expandedPrimeRow_arithmetic :
    ∀ i : Fin expandedPrimeRows.size,
      SylowPrimeCertificate (expandedPrimeOrder i) (expandedPrime i) ∧
        1 ≤ expandedPrimeCofactor i ∧ expandedPrimeCofactor i < 1024 ∧
        expandedPrimeCofactor i ≠ 512 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem expandedPrimeRow_residual_arithmetic :
    ∀ i : Fin expandedPrimeRows.size,
      2049 ≤ expandedPrimeOrder i ∧ expandedPrimeOrder i < 4096 ∧
        expandedPrimeOrder i ≠ 3072 ∧ (upperPrime (expandedPrimeOrder i)).isNone = true := by
  decide +kernel

private theorem g_le_exponent_ten_cap {m : ℕ} (hlo : 1 ≤ m) (hhi : m < 1024)
    (hne : m ≠ 512) : g m ≤ 47595033716 := by
  have hmem : m ∈ (Ico 1 1024).erase 512 :=
    mem_erase.mpr ⟨hne, mem_Ico.mpr ⟨hlo, hhi⟩⟩
  have hle : g m ≤ cumulativeWithoutPredecessor 10 := by
    change g m ≤ ∑ n ∈ (Ico 1 1024).erase 512, g n
    exact single_le_sum (fun _ _ => Nat.zero_le _) hmem
  exact hle.trans cumulativeWithoutPredecessor_ten_le

private theorem g_expandedPrimeRow_le (i : Fin expandedPrimeRows.size) :
    g (expandedPrimeOrder i) ≤ expandedPrimeCofactor i * 47595033716 := by
  obtain ⟨hcert, hlo, hhi, hne⟩ := expandedPrimeRow_arithmetic i
  exact (g_le_of_sylow_prime_certificate hcert).trans
    (Nat.mul_le_mul_left (expandedPrimeCofactor i) (g_le_exponent_ten_cap hlo hhi hne))

/-- The additional exponent-twelve orders counted using a normal prime-order
Sylow subgroup and the exponent-ten cofactor bound. -/
def finiteSeedTwelveExpandedPrimeOrders : Finset ℕ :=
  univ.image expandedPrimeOrder

/-- The additional normal prime Sylow count covers 88 orders. -/
theorem finiteSeedTwelveExpandedPrimeOrders_card : finiteSeedTwelveExpandedPrimeOrders.card = 88 := by
  have hsize : expandedPrimeRows.size = 88 := by decide +kernel
  rw [finiteSeedTwelveExpandedPrimeOrders, card_image_of_injective _ expandedPrimeOrder_injective,
    card_univ, Fintype.card_fin, hsize]

private theorem expandedPrimeOrders_subset : finiteSeedTwelveExpandedPrimeOrders ⊆ finiteSeedTwelveOrders := by
  intro n hn
  change n ∈ univ.image expandedPrimeOrder at hn
  obtain ⟨i, _, rfl⟩ := mem_image.mp hn
  obtain ⟨hlo, hhi, hne, hnone⟩ := expandedPrimeRow_residual_arithmetic i
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩, ?_⟩
  · intro h
    exact (by decide : (true : Bool) ≠ false) (hnone.symm.trans h)
  · exact fun h => hne (mem_singleton.mp h)

/-- The group counts of the 88 additional orders have sum at most
940,573,056,295,592. -/
theorem sum_g_finiteSeedTwelveExpandedPrimeOrders_le :
    ∑ n ∈ finiteSeedTwelveExpandedPrimeOrders, g n ≤ 940573056295592 := by
  rw [finiteSeedTwelveExpandedPrimeOrders, sum_image expandedPrimeOrder_injective.injOn]
  have hrows : (∑ i : Fin expandedPrimeRows.size, expandedPrimeCofactor i * 47595033716) ≤
      940573056295592 := by
    decide +kernel
  exact (sum_le_sum fun i _ => g_expandedPrimeRow_le i).trans hrows

/-- The upper-half exponent-twelve orders still to be counted after the
additional normal prime Sylow cases. -/
noncomputable def finiteSeedTwelveAfterExpandedPrimeOrders : Finset ℕ :=
  finiteSeedTwelveOrders \ finiteSeedTwelveExpandedPrimeOrders

/-- Add the normal prime Sylow counts to an upper bound on the remaining orders. -/
theorem finiteSeedTwelve_sum_le_add_expanded_prime {B : ℕ}
    (h : ∑ n ∈ finiteSeedTwelveAfterExpandedPrimeOrders, g n ≤ B) :
    ∑ n ∈ finiteSeedTwelveOrders, g n ≤ B + 940573056295592 := by
  rw [← sum_sdiff expandedPrimeOrders_subset, ← finiteSeedTwelveAfterExpandedPrimeOrders]
  exact Nat.add_le_add h sum_g_finiteSeedTwelveExpandedPrimeOrders_le

/-- The normal prime Sylow counts extend the original exponent-twelve subtotal. -/
theorem finiteSeedTwelve_sum_le_of_after_expanded_prime
    (h : ∑ n ∈ finiteSeedTwelveAfterExpandedPrimeOrders, g n ≤ 419562899483436655582) :
    ∑ n ∈ finiteSeedTwelveOrders, g n ≤ 419563840056492951174 :=
  (finiteSeedTwelve_sum_le_add_expanded_prime h).trans_eq (by decide +kernel)

end Erdos1160

/--
info: 'Erdos1160.sum_g_finiteSeedTwelveExpandedPrimeOrders_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_g_finiteSeedTwelveExpandedPrimeOrders_le

/--
info: 'Erdos1160.finiteSeedTwelve_sum_le_of_after_expanded_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_sum_le_of_after_expanded_prime
