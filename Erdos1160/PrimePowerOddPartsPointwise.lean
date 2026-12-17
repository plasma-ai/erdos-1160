module

public import Erdos1160.SmallOddPartPointwiseJoin

import all Erdos1160.SolvableLargeOddPartTail
import Erdos1160.External.Burnside.Burnside
import Erdos1160.OddOrderPointwise
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Pointwise comparison for prime-power odd parts
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem g_eq_solvable_count_of_prime_power_oddPart {n p e : ℕ} (hp : p.Prime)
    (hodd : oddPart n = p ^ e) :
    g n = gWith (fun G => Group.IsSolvable G) n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact p.Prime := ⟨hp⟩
  have hshape : 2 ^ n.factorization 2 * p ^ e = n := hodd ▸ two_pow_mul_oddPart n
  unfold g gWith
  congr 2
  ext G
  exact ⟨fun hG => ⟨hG, burnside_solvable (hG.trans hshape.symm)⟩, And.left⟩

private theorem mul_sum_large_odd_part_solvable_le_from_35023 {m : ℕ} (hm : 35023 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n,
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m) := by
  refine mul_sum_large_odd_part_solvable_of_dyadic_split (fun a => 7 * a ≤ 5 * m) ?_ ?_
  · have hlight := mul_sum_binary_light_le_of_chiefFactorEnvelope_wide (by omega : 256 ≤ m)
      (fun n => 2 * gWith (fun G => Group.IsSolvable G) n) (fun n hn _ hq _ => by
        have hqn : oddPart n ≤ n := Nat.ordCompl_le n 2
        exact (Nat.mul_le_mul_left _ (gWith_solvable_le_chiefFactorEnvelope n hn)).trans
          (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)))
    rw [← mul_sum, ← Nat.mul_assoc, show (64 : ℕ) * 2 = 128 by decide] at hlight
    exact hlight
  · intro a q t hat ht hq hqt hheavy
    have hbudget : 128 * 9 ≤ 2 ^ m :=
      (by decide : 128 * 9 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
    exact mul_solvable_core_binary_heavy_order_count_le_of_five_mul_le
      powerUpperBound_finite_6144_endpoint (by omega) (by omega) ht (by omega) hq hqt
      (hat.symm ▸ hbudget)

open Classical in
/-- The combined count at orders with odd part a prime power of at least
thirty-three uses at most one sixty-fourth of the dyadic count from exponent
35023. -/
theorem mul_sum_large_prime_power_oddPart_le {m : ℕ} (hm : 35023 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n ∧
      (∃ p e : ℕ, p.Prime ∧ oddPart n = p ^ e), g n) ≤ g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter (fun n => 33 ≤ oddPart n)
  let P (n : ℕ) := ∃ p e : ℕ, p.Prime ∧ oddPart n = p ^ e
  let F (n : ℕ) := gWith (fun G => Group.IsSolvable G) n
  have hsum : (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n ∧ P n, g n) ≤ ∑ n ∈ S, F n := by
    rw [← filter_filter]
    calc
      _ ≤ ∑ n ∈ S.filter P, F n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨p, e, hp, hodd⟩ := (mem_filter.mp hn).2
        exact (g_eq_solvable_count_of_prime_power_oddPart hp hodd).le
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  exact (Nat.mul_le_mul_left 64 hsum).trans (mul_sum_large_odd_part_solvable_le_from_35023 hm)

/-- An order up to `2^m` whose odd part is a prime power satisfies the
pointwise comparison from exponent 35740. The zeroth power includes odd part one. -/
theorem g_le_g_two_pow_of_prime_power_oddPart {n m p e : ℕ}
    (hm : 35740 ≤ m) (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hp : p.Prime) (hodd : oddPart n = p ^ e) :
    g n ≤ g (2 ^ m) := by
  classical
  by_cases hlarge : 33 ≤ oddPart n
  · have hlt : n < 2 ^ m := hnm.lt_of_ne (fun h => by
      rw [h, oddPart_two_pow] at hlarge
      omega)
    have hmem : n ∈ (Ico 1 (2 ^ m)).filter (fun k => 33 ≤ oddPart k ∧
        (∃ p e : ℕ, p.Prime ∧ oddPart k = p ^ e)) :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hn, hlt⟩, hlarge, p, e, hp, hodd⟩
    have hsingle := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
    have hcount := (Nat.mul_le_mul_left 64 hsingle).trans
      (mul_sum_large_prime_power_oddPart_le (by omega))
    omega
  · exact g_le_g_two_pow_of_oddPart_lt_thirty_three hn hnm hm (by omega)

/-- At each order with odd part at least thirty-three, the solvable classes
use at most one sixty-fourth of the dyadic count from exponent 35023. -/
theorem mul_solvable_count_le_of_large_oddPart {n m : ℕ} (hm : 35023 ≤ m)
    (hn : 0 < n) (hnm : n < 2 ^ m) (hodd : 33 ≤ oddPart n) :
    64 * gWith (fun G => Group.IsSolvable G) n ≤ g (2 ^ m) := by
  have hmem : n ∈ (Ico 1 (2 ^ m)).filter (fun k => 33 ≤ oddPart k) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hn, hnm⟩, hodd⟩
  have hsingle := single_le_sum (f := fun k => gWith (fun G => Group.IsSolvable G) k)
    (fun _ _ => Nat.zero_le _) hmem
  exact (Nat.mul_le_mul_left 64 hsingle).trans (mul_sum_large_odd_part_solvable_le_from_35023 hm)

/-- From exponent 35740, the pointwise comparison is equivalent to
bounding the nonsolvable classes at even orders with odd part at least
thirty-three and at least two distinct odd prime factors. The available
allowance is the dyadic count minus the solvable count at that order. -/
theorem pointwise_iff_mixed_prime_nonsolvable_count {m : ℕ} (hm : 35740 ≤ m) :
    (∀ n : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m)) ↔
      ∀ n : ℕ, 0 < n → n < 2 ^ m → Even n → 33 ≤ oddPart n →
        2 ≤ (oddPart n).primeFactors.card →
        gWith (fun G => ¬ Group.IsSolvable G) n ≤
          g (2 ^ m) - gWith (fun G => Group.IsSolvable G) n := by
  constructor
  · intro h n hn hnm _ _ _
    have hcount := h n hn hnm.le
    rw [g_eq_solvable_add_nonsolvable] at hcount
    omega
  · intro h n hn hnm
    rcases (Nat.even_or_odd n) with heven | hodd
    · by_cases hlarge : 33 ≤ oddPart n
      · by_cases hp : IsPrimePow (oddPart n)
        · obtain ⟨p, e, hp, _, he⟩ := (isPrimePow_nat_iff _).mp hp
          exact g_le_g_two_pow_of_prime_power_oddPart hm hn hnm hp he.symm
        have hfactors := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ oddPart n)).mp hp
        have hcard : 2 ≤ (oddPart n).primeFactors.card := Finset.one_lt_card_iff_nontrivial.mpr hfactors
        have hlt : n < 2 ^ m := hnm.lt_of_ne (fun h => by
          rw [h, oddPart_two_pow] at hlarge
          omega)
        have hsolvable := mul_solvable_count_le_of_large_oddPart (by omega) hn hlt hlarge
        have hcount := h n hn hlt heven hlarge hcard
        rw [g_eq_solvable_add_nonsolvable]
        omega
      · exact g_le_g_two_pow_of_oddPart_lt_thirty_three hn hnm hm (by omega)
    · exact g_odd_le_g_two_pow_of_twentySeven_le hodd hnm (by omega)

/-- An allowance of sixty-three sixty-fourths for the nonsolvable classes
on the remaining orders suffices for the full pointwise comparison. -/
theorem pointwise_of_mixed_prime_nonsolvable_count {m : ℕ} (hm : 35740 ≤ m)
    (hcount : ∀ n : ℕ, 0 < n → n < 2 ^ m → Even n → 33 ≤ oddPart n →
      2 ≤ (oddPart n).primeFactors.card →
      64 * gWith (fun G => ¬ Group.IsSolvable G) n ≤ 63 * g (2 ^ m)) :
    ∀ n : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m) := by
  apply (pointwise_iff_mixed_prime_nonsolvable_count hm).2
  intro n hn hnm heven hodd hcard
  have hsolvable := mul_solvable_count_le_of_large_oddPart (by omega) hn hnm hodd
  have hnonsolvable := hcount n hn hnm heven hodd hcard
  omega

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_prime_power_oddPart_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_prime_power_oddPart_le

/-- info: 'Erdos1160.g_le_g_two_pow_of_prime_power_oddPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_g_two_pow_of_prime_power_oddPart

/-- info: 'Erdos1160.pointwise_iff_mixed_prime_nonsolvable_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_iff_mixed_prime_nonsolvable_count

/-- info: 'Erdos1160.pointwise_of_mixed_prime_nonsolvable_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_mixed_prime_nonsolvable_count
