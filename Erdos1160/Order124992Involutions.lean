module

public import Erdos1160.ForcedInverter
public import Erdos1160.InverterCentralizer
public import Erdos1160.PairedInvolutionCentralizers
public import Erdos1160.SmallDegreeExclusions

import all Erdos1160.Order1716ElementCounts

/-!
# Incompatible centralizer orders at 124992

The Sylow 31-normalizer forces every involution centralizer to have
order 64. An involution in the Sylow seven-normalizer has centralizer
order divisible by six.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.CharacterRows

open SeedThirteen SeedFifteen

set_option maxHeartbeats 18000000
set_option maxRecDepth 16384

private theorem seven_124992 : ForcedInverter 124992 7 17856 6 64 279 := by decide +kernel
private theorem thirty_one_124992 : ForcedInverter 124992 31 4032 2 0 0 := by decide +kernel

private theorem centralizer_order : ∀ c ∈ socleFactoredDivisors 124992, 64 ∣ c →
    c ^ 2 ≤ 124992 → 31 * c ^ 2 < 4 * 124992 → c = 64 := by decide +kernel

theorem simple_124992_eq_zero : gWith (fun G => IsSimpleGroup G) 124992 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let P : Sylow 31 G := default
  obtain ⟨hP, _, hN⟩ :=
    thirty_one_124992.normalizer (by decide) (by decide) rfl (by decide) hG hns P
  have hc := centralizer_order
  rw [socleFactoredDivisors_eq] at hc
  obtain ⟨z, hz, hzC, hconj⟩ := paired_class_of_bound (m := 64) (by decide : 2 < 31) hG hns
    P hP hN (fun T =>
      (sylow_card_index_of_card_eq_prime_pow_mul T (a := 6) (k := 1953) hG (by decide)).1)
    (by decide) (fun c hd => hc c (Nat.mem_divisors.mpr ⟨hd, by decide⟩))
  let Q : Sylow 7 G := default
  have hall := seven_124992.normalizer (by decide) (by decide) rfl (by decide) hG hns
  obtain ⟨hQ, hC, hM⟩ := hall Q
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (Q : Set G)) 2
    (by rw [hM]; decide)
  have hy' : orderOf (y : G) = 2 := (orderOf_coe y).trans hy
  have hd := inverter_centralizer_dvd (by decide : ¬ 2 ∣ 7) Q.toSubgroup hQ hC y hy
    (prime_not_dvd_involution_centralizer (by decide : ¬ 2 ∣ 7)
      (fun R => (hall R).1) (fun R => (hall R).2.1) hy')
  change Nat.card (normalizer (Q : Set G)) / 7 ∣ Nat.card (centralizer ({y.val} : Set G)) at hd
  rw [hM, ← card_centralizer_eq_of_isConj (hconj y hy'), hzC] at hd
  exact (by decide : ¬ 7 * 6 / 7 ∣ 64) hd

end Erdos1160.CharacterRows

/-- info: 'Erdos1160.CharacterRows.simple_124992_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CharacterRows.simple_124992_eq_zero
