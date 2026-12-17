module

public import Erdos1160.Order1560NonsolvableCount

import Erdos1160.Order1560Incidence
import Erdos1160.Order1560Normalizers
import Erdos1160.Order1560PostCount

/-!
# Nonsolvable groups of order 1560

A radical-free group would be simple. The Sylow thirteen action would
then force element counts larger than the group order. The nonsolvable
groups therefore have a normal subgroup of order thirteen.
-/

@[expose] public section

open MulAction

namespace Erdos1160

private theorem false_of_order1560_radical_free (G : FiniteGrp.{0}) (hG : Nat.card G = 1560)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : False := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  obtain ⟨hsimple, h40, hH, hNC⟩ := order1560_radical_free_sylow_thirteen hG hrad P
  let : IsSimpleGroup G := hsimple
  have hN (Q : Sylow 13 G) : Nat.card (Subgroup.normalizer (Q : Set G)) = 39 := by
    have h := (Subgroup.normalizer (Q : Set G)).card_mul_index
    rw [← Q.card_eq_index_normalizer, h40, hG] at h
    omega
  have hC (Q : Sylow 13 G) : Nat.card (Sylow 3 (Subgroup.normalizer (Q : Set G))) = 13 :=
    order1560_card_sylow_three_in_thirteen_normalizer Q
      (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 120) hG (by decide)).1
      (hN Q) (order1560_radical_free_sylow_thirteen hG hrad Q).2.2.2
  obtain ⟨L, hfour⟩ := order1560_exists_sylow_three_fixing_four hG h40 P hH hNC
  have h3 := order1560_card_sylow_three_of_four_fixedPoints hG h40 hN hC L hfour
  exact false_of_simple_order1560_of_sylow_three_count hG h3 h40

/-- There are at most 5760 nonsolvable groups of order 1560 up to isomorphism. -/
theorem gWith_nonsolvable_order1560_le :
    gWith (fun G => ¬ Group.IsSolvable G) 1560 ≤ 5760 :=
  gWith_nonsolvable_order1560_le_of_no_radical_free false_of_order1560_radical_free

end Erdos1160

/-- info: 'Erdos1160.gWith_nonsolvable_order1560_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_order1560_le
