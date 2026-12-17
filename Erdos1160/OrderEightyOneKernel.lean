module

public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.OrderOfElement

/-!
# The first central quotient of a group of order eighty-one

The center has positive prime-power order. A subgroup of order three
inside it is normal and its quotient has order twenty-seven.
-/

@[expose] public section

namespace Erdos1160

/-- A group of order eighty-one has a central subgroup of order three. -/
theorem exists_central_order_three_of_card_eighty_one {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) :
    ∃ K : Subgroup G, Nat.card K = 3 ∧ K ≤ Subgroup.center G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, ha, hcenter⟩ :=
    IsPGroup.card_center_eq_prime_pow (p := 3) (n := 4) hG (by decide)
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) 3 (by
    rw [hcenter]
    exact dvd_pow_self 3 ha.ne')
  have hw' : orderOf (w : G) = 3 := (orderOf_injective
    (Subgroup.center G).subtype Subtype.coe_injective w).trans hw
  exact ⟨Subgroup.zpowers (w : G), (Nat.card_zpowers _).trans hw',
    Subgroup.zpowers_le.mpr w.property⟩

/-- Factoring out a subgroup of order three in a group of order eighty-one leaves order 27. -/
theorem order_eighty_one_quotient_card {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) (K : Subgroup G) (hK : Nat.card K = 3) :
    Nat.card (G ⧸ K) = 27 := by
  have h := K.card_mul_index
  rw [hK, hG, K.index_eq_card] at h
  omega

end Erdos1160
