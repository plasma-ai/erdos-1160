module

public import Erdos1160.OrderThreeHundredFiftyOne
import Erdos1160.PrimeTimesSmaller
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Lifting normal subgroups at order 1053

A normal subgroup of order three gives a quotient of order 351. The normal
order-27 branch lifts to order 81. The normal order-13 branch lifts to order
39, where the unique Sylow thirteen subgroup is characteristic.
-/

@[expose] public section

namespace Erdos1160

/-- A normal subgroup of order three yields a normal subgroup of order
thirteen or a normal subgroup of order eighty-one. -/
theorem order1053_normal_or_lift_from_orderThree {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1053) (N : Subgroup G) [N.Normal] (hN : Nat.card N = 3) :
    (∃ P : Subgroup G, P.Normal ∧ Nat.card P = 13) ∨
      ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 81 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hquot : Nat.card (G ⧸ N) = 351 := by
    rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
  rcases order_three_hundred_fifty_one_normal_or_split hquot with
    ⟨T, hTnormal, hT⟩ | ⟨T, hTnormal, hT, _⟩
  · let K := T.comap (QuotientGroup.mk' N)
    let : K.Normal := hTnormal.comap _
    have hidx : K.index = 27 := by
      rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective N),
        T.index_eq_card_div, hquot, hT]
    have hK : Nat.card K = 13 * 3 := by
      have h := K.card_mul_index
      rw [hidx, hG] at h
      omega
    obtain ⟨P, hPnormal, hP⟩ := exists_normal_prime_of_card_mul_of_lt
      (by decide : Nat.Prime 13) (by decide : 0 < 3) (by decide) hK
    let S : Sylow 13 K := Sylow.ofCard P (by rw [hP, hK]; decide +kernel)
    let : P.Characteristic := S.characteristic_of_normal hPnormal
    refine Or.inl ⟨P.map K.subtype, inferInstance, ?_⟩
    exact (Nat.card_congr (P.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv).symm.trans hP
  · let R := T.comap (QuotientGroup.mk' N)
    let : R.Normal := hTnormal.comap _
    have hidx : R.index = 13 := by
      rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective N),
        T.index_eq_card_div, hquot, hT]
    refine Or.inr ⟨R, inferInstance, ?_⟩
    have h := R.card_mul_index
    rw [hidx, hG] at h
    omega

end Erdos1160

/--
info: 'Erdos1160.order1053_normal_or_lift_from_orderThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1053_normal_or_lift_from_orderThree
