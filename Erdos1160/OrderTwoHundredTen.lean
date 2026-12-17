module

public import Erdos1160.OrderOneHundredFive
public import Erdos1160.OrderThirty
import Mathlib.GroupTheory.Transfer

/-!
# Groups of order two hundred ten

Burnside transfer gives a normal subgroup of order 105. Its normal Sylow seven
subgroup is characteristic and therefore normal in the original group.
-/

@[expose] public section

namespace Erdos1160

/-- Every group of order 210 has a normal subgroup of order seven. -/
theorem exists_normal_seven_of_card_two_hundred_ten {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 210) : ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let Q : Sylow 2 G := Classical.choice inferInstance
  obtain ⟨hQ, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 105)
    hG (by decide)
  have hcyclic : IsCyclic Q := isCyclic_of_prime_card (by simpa only [pow_one] using hQ)
  have hmin : (Nat.card G).minFac = 2 := by rw [hG]; decide
  let hcentral := hcyclic.normalizer_le_centralizer hmin
  let K := (MonoidHom.transferSylow Q hcentral).ker
  have hK : Nat.card K = 105 :=
    (MonoidHom.ker_transferSylow_isComplement' Q hcentral).index_eq_card.symm.trans hindex
  obtain ⟨P, hPnormal, hP⟩ := exists_normal_seven_of_card_one_hundred_five hK
  let S : Sylow 7 K := Sylow.ofCard P (by rw [hP, hK]; decide +kernel)
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  refine ⟨P.map K.subtype, inferInstance, ?_⟩
  exact (Nat.card_congr (P.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv).symm.trans hP

/-- There are at most 360 isomorphism classes of groups of order 210. -/
theorem g_two_hundred_ten_le : g 210 ≤ 360 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 210} =
      {G : FiniteGrp.{0} | Nat.card G = 210 ∧ HasNormalPrime 7 G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_seven_of_card_two_hundred_ten h⟩, And.left⟩
  calc
    g 210 = gWith (HasNormalPrime 7) 210 := by
      unfold g gWith
      rw [horders]
    _ ≤ 30 * g 30 := normal_prime_classes_le 7 30 (by decide)
    _ ≤ 360 := Nat.mul_le_mul_left 30 g_thirty_le

/-- info: 'Erdos1160.g_two_hundred_ten_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_two_hundred_ten_le

end Erdos1160
