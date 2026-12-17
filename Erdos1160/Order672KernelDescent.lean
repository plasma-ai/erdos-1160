module

public import Erdos1160.NormalPrime
public import Mathlib.Data.ZMod.Basic

import Erdos1160.OrderFourAndSix
import all Erdos1160.OrderSixtySimpleOrNormalFive
import Erdos1160.OrderTwelveCharacteristic
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Small normal kernels in the Sylow seven action at order 672
-/

@[expose] public section

namespace Erdos1160

private theorem order672_of_normal_four
    (G : FiniteGrp.{0}) (K : Subgroup G) [K.Normal] (hK : Nat.card K = 4) :
    HasNormalPrime 2 G ∨ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4 ∧
      Nonempty (N ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  rcases order_four_models K hK with h | h
  · obtain ⟨e⟩ := h
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : IsCyclic K := e.isCyclic.mpr inferInstance
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (by rw [hK]; decide)
    let R := Subgroup.zpowers x
    have hR : Nat.card R = 2 := (Nat.card_zpowers x).trans hx
    let : R.Characteristic := Subgroup.characteristic_iff_map_eq.mpr fun a =>
      IsCyclic.subgroup_eq_iff_card_eq.mpr (Subgroup.card_map_of_injective a.injective)
    exact Or.inl ⟨R.map K.subtype, inferInstance, (Subgroup.card_subtype K R).trans hR⟩
  · exact Or.inr ⟨K, inferInstance, hK, h⟩

/-- The possible small normal kernels yield a normal subgroup of prime order
or a normal Klein four subgroup. -/
theorem order672_small_normal_kernel_cases
    (G : FiniteGrp.{0}) (K : Subgroup G) [K.Normal]
    (hK : Nat.card K = 2 ∨ Nat.card K = 4 ∨ Nat.card K = 6 ∨ Nat.card K = 12) :
    HasNormalPrime 2 G ∨ HasNormalPrime 3 G ∨
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4 ∧
        Nonempty (N ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  rcases hK with hK | hK | hK | hK
  · exact Or.inl ⟨K, inferInstance, hK⟩
  · rcases order672_of_normal_four G K hK with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · obtain ⟨R, hRc, hR⟩ := exists_characteristic_three_of_card_six hK
    let : R.Characteristic := hRc
    exact Or.inr (Or.inl ⟨R.map K.subtype, inferInstance, (Subgroup.card_subtype K R).trans hR⟩)
  · obtain ⟨R, hRc, hR⟩ := exists_characteristic_three_or_four_of_card_twelve hK
    let : R.Characteristic := hRc
    let N := R.map K.subtype
    let : N.Normal := inferInstance
    have hN : Nat.card N = Nat.card R := Subgroup.card_subtype K R
    rcases hR with hR | hR
    · exact Or.inr (Or.inl ⟨N, inferInstance, hN.trans hR⟩)
    · rcases order672_of_normal_four G N (hN.trans hR) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

end Erdos1160

/-- info: 'Erdos1160.order672_small_normal_kernel_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order672_small_normal_kernel_cases
