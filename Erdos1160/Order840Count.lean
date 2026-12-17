module

public import Erdos1160.Order840Sylow

import all Erdos1160.Order336ExtensionCount
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderOneTwentySharp
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.SylowCore
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The group count at order 840

Each group has a normal Sylow five or seven subgroup. Restricting
complement actions bounds the number of groups in each family.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem card_order168_actions_on_five_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 168) :
    Nat.card (Q →* MulAut (CyclicPrime 5)) ≤ 8 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let C := CyclicPrime 5
  have hC : Nat.card C = 5 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : IsCyclic C := isCyclic_of_prime_card hC
  have hAut : Nat.card (MulAut C) = 4 := by rw [IsCyclic.card_mulAut, hC]; decide
  let : IsCyclic (MulAut C) :=
    (IsCyclic.mulAutMulEquiv C).isCyclic.mpr (by rw [hC]; exact ZMod.isCyclic_units_prime (by decide))
  let : CommGroup (MulAut C) := IsCyclic.commGroup
  let P : Sylow 2 Q := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 21) hQ (by decide)
  have hcop : (P : Subgroup Q).index.Coprime (Nat.card (MulAut C)) := by rw [hi, hAut]; decide
  let : Finite (MulAut C) := Finite.of_injective
    (fun f : MulAut C => (f : C → C)) DFunLike.coe_injective
  let : Finite (P →* MulAut C) := Finite.of_injective
    (fun f : P →* MulAut C => (f : P → MulAut C)) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective _ (coprime_restriction_injective _ hcop)).trans
    ((card_actions_on_prime_le 5 P).trans_eq hP)

private theorem normal_five_order840_classes_le : gWith (HasNormalPrime 5) 840 ≤ 11200 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (normal_prime_classes_le_of_actions_le 5 168 8 (by decide)
    card_order168_actions_on_five_le).trans
    (Nat.mul_le_mul_left 8 g_one_hundred_sixty_eight_le_1400)

private theorem normal_seven_order840_classes_le : gWith (HasNormalPrime 7) 840 ≤ 1152 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  refine (normal_prime_classes_le_of_actions_le 7 120 24 (by decide) ?_).trans
    (Nat.mul_le_mul_left 24 g_one_hundred_twenty_le_forty_eight)
  intro Q hQ
  let P : Sylow 5 Q := default
  obtain ⟨hc, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 24) hQ (by decide)
  have hcop : (Nat.card P).Coprime (7 - 1) := by rw [hc]; decide
  exact (card_actions_on_prime_le_index_of_coprime 7 (P : Subgroup Q) hcop).trans_eq hi

/-- At most 12,352 isomorphism classes of groups have order 840. -/
theorem order840_le : g 840 ≤ 12352 := by
  let A := classesWith (HasNormalPrime 5) 840
  let B := classesWith (HasNormalPrime 7) 840
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 840} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order840_normal_five_or_seven G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add normal_five_order840_classes_le normal_seven_order840_classes_le

end Erdos1160

/-- info: 'Erdos1160.order840_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order840_le
