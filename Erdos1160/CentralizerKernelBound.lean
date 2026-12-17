module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Bounding a centralizer using a quotient

Restrict a homomorphism to the centralizer. Its image is contained in the
whole image, and its kernel consists of the centralizing elements in the
original kernel.
-/

@[expose] public section

namespace Erdos1160

/-- A centralizer has cardinality at most the order of the homomorphism image
times the number of centralizing elements in the kernel. -/
theorem card_centralizer_le_card_range_mul_card_subgroupOf_ker
    {G Q : Type*} [Group G] [Group Q] [Finite G] (π : G →* Q) (f : G) :
    Nat.card (Subgroup.centralizer ({f} : Set G)) ≤
      Nat.card π.range * Nat.card ((Subgroup.centralizer ({f} : Set G)).subgroupOf π.ker) := by
  let C := Subgroup.centralizer ({f} : Set G)
  let e : π.ker.subgroupOf C ≃ C.subgroupOf π.ker :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Finite π.range := Finite.of_surjective _ π.rangeRestrict_surjective
  calc
    Nat.card C = Nat.card (π.ker.subgroupOf C) * Nat.card (C.map π) := by
      rw [← Subgroup.relIndex_ker C π]
      exact (Subgroup.card_mul_index _).symm
    _ = Nat.card (C.map π) * Nat.card (C.subgroupOf π.ker) := by
      rw [Nat.card_congr e, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (Subgroup.card_le_of_le (Subgroup.map_le_range π C))

end Erdos1160

/-- info: 'Erdos1160.card_centralizer_le_card_range_mul_card_subgroupOf_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_centralizer_le_card_range_mul_card_subgroupOf_ker
