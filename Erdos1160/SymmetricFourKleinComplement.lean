module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# The Klein four subgroup of the symmetric group on four letters

The normal Klein four subgroup acts regularly on the four letters, so it
has a point stabilizer as a complement.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The Klein four subgroup viewed inside the symmetric group on four letters. -/
def symmetricFourKlein : Subgroup (Equiv.Perm (Fin 4)) :=
  (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype

private theorem card_perm_four : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_perm, Nat.card_fin]
  decide

/-- The Klein four subgroup inside the symmetric group has order four. -/
theorem symmetric_four_klein_card : Nat.card symmetricFourKlein = 4 := by
  change Nat.card ((alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype) = 4
  rw [Subgroup.card_map_of_injective (alternatingGroup (Fin 4)).subtype_injective]
  exact alternatingGroup.kleinFour_card_of_card_eq_four (by simp)

/-- The Klein four subgroup is normal in the full symmetric group. -/
theorem symmetric_four_klein_normal : symmetricFourKlein.Normal := by
  let : (alternatingGroup.kleinFour (Fin 4)).Characteristic :=
    alternatingGroup.characteristic_kleinFour (by simp)
  change ((alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype).Normal
  infer_instance

/-- Every homomorphism to a commutative group kills the Klein four subgroup. -/
theorem symmetric_four_klein_le_ker_of_commutative {D : Type*} [Group D] [IsMulCommutative D]
    (f : Equiv.Perm (Fin 4) →* D) : symmetricFourKlein ≤ f.ker := by
  apply (Subgroup.map_eq_bot_iff symmetricFourKlein).mp
  rw [symmetricFourKlein, alternatingGroup.kleinFour_eq_commutator (by simp),
    Subgroup.map_map, commutator_def, Subgroup.map_commutator]
  exact le_antisymm ((Subgroup.commutator_mono le_top le_top).trans (commutator_eq_bot D).le) bot_le

/-- The stabilizer of the first letter has order six. -/
theorem symmetric_four_point_stabilizer_card :
    Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)) = 6 := by
  let : MulAction.IsPretransitive (Equiv.Perm (Fin 4)) (Fin 4) :=
    ⟨fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩
  let H := MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)
  have hindex : H.index = 4 := by
    simpa only [Nat.card_fin] using
      MulAction.index_stabilizer_of_transitive (Equiv.Perm (Fin 4)) (0 : Fin 4)
  have h := H.card_mul_index
  rw [hindex, card_perm_four] at h
  change Nat.card H = 6
  omega

/-- The point stabilizer in the symmetric group complements its Klein four subgroup. -/
theorem symmetric_four_klein_isComplement'_point_stabilizer :
    symmetricFourKlein.IsComplement' (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)) := by
  apply Subgroup.isComplement'_of_card_mul_and_disjoint
  · rw [symmetric_four_klein_card, symmetric_four_point_stabilizer_card, card_perm_four]
  · rw [Subgroup.disjoint_def]
    intro p hp hfix
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hp
    have hcases : v = 1 ∨ (v : Equiv.Perm (Fin 4)).cycleType = {2, 2} := by
      have hm : v ∈ (alternatingGroup.kleinFour (Fin 4) : Set (alternatingGroup (Fin 4))) := hv
      rw [alternatingGroup.coe_kleinFour_of_card_eq_four (by simp)] at hm
      exact hm
    rcases hcases with hv | hv
    · rw [hv, map_one]
    · have hc : (v : Equiv.Perm (Fin 4)).support.card = Fintype.card (Fin 4) := by
        rw [← Equiv.Perm.sum_cycleType, hv, Fintype.card_fin]
        decide
      have hs := (Finset.card_eq_iff_eq_univ _).mp hc
      have hmem : (0 : Fin 4) ∈ (v : Equiv.Perm (Fin 4)).support := hs.symm ▸ Finset.mem_univ _
      exact ((Equiv.Perm.mem_support.mp hmem) (MulAction.mem_stabilizer_iff.mp hfix)).elim

/-- info: 'Erdos1160.symmetric_four_klein_isComplement'_point_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symmetric_four_klein_isComplement'_point_stabilizer

end Erdos1160
