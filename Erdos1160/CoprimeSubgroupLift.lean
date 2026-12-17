module

public import Mathlib.GroupTheory.GroupExtension.Defs
import all Erdos1160.SemidirectHallNormalizer

/-!
# Lifting coprime quotient subgroups
-/

public section

namespace GroupExtension

/-- A subgroup of the quotient lifts homomorphically when its order
is coprime to the order of the kernel. -/
theorem exists_subgroup_lift_of_coprime {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (H : Subgroup Q) (hcop : (Nat.card N).Coprime (Nat.card H)) :
    ∃ α : H →* E, ∀ h, S.rightHom (α h) = h.val := by
  obtain ⟨β, hβ⟩ := exists_homomorphic_section_of_coprime_card (preimageExtension S H) hcop
  refine ⟨(H.comap S.rightHom).subtype.comp β, fun h => ?_⟩
  exact congrArg Subtype.val (hβ h)

end GroupExtension

/-- info: 'GroupExtension.exists_subgroup_lift_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.exists_subgroup_lift_of_coprime
