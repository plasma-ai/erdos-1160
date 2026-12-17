module

public import Erdos1160.BinaryCoreCentralizerAction
public import Erdos1160.FrattiniSylowThree
public import Erdos1160.SolvableRadicalQuotient
import all Erdos1160.BinaryCoreCentralizerAction

/-! # Radical quotients as sections of the actual binary Frattini action -/

public section

namespace Erdos1160

/-- When the centralizer image is solvable, the whole radical quotient is a quotient
of a subgroup of the automorphism group of the binary core's Frattini quotient. -/
theorem exists_radical_quotient_section_of_solvable_binary_centralizer
    {G : Type} [Group G] [Finite G] (P : Sylow 2 G)
    (hW : Group.IsSolvable (binaryCoreCentralizerImage P)) :
    ∃ (I : Subgroup (MulAut (P.normalCore ⧸ frattini P.normalCore)))
      (π : I →* G ⧸ solvableRadical G), Function.Surjective π := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := P.normalCore
  have hK : IsPGroup 2 K := P.isPGroup'.to_le P.normalCore_le
  let : Group.IsNilpotent K := hK.isNilpotent
  obtain ⟨φ,hφ⟩ := exists_binary_core_outer_kernel P
  let ψ := outerFrattiniAction K hK
  let u := ψ.comp φ
  let : Group.IsSolvable φ.ker := by rw [hφ]; exact hW
  let : Finite (MulAut K) :=
    Finite.of_injective (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  let : Group.IsNilpotent ψ.ker := (isPGroup_ker_outerFrattiniAction hK).isNilpotent
  let i : φ.ker →* u.ker := Subgroup.inclusion (by
    intro x hx
    exact MonoidHom.mem_ker.mpr (show ψ (φ x) = 1 by rw [MonoidHom.mem_ker.mp hx,map_one]))
  let j : u.ker →* ψ.ker := (φ.comp u.ker.subtype).codRestrict ψ.ker
    (fun x => x.property)
  let : Group.IsSolvable u.ker := Group.isSolvable_of_ker_le_range i j (by
    intro x hx
    exact ⟨⟨x.val,MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))⟩,rfl⟩)
  let e := (QuotientGroup.quotientKerEquivRange u).symm
  let p := QuotientGroup.mk' (solvableRadical ((G ⧸ K) ⧸ u.ker))
  let z := (quotientSolvableRadicalEquiv u.ker).trans (quotientSolvableRadicalEquiv K)
  exact ⟨u.range,z.toMonoidHom.comp (p.comp e.toMonoidHom),
    z.surjective.comp ((QuotientGroup.mk'_surjective _).comp e.surjective)⟩

/-- The order of the radical quotient divides the actual binary linear group order. -/
theorem radical_quotient_card_dvd_glCard_of_solvable_binary_centralizer
    {G : Type} [Group G] [Finite G] (P : Sylow 2 G)
    (hW : Group.IsSolvable (binaryCoreCentralizerImage P)) :
    Nat.card (G ⧸ solvableRadical G) ∣ Higman.glCard (Group.rank P.normalCore) := by
  obtain ⟨I,π,hπ⟩ := exists_radical_quotient_section_of_solvable_binary_centralizer P hW
  rw [←card_mulAut_frattini_quotient_eq_glCard (P.isPGroup'.to_le P.normalCore_le)]
  exact (Subgroup.card_dvd_of_surjective hπ).trans I.card_subgroup_dvd_card

end Erdos1160

/-- info: 'Erdos1160.radical_quotient_card_dvd_glCard_of_solvable_binary_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.radical_quotient_card_dvd_glCard_of_solvable_binary_centralizer
