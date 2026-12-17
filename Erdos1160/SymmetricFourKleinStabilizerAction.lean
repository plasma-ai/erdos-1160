module

public import Erdos1160.SymmetricFourKleinComplement
public import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The point stabilizer in the symmetric group on four letters acts
faithfully by conjugation on the Klein four subgroup. -/
theorem symmetric_four_point_stabilizer_conj_klein_injective :
    letI : symmetricFourKlein.Normal := symmetric_four_klein_normal
    Function.Injective ((MulAut.conjNormal (H := symmetricFourKlein)).comp
      (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)).subtype) := by
  let T := MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)
  have hcomp : symmetricFourKlein.IsComplement' T :=
    symmetric_four_klein_isComplement'_point_stabilizer
  have hfix (t : T) : t.val (0 : Fin 4) = 0 := MulAction.mem_stabilizer_iff.mp t.property
  have hfixInv (t : T) : t.val⁻¹ (0 : Fin 4) = 0 := hfix t⁻¹
  intro a b hab
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨⟨l, t⟩, hlt⟩ :=
    ((Subgroup.isComplement_iff_bijective symmetricFourKlein T).mp hcomp).surjective
      (Equiv.swap (0 : Fin 4) x)
  have hlx : l.val (0 : Fin 4) = x := by
    have he := congrArg (fun p : Equiv.Perm (Fin 4) => p 0) hlt
    simpa only [Equiv.Perm.mul_apply, hfix, Equiv.swap_apply_left] using he
  have he := congrArg (fun u : MulAut symmetricFourKlein => (u l).val (0 : Fin 4)) hab
  change a.val (l.val (a.val⁻¹ (0 : Fin 4))) = b.val (l.val (b.val⁻¹ (0 : Fin 4))) at he
  rwa [hfixInv, hfixInv, hlx] at he

/--
info: 'Erdos1160.symmetric_four_point_stabilizer_conj_klein_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms symmetric_four_point_stabilizer_conj_klein_injective

end Erdos1160
