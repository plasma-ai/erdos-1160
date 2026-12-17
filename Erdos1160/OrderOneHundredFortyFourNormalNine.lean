module

public import Erdos1160.Classes
import all Erdos1160.Order144NormalNine
import Erdos1160.ConjugateTupleActionCount
import Erdos1160.ConjugateTupleOrbitEquiv
import Erdos1160.TernaryPlaneAutEquiv
import Erdos1160.TernarySylowTwoTripleOrbits

@[expose] public section

open CategoryTheory
open scoped MatrixGroups

namespace Erdos1160

/-- At most twelve thousand groups of order 144, up to isomorphism, have a
normal Sylow three subgroup. -/
theorem gWith_normal_nine_one_hundred_forty_four_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 144 ≤ 12000 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, _, hsq, horbit⟩ := exists_sylow_two_ternary_two_triple_orbits
  let e : GL (Fin 2) (ZMod 3) ≃* MulAut Plane := ternaryPlaneAutEquiv
  let T : Sylow 2 (MulAut Plane) := S.mapSurjective (f := e.toMonoidHom) e.surjective
  let eT : S ≃* T := S.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective
  have he (s : S) : s ^ 2 = 1 ↔ (eT s) ^ 2 = 1 := by
    rw [← map_pow, ← eT.map_one, eT.injective.eq_iff]
  have hT : Nat.card {s : T // s ^ 2 = 1} ≤ 6 :=
    ((Nat.card_congr (eT.toEquiv.subtypeEquiv he)).symm.trans hsq).le
  have hOrb : Nat.card (MulAction.orbitRel.Quotient (ConjAct T) (Fin 3 → T)) ≤ 736 :=
    ((card_conj_tuple_orbits_congr eT 3).symm.trans horbit).le
  refine normal_nine_order144_bound_of_plane_splits (fun P hP hrank => ?_)
    (binary_four_plane_splits_le T hT)
  exact fixed_hall_action_classes_le_of_conj_tuple_orbits Plane P 144 4 hP hrank T hOrb

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_nine_one_hundred_forty_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_nine_one_hundred_forty_four_le
