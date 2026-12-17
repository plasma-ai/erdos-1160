module

public import Erdos1160.Classes

import Erdos1160.CyclicNineEightActionOrbits
import all Erdos1160.OrderSeventyTwoNormal
import Erdos1160.TernaryEightActionFusion

/-!
# Groups of order seventy-two with a normal Sylow three subgroup

The order-nine kernel is cyclic or elementary abelian. For each kernel,
a chart of complement actions gives a finite list of group models.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

/-- At most forty-two isomorphism classes of groups of order seventy-two
have a normal subgroup of order nine. -/
theorem gWith_normal_nine_seventy_two_le_forty_two :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 72 ≤ 42 := by
  obtain ⟨repC, hC⟩ := exists_representatives_cyclic_nine_eight_actions
  obtain ⟨repE, hE⟩ := exists_representatives_ternary_plane_eight_action_orbits
  let model : Fin 12 ⊕ Fin 30 → FiniteGrp.{0} := Sum.elim repC repE
  let P (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hcover : classesWith P 72 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, N, hn, hN⟩, rfl⟩
    let : N.Normal := hn
    rcases normal_nine_models_seventy_two G hG N hN with ⟨i, φ, ⟨e⟩⟩ | ⟨i, φ, ⟨e⟩⟩
    · obtain ⟨r, ⟨f⟩⟩ := hC i φ
      exact ⟨Sum.inl r, ((cls_eq_iff G _).mpr ⟨e.trans f⟩).symm⟩
    · obtain ⟨r, ⟨f⟩⟩ := hE i φ
      exact ⟨Sum.inr r, ((cls_eq_iff G _).mpr ⟨e.trans f⟩).symm⟩
  change (classesWith P 72).ncard ≤ 42
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Fin 12 ⊕ Fin 30) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 42 := by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]

/--
info: 'Erdos1160.gWith_normal_nine_seventy_two_le_forty_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_nine_seventy_two_le_forty_two

end Erdos1160
