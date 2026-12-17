module

public import Erdos1160.OrderThreeHundredSixtyRegularCount
public import Erdos1160.OrderThreeHundredSixtySimpleSylow
public import Erdos1160.OrderThreeHundredSixtySimpleSylowThree

/-!
# Simple groups of order 360

The ten-point Sylow three action, with regular action on the nine points
away from the chosen Sylow subgroup, supplies the permutation model.
-/

@[expose] public section

namespace Erdos1160

/-- The normalizer charts cover the simple groups of order 360. -/
theorem order_three_hundred_sixty_simple_classes_le :
    gWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 360 ≤ 5040000 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcover : classesWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 360 ⊆
      classesWith HasRegularSylowThreeDegreeTen 360 := by
    rintro _ ⟨G, ⟨hG, hGsimple⟩, rfl⟩
    let : IsSimpleGroup G := hGsimple
    have h3 := order_three_hundred_sixty_simple_card_sylow_three hG
    have hIndex := order_three_hundred_sixty_simple_index_ge_six hG
    refine ⟨G, ⟨hG, hGsimple, h3, fun P => ?_⟩, rfl⟩
    exact exists_sylow_three_regular_label_of_order_three_hundred_sixty hG h3
      (fun hx hp hq => order_three_hundred_sixty_simple_sylow_three_ti hG hIndex hx hp hq) P
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    order_three_hundred_sixty_regular_sylow_three_classes_le

end Erdos1160

/-- info: 'Erdos1160.order_three_hundred_sixty_simple_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_hundred_sixty_simple_classes_le
