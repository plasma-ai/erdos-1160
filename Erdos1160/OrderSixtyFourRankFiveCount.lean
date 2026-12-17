module

public import Erdos1160.BinaryQuadraticFive
public import Erdos1160.OrderSixtyFourHighRank

/-!
# Rank-five order-sixty-four groups

The seven nonzero binary quadratic models cover the rank-five family.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- At most seven order-sixty-four classes have generator rank five. -/
theorem g_sixty_four_rank_five_le_seven :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 5) 64 ≤ 7 := by
  obtain ⟨b, hb⟩ := Higman.exists_seven_rank_five_higman_models
  let c (i : Fin 7) := cls (FiniteGrp.of (Higman.HG (b i)))
  have hsub : classesWith (fun G : FiniteGrp.{0} => Group.rank G = 5) 64 ⊆ Set.range c := by
    rintro _ ⟨G, ⟨hG, hrank⟩, rfl⟩
    obtain ⟨d, hd, ⟨e⟩⟩ := order_sixty_four_rank_five_higman hG hrank
    obtain ⟨i, ⟨u⟩⟩ := hb d hd
    exact ⟨i, (cls_eq_iff _ _).2 ⟨u.trans e⟩⟩
  calc
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 5) 64 ≤ (Set.range c).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range c)
    _ ≤ Nat.card (Fin 7) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 7 := Nat.card_fin 7

end Erdos1160

/-- info: 'Erdos1160.g_sixty_four_rank_five_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_sixty_four_rank_five_le_seven
