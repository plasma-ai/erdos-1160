module

public import Erdos1160.Order24864SimpleCover
public import Erdos1160.Classes

/-! # The simple group count at order 24864 -/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.SeedFifteen

open Order24864

theorem gWith_order24864_simple_le :
    gWith (fun G => IsSimpleGroup G) 24864 ≤ 307399553889444303077449099743285215232000000 := by
  let T := {s : Perm BlockPoints // IsPairMover (![1,0,3,2]) s}
  let model (s : T) := cls (FiniteGrp.of ↥(markedPrime ⊔ zpowers s.val))
  have hsub : classesWith (fun G => IsSimpleGroup G) 24864 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hc,hs⟩, rfl⟩
    let : IsSimpleGroup G := hs
    obtain ⟨s,hm,he⟩ := exists_simple_cover G hc
    exact ⟨⟨s,hm⟩, ((cls_eq_iff G _).mpr he).symm⟩
  exact (Set.ncard_le_ncard hsub (Set.finite_range model)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
      (card_pairMovers (![1,0,3,2])))

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.gWith_order24864_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order24864_simple_le
