module

public import Erdos1160.OrderSixtyFourColumnActions
public import Erdos1160.OrderSixtyFourColumnCompleteness
public import Erdos1160.OrderSixtyFourLowRankCover

/-!
# The middle generator ranks at order sixty-four

The checked echelon and automorphism data supply the two hypotheses of the
forward cover.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem order64_forward_moves : OrderSixtyFourForwardMoves := by
  intro i g x y hg hxy c hc hx
  let x' : Fin (2 ^ (order64CocycleChart i).basis.length) :=
    ⟨x.val, by
      rw [← order64OrbitChart_state_count i]
      exact x.isLt⟩
  let y' : Fin (2 ^ (order64CocycleChart i).basis.length) :=
    ⟨y.val, by
      rw [← order64OrbitChart_state_count i]
      exact y.isLt⟩
  obtain ⟨c', hc', hn', he', a, u, ht⟩ := order64CocycleStep i g hg x' y' hxy hc hx.2 hx.1
  exact ⟨c', hc', ⟨he', hn'⟩, a, u, ht⟩

/-- The rank-two, rank-three, and rank-four counts follow from the checked
covers of normalized central extensions. -/
theorem order_sixty_four_middle_rank_caps :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 64 ≤ 205 ∧
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 64 ≤ 717 ∧
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 64 ≤ 137 :=
  order_sixty_four_middle_rank_caps_of_forward_moves
    (fun i _ hc hn => order64CocycleComplete i hc hn) order64_forward_moves

end Erdos1160

/-- info: 'Erdos1160.order_sixty_four_middle_rank_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_sixty_four_middle_rank_caps
