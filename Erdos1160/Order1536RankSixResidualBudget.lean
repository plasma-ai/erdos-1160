module

public import Erdos1160.Order1536NoncentralFrattiniReduction
public import Erdos1160.Order1536NoncentralRankSeven
public import Erdos1160.Order1536RankSixAbelianBudget

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The order-1536 groups whose Sylow two subgroup has noncentral Frattini
subgroup and generator rank at most five. -/
def RankFiveOrLowerNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  2 ≤ Group.rank P ∧ Group.rank P ≤ 5 ∧ ¬ frattini P ≤ center P

/-- The verified normal Sylow two families debit the same absolute budget
regardless of which method is used for the remaining two families. -/
theorem order1536_normal_sylow_two_le_of_two_residual_bounds (A B : ℕ)
    (hA : gWith (HasNormalSylowTwoKernel RankSixResidualFrattini) 1536 ≤ A)
    (hB : gWith (HasNormalSylowTwoKernel RankFiveOrLowerNoncentralFrattini) 1536 ≤ B) :
    gWith HasNormalSylowTwo 1536 ≤ 6816943925907 + A + B := by
  calc
    _ ≤ 4689236421267 + gWith (HasNormalSylowTwoKernel (fun P =>
        2 ≤ Group.rank P ∧ Group.rank P ≤ 7 ∧ ¬ frattini P ≤ center P)) 1536 :=
      by simpa only [and_assoc] using normal_sylow_two_order1536_le_noncentral_frattini_budget
    _ ≤ 4689236421267 + (1408749273088 + gWith (HasNormalSylowTwoKernel (fun P =>
        2 ≤ Group.rank P ∧ Group.rank P ≤ 6 ∧ ¬ frattini P ≤ center P)) 1536) :=
      Nat.add_le_add_left order1536_normal_sylow_two_noncentral_le_rank_six_add _
    _ ≤ 4689236421267 + (1408749273088 +
        (gWith (HasNormalSylowTwoKernel RankSixNoncentralFrattini) 1536 +
          gWith (HasNormalSylowTwoKernel RankFiveOrLowerNoncentralFrattini) 1536)) :=
      Nat.add_le_add_left (Nat.add_le_add_left
        (normal_sylow_two_noncentral_frattini_rank_split 1536 6) _) _
    _ ≤ 4689236421267 + (1408749273088 + (718958231552 + A + B)) :=
      Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add (normal_sylow_two_order1536_rank_six_le_of_residual_frattini.trans
          (Nat.add_le_add_left hA _)) hB) _) _
    _ = _ := by omega

end Erdos1160

/-- info: 'Erdos1160.order1536_normal_sylow_two_le_of_two_residual_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_normal_sylow_two_le_of_two_residual_bounds
