module

public import Erdos1160.Order1040ProperDivisorSolvable

import Erdos1160.Order1040CentralInvolution
import Erdos1160.Order1040InvolutionBudget

/-!
# Solvability of groups of order 1040
-/

@[expose] public section

namespace Erdos1160

private theorem order1040_not_simple {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 1040) : ¬ IsSimpleGroup G := by
  intro hs
  let : IsSimpleGroup G := hs
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let Q : Sylow 5 G := default
  have hQ := (sylowFive_card_index_of_order1040 hG Q).1
  have hN := order1040_simple_card_normalizer_five hG Q
  obtain ⟨hsize, y, hy, _, hyC, huniq⟩ := order1040_involution_budget hG Q
  obtain ⟨hD, hout⟩ :=
    (card_noncentralizing_normalizer_involution_le_twenty (Q : Subgroup G) hQ hN).2 hsize
  exact order1040_false_of_unique_centralizing_involution hG Q hN hD hy
    (fun x hx ho => huniq x ho hx) hyC hout

/-- Every group of order 1040 is solvable. -/
theorem order1040_isSolvable {G : Type} [Group G] [Finite G] (hG : Nat.card G = 1040) :
    Group.IsSolvable G :=
  isSolvable_of_card_order1040_of_not_simple hG (order1040_not_simple hG)

/-- No nonsolvable group contributes to the count at order 1040. -/
theorem gWith_order1040_nonsolvable_eq_zero :
    gWith (fun G => ¬ Group.IsSolvable G) 1040 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 1040 ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hns⟩
    exact hns (order1040_isSolvable hG)
  simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.order1040_isSolvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1040_isSolvable

/-- info: 'Erdos1160.gWith_order1040_nonsolvable_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1040_nonsolvable_eq_zero
