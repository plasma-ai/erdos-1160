module

public import Erdos1160.Order24576RankReduction
public import Erdos1160.Order24576WeightedMixedCount
public import Erdos1160.SparseSquareQuotientDescendants
import Erdos1160.FrattiniIndexTwoExtensionCount
import Erdos1160.OrderSixtyFourFrattiniInverters

@[expose] public section

open Subgroup

namespace Erdos1160

/-- A rank-five group with third layer eight and no same-Frattini parent
lifts from a square-basis quotient with at most twenty free entries. -/
theorem order8192_exceptional_le : gWith Order8192Exceptional 8192 ≤ 2 ^ 140 := by
  apply le_trans ?_ (rank_five_sparse_descendants_le 3)
  apply Higman.gWith_le_of_order_cover
  rintro G hG ⟨⟨hr, hs⟩, hn⟩
  refine ⟨hr,hs,?_⟩
  intro H hi hm
  have hH : Nat.card H = 4096 := by
    have h := H.card_mul_index
    rw [hi,hG] at h
    omega
  have hf : Nat.card (frattini H) = 2 ^ (13 - Group.rank G) :=
    (Nat.card_congr ((frattini H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).trans
      (hm ▸ (card_frattini_of_two_pow_card (n := 13) hG).2)
  obtain ⟨hle, he⟩ := card_frattini_of_two_pow_card (n := 12) hH
  have hsub := Nat.pow_right_injective (by decide : 1 < 2) (he.symm.trans hf)
  exact hn ⟨FiniteGrp.of H, hH, by change Group.rank H + 1 = 5; omega, H, hi, hm, ⟨MulEquiv.refl H⟩⟩

/-- A mixed Sylow estimate can be substituted directly in the full row. -/
theorem order24576_count_le_of_mixed (M : ℕ)
    (hm : gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 24576 ≤ M) :
    g 24576 ≤ M + 5241634941015511442420172864448556004629212661 :=
  order24576_count_le_of_mixed_and_exceptional M hm order8192_exceptional_le

/-- All isomorphism classes of order 24576 are counted by the two normal
Sylow families and the mixed core families. -/
theorem order24576_count_le : g 24576 ≤ 13257553630957964722663143679828814372996312565 :=
  (order24576_count_le_of_mixed _ order24576_mixed_sylow_weighted_le).trans_eq (by decide)

end Erdos1160

/-- info: 'Erdos1160.order24576_count_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order24576_count_le
