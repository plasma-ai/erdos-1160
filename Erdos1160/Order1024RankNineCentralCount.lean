module

public import Erdos1160.CentralFrattiniRankCount
public import Erdos1160.DyadicThreeCarry
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order6144PositiveQuotientCount
import Erdos1160.OrderSixtyFourFrattiniInverters
import Erdos1160.ThirdLayerCommutatorPairing

public section

namespace Erdos1160

/-- A rank-nine group of order 1024 has a central Frattini subgroup of order two. -/
theorem order1024_rank_nine_central_classes_le :
    gWith (fun N => Group.rank N = 9) 1024 ≤ 8439200 := by
  have h := Higman.gWith_le_of_order_cover (n := 1024)
    (P := fun N => Group.rank N = 9)
    (Q := fun N => Group.rank N = 9 ∧ frattini N ≤ Subgroup.center N) (by
      intro N hN hr
      have hΦ := (card_frattini_of_two_pow_card (n := 10) hN).2
      rw [hr] at hΦ
      exact ⟨hr, normal_card_two_le_center _ hΦ⟩)
  exact h.trans ((central_frattini_rank_classes_le 10 9 (by decide)).trans_eq (by decide +kernel))

/-- The ternary direct-product count at order 6144 bounds binary kernels of order 2048. -/
theorem order2048_classes_le_of_order6144 : g 2048 ≤ 2131693436678813890783801344 := by
  have h := (two_mul_g_two_pow_le_g_three_mul_two_pow (a := 11) (by decide)).trans
    order6144_positive_quotient_count_le
  change 2 * g 2048 ≤ _ at h
  omega

end Erdos1160
