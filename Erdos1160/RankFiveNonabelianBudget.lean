module

public import Erdos1160.RankFiveSelectedModelBudget
public import Erdos1160.OrderSixteenOuterCertificateSmall
import Mathlib.Tactic.FinCases

/-!
# Rank-five nonabelian Frattini budget at order 1536

The nine nonabelian Frattini models each contribute one central-fibre
chart per elementary outer image. The rank-five automorphism bound
allows at most five order-three complement actions for each kernel.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 115,964,510,208 rank-five groups of order 512 with
nonabelian Frattini subgroup. -/
theorem order512_rank_five_nonabelian_frattini_classes_le :
    gWith RankFiveNonabelianFrattini 512 ≤ 115964510208 := by
  have h := order512_rank_five_nonabelian_frattini_classes_le_of_kernel_models
    OrderSixteenNonabelianModel (fun i =>
      orderSixteenElementaryOuterCount i * orderSixteenNonabelianCenterCount i ^ 15)
    order_sixteen_nonabelian_models (fun i => by
      fin_cases i
      · exact rank_five_model_extensions_le_of_sorted_outer_certificate 0
      · exact rank_five_model_extensions_le_of_sorted_outer_certificate 1
      · exact rank_five_model_extensions_le_of_sorted_outer_certificate 2
      · exact rank_five_model_extensions_le_of_sorted_outer_certificate 3
      · exact rank_five_model_extensions_le_of_sorted_outer_certificate 4
      · exact rank_five_model_extensions_le_of_sorted_outer_certificate 5
      · exact rank_five_model_extensions_le_of_sorted_outer_certificate 6
      · exact rank_five_model_extensions_le_of_sorted_outer_certificate 7
      · exact rank_five_model_extensions_le_of_sorted_outer_certificate 8)
  exact h.trans_eq (by decide +kernel)

/-- Rank-five nonabelian Frattini kernels contribute at most 579,822,551,040
classes at order 1536 with normal Sylow two subgroup. -/
theorem normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le :
    gWith (HasNormalSylowTwoKernel RankFiveNonabelianFrattini) 1536 ≤ 579822551040 := by
  exact normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le_five_mul.trans
    (Nat.mul_le_mul_left 5 order512_rank_five_nonabelian_frattini_classes_le)

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le
