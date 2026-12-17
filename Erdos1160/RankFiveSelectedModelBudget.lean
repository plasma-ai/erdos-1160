module

public import Erdos1160.RankFiveOuterImageCount
public import Erdos1160.OrderSixteenOuterSubgroups
public import Erdos1160.OrderSixteenOuterCertificateThree
public import Erdos1160.OrderSixteenOuterCertificateFour
public import Erdos1160.OrderSixteenOuterCertificateFive

/-!
# Rank-five budget using the three largest nonabelian models
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- An outer subgroup certificate gives a single chart per listed subgroup. -/
theorem rank_five_model_extensions_le_of_sorted_outer_certificate (i : Fin 9)
    [OrderSixteenOuterData.SortedOuterCertificate i] :
    gWith (fun P => Nonempty (GroupExtension (OrderSixteenNonabelianModel i) P
      (Multiplicative (Fin 5 → ZMod 2)))) 512 ≤
      orderSixteenElementaryOuterCount i * orderSixteenNonabelianCenterCount i ^ 15 := by
  let N := OrderSixteenNonabelianModel i
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let F (p : OrderSixteenOuterData.Chart i) : Subgroup (OrderSixteenOuterData.Outer i) :=
    closure (Set.range (fun j => OrderSixteenOuterData.outerQuotient i
      (OrderSixteenOuterData.chartRep i p j)))
  have hF (H : Subgroup (OrderSixteenOuterData.Outer i)) (hsq : ∀ a : H, a ^ 2 = 1) :
      ∃ p, H = F p ∧ Nat.card H ≤ 8 := by
    have hsize := OrderSixteenOuterData.card_elementary_outer_le i H hsq
    obtain ⟨v, hv, hc, hH⟩ := exists_closure_fin_three_of_elementary_card_le_eight H hsq hsize
    obtain ⟨p, hp⟩ := OrderSixteenOuterData.outer_triple_chart_cover i v hv hc
    exact ⟨p, hH.symm.trans hp, hsize⟩
  have hcount := binary_five_extension_classes_le_of_outer_image_cover F hF
  rw [card_center_orderSixteenNonabelianModel i] at hcount
  exact hcount

private def modelChartBudget (i : Fin 9) : ℕ :=
  if i = 3 ∨ i = 4 ∨ i = 5 then orderSixteenElementaryOuterCount i
  else orderSixteenInvolutiveOuterCount i ^ 3

/-- Counting the three largest models by their elementary outer images gives
an order-512 rank-five nonabelian Frattini bound of 625,995,939,840. -/
theorem order512_rank_five_nonabelian_frattini_classes_le_selected_models :
    gWith RankFiveNonabelianFrattini 512 ≤ 625995939840 := by
  have h := order512_rank_five_nonabelian_frattini_classes_le_of_kernel_models
    OrderSixteenNonabelianModel (fun i => modelChartBudget i * orderSixteenNonabelianCenterCount i ^ 15)
    order_sixteen_nonabelian_models (fun i => by
      by_cases hi : i = 3 ∨ i = 4 ∨ i = 5
      · unfold modelChartBudget
        rw [ite_eq_left hi]
        rcases hi with hi | hi | hi <;> subst i <;>
          exact rank_five_model_extensions_le_of_sorted_outer_certificate _
      · have hcount := binary_five_extension_classes_le_of_involutive_outer_cover
          (OrderSixteenOuterData.involutiveRep i) (OrderSixteenOuterData.involutiveRep_cover i)
          (OrderSixteenOuterData.card_elementary_outer_le i)
        rw [card_center_orderSixteenNonabelianModel i] at hcount
        simpa only [modelChartBudget, ite_eq_right hi] using hcount)
  exact h.trans_eq (by decide +kernel)

/-- The selected-model bound contributes at most 3,129,979,699,200 classes
with normal Sylow two subgroup at order 1536. -/
theorem normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le_selected_models :
    gWith (HasNormalSylowTwoKernel RankFiveNonabelianFrattini) 1536 ≤ 3129979699200 := by
  exact normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le_five_mul.trans
    (Nat.mul_le_mul_left 5 order512_rank_five_nonabelian_frattini_classes_le_selected_models)

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le_selected_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order_1536_rank_five_nonabelian_frattini_le_selected_models
