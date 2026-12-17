module

public import Erdos1160.RankFivePointwiseRotationMark
public import Erdos1160.RankFiveSixteenFixedFrattini
import Erdos1160.RankFiveFrattiniLangLifts
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.OrderEightEncoding
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Order-256 kernels whose rotation fixes the Frattini subgroup

The five order-eight kernel models and the marked Lang lifts bound the
number of rank-five kernels in this sixteen-fixed family.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- Rank-five kernels admitting the specified c16 rotation profile. -/
def RankFiveSixteenFixedKernel (c : ℕ) (N : FiniteGrp.{0}) : Prop :=
  Group.rank N = 5 ∧ ∃ a : MulAut N, orderOf a = 3 ∧ SixteenFixedFrattiniRotation c a

private theorem rank_five_pointwise_chart_cover (N : FiniteGrp.{0}) (hN : Nat.card N = 256)
    (h : RankFiveSixteenFixedKernel 8 N) :
    ∃ i : Fin 5, RankFivePointwiseRotationChart (OrderEightParent i) N := by
  obtain ⟨hr, a, ha, hF, hΦfixed⟩ := h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hΦ := card_frattini_order256_rank_five hN hr
  have hpoint := pointwise_frattini_of_fixedCard_eq a (hΦfixed.trans hΦ.symm)
  obtain ⟨e₀⟩ := frattini_binary_coordinates hp
  let e : (N ⧸ frattini N) ≃* RankFivePointwiseQuotient := by
    change (N ⧸ frattini N) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hr]
    exact e₀
  have hm : Module.finrank (ZMod 2) (ternaryMoving
      (binaryMulAutLinearEquiv (Fin 5 → ZMod 2) (MulAut.congr e (frattiniQuotientMulAut N a)))) = 4 := by
    rcases rank_five_sixteen_fixed_frattini_profiles hN a ha hF e with h | h
    · exact h.2.2
    · exact (by decide : (8 : ℕ) ≠ 2) (hΦfixed.symm.trans h.1) |>.elim
  obtain ⟨e', f, x, _, hnorm, hcomm, hfixcomm, hMark⟩ :=
    exists_frattini_rank_five_lang_lifts hp a ha hpoint e hm
  obtain ⟨i, ⟨u⟩⟩ := order_eight_encoded_models (frattini N) hΦ
  let S := changeKernel u.symm (extensionOfQuotient (frattini N) e')
  have hS (k : OrderEightParent i) : S.inl k = ((u.symm k : frattini N) : N) := rfl
  have hbij : Function.Bijective
      (elementaryExtensionWord S ![f, x 0, a (x 0), x 1, a (x 1)]) :=
    elementaryExtensionWord_bijective_of_binary_lifts S _ hMark
  refine ⟨i, rank_five_pointwise_rotation_chart_of_lifts N S a f (x 0) (x 1)
    (fun k => hpoint (u.symm k)) ?_ ?_ (hfixcomm 0) (hfixcomm 1) (hnorm 0) (hnorm 1) hbij⟩
  · intro k
    rw [hS]
    exact hcomm 0 (u.symm k)
  · intro k
    rw [hS]
    exact hcomm 1 (u.symm k)

/-- The rotation-fixed Frattini profile gives at most 83886080 rank-five
kernel classes. -/
theorem order256_rank_five_pointwise_sixteen_fixed_kernel_le :
    gWith (RankFiveSixteenFixedKernel 8) 256 ≤ 83886080 := by
  let R (i : Fin 5) := RankFivePointwiseRotationChart (OrderEightParent i)
  have h := Higman.gWith_le_sum_of_order_cover R (P := RankFiveSixteenFixedKernel 8) (n := 256)
    rank_five_pointwise_chart_cover
  calc
    _ ≤ ∑ i, gWith (R i) 256 := h
    _ ≤ ∑ _ : Fin 5, 512 * 8 ^ 5 := Finset.sum_le_sum fun i _ =>
      gWith_rank_five_pointwise_rotation_chart_le (OrderEightParent i) (Nat.card_fin 8) 256
    _ ≤ 83886080 := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order256_rank_five_pointwise_sixteen_fixed_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_five_pointwise_sixteen_fixed_kernel_le
