module

public import Erdos1160.RankFiveElementaryActionDichotomy
import all Erdos1160.Order1024RankFiveRankTwoCenterEight

/-!
# The order-1024 abelian rank-five residual after the elementary kernel
-/

@[expose] public section

open Subgroup Finset GroupExtension

namespace Erdos1160

/-- The exact elementary part of the abelian rank-five residual. -/
def Order1024RankFiveElementaryResidual (P : FiniteGrp.{0}) : Prop :=
  Order1024AbelianRankFiveResidual P ∧ ∀ z : frattini P, z ^ 2 = 1

/-- The exact residual whose abelian Frattini subgroup has exponent larger than two. -/
def Order1024RankFiveNonElementaryAbelianResidual (P : FiniteGrp.{0}) : Prop :=
  Order1024AbelianRankFiveResidual P ∧ ¬ ∀ z : frattini P, z ^ 2 = 1

private theorem elementary_cover {P : FiniteGrp.{0}} (hP : Nat.card P = 1024)
    (h : Order1024RankFiveElementaryResidual P) :
    RankFiveElementaryPivotExtension P ∨ RankFiveElementaryCommonLineExtension P := by
  have hr : Group.rank P = 5 := h.1.1.2
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  have hN := rankFive_frattini_order P hP hr
  obtain ⟨d,⟨u⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one h.2
  have heq : Nat.card (Multiplicative (Fin d → ZMod 2)) = 2 ^ d := by
    change Nat.card (Fin d → ZMod 2) = _
    rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  have hd : d = 5 := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (heq.symm.trans ((Nat.card_congr u.toEquiv).symm.trans hN))
  subst d
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankFiveThirtyTwoLineQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hr]; exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hΦ := S.range_inl_eq_ker_rightHom.trans hker
  have hn : ¬ frattini P ≤ center P := h.1.1.1.1.1.1.1.2.1
  have hact : S.quotientActionOfCommKernel ≠ 1 := by
    intro he
    apply hn
    rw [← hΦ]
    rintro _ ⟨a,rfl⟩
    apply mem_center_iff.mpr
    intro y
    have h : S.conjAct y = 1 := by
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp,MonoidHom.comp_apply,he,MonoidHom.one_apply]
    have hc := S.inl_conjAct_comm (e := y) (n := a)
    rw [h,MulAut.one_apply] at hc
    exact (eq_mul_inv_iff_mul_eq.mp hc).symm
  exact rankFiveElementary_pivot_or_commonLine hp S hΦ hact

/-- The two action families bound all elementary kernels in the residual. -/
theorem gWith_order1024RankFiveElementaryResidual_le :
    gWith Order1024RankFiveElementaryResidual 1024 ≤ 1821925126963200 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![RankFiveElementaryPivotExtension,RankFiveElementaryCommonLineExtension]
  have hc := Higman.gWith_le_sum_of_order_cover F (P := Order1024RankFiveElementaryResidual) (n := 1024) (by
    intro P hP h
    rcases elementary_cover hP h with hp | hl
    · exact ⟨0,hp⟩
    · exact ⟨1,hl⟩)
  simp only [F, Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hc
  exact hc.trans ((Nat.add_le_add (gWith_rankFiveElementaryPivotExtension_le 1024)
    (gWith_rankFiveElementaryCommonLineExtension_le 1024)).trans (by decide))

/-- The remaining rank-five budget concerns only non-elementary abelian kernels. -/
theorem finiteCumulative_thirteen_of_sylow_kernel_orders_and_nonElementary_abelian_rankFive
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSylowKernelOrders, g n ≤ 206578847862261327479)
    (h1024 : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024RankFiveNonElementaryAbelianResidual 1024 ≤ 5757503985832644296) :
    FiniteCumulative 13 := by
  apply finiteCumulative_thirteen_of_sylow_kernel_orders_and_after_rankFive_commonLine h12
  have hcover := Higman.gWith_le_sum_of_order_cover (fun _ : Fin 1 => Order1024RankFiveNonElementaryAbelianResidual)
    (P := Order1024AfterRankFiveCommonLine) (n := 1024) (by
      rintro P hP ⟨⟨hp,hpiv⟩,hline⟩
      refine ⟨0,hp,fun he => ?_⟩
      exact (elementary_cover hP ⟨hp,he⟩).elim hpiv hline)
  simp only [Fin.sum_univ_one] at hcover
  omega

end Erdos1160

/-- info: 'Erdos1160.gWith_order1024RankFiveElementaryResidual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1024RankFiveElementaryResidual_le
/-- info: 'Erdos1160.finiteCumulative_thirteen_of_sylow_kernel_orders_and_nonElementary_abelian_rankFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_sylow_kernel_orders_and_nonElementary_abelian_rankFive
