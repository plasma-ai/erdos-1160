module

public import Erdos1160.ElementaryFrattiniSixteenCommonLine
public import Erdos1160.RankFiveLineActionMarking
public import Erdos1160.NormalSylowTwoKernelCount
import Erdos1160.FrattiniSylowThree
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The noncentral elementary Frattini subgroup in rank five

The action has a common deviation image line. The two marked action
ranks give the two terms of the count.
-/

@[expose] public section

open CategoryTheory Finset GroupExtension Subgroup

namespace Erdos1160

/-- Rank-five groups with an elementary noncentral Frattini subgroup of order sixteen. -/
def RankFiveElementaryNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* ElementaryFrattiniSixteenKernel) ∧
    ¬ frattini P ≤ center P

private theorem rank_five_elementary_frattini_chart_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 512)
    (hr : RankFiveElementaryNoncentralFrattini P) :
    ∃ r : Fin 4, (r = 2 ∨ r = 3) ∧ RankFiveLineActionChart r P := by
  obtain ⟨d, ⟨u⟩, hn⟩ := hr
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankFiveLineQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← d]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hΦ := S.range_inl_eq_ker_rightHom.trans hker
  have hQ (q : RankFiveLineQuotient) : q ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    change ((2 : ℕ) • q.toAdd) i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _
  have hact : S.quotientActionOfCommKernel ≠ 1 := by
    intro he
    apply hn
    rw [← hΦ]
    rintro _ ⟨a, rfl⟩
    apply mem_center_iff.mpr
    intro y
    have h : S.conjAct y = 1 := by
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, he,
        MonoidHom.one_apply]
    have hc := S.inl_conjAct_comm (e := y) (n := a)
    rw [h, MulAut.one_apply] at hc
    exact (eq_mul_inv_iff_mul_eq.mp hc).symm
  obtain ⟨w, hw, hline⟩ := elementary_frattini_sixteen_quotient_action_line hp S hΦ hQ hact
  exact exists_rankFiveLineActionChart_of_common_image_line P hp S hΦ hact w hw hline

/-- The raw count for rank-five noncentral elementary Frattini kernels at order 512. -/
theorem order512_rank_five_elementary_noncentral_frattini_classes_le :
    gWith RankFiveElementaryNoncentralFrattini 512 ≤ 85899345920 := by
  let F (i : Fin 2) := RankFiveLineActionChart (if i = 0 then 2 else 3)
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankFiveElementaryNoncentralFrattini)
    (n := 512) (fun P hP hr => by
      obtain ⟨i, hi, hchart⟩ := rank_five_elementary_frattini_chart_cover P hP hr
      rcases hi with rfl | rfl
      · exact ⟨0, hchart⟩
      · exact ⟨1, hchart⟩)
  refine h.trans ?_
  rw [Fin.sum_univ_two]
  have h₀ : gWith (F 0) 512 ≤ 2 ^ 34 :=
    gWith_rank_five_line_action_chart_le 2 (Or.inl rfl) 512
  have h₁ : gWith (F 1) 512 ≤ 2 ^ 36 :=
    gWith_rank_five_line_action_chart_le 3 (Or.inr rfl) 512
  exact Nat.add_le_add h₀ h₁

/-- The rank-five elementary branch in the normal Sylow-two count at order 1536. -/
theorem normal_sylow_two_order1536_rank_five_elementary_noncentral_frattini_le :
    gWith (HasNormalSylowTwoKernel RankFiveElementaryNoncentralFrattini) 1536 ≤ 429496729600 := by
  have h := normal_sylow_two_kernel_classes_le_of_sylow_three RankFiveElementaryNoncentralFrattini
    9 5 (fun P hP hr => by
      let S : Sylow 3 (MulAut P) := default
      have hS := card_sylow_three_mulAut_dvd_gl_three_part (IsPGroup.of_card hP) S
      have hpart : (3 : ℕ) ^ (Higman.glCard 5).factorization 3 = 9 := by
        rw [Higman.factorization_glCard_three]
        decide +kernel
      rw [hr.1, hpart] at hS
      exact ⟨S, (Nat.div_le_div_right (Nat.add_le_add_right (Nat.le_of_dvd (by decide) hS) 1)).trans_eq
        (by decide)⟩)
  exact h.trans (Nat.mul_le_mul_left 5 order512_rank_five_elementary_noncentral_frattini_classes_le)

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_five_elementary_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_five_elementary_noncentral_frattini_le
