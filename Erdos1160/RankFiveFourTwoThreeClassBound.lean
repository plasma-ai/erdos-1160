module

public import Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.RankFiveFourTwoThreeShapeBudget
import all Erdos1160.RankFiveFourTwoThreeShape0
import all Erdos1160.RankFiveFourTwoThreeShape1
import all Erdos1160.RankFiveFourTwoThreeShape2
import all Erdos1160.RankFiveFourTwoThreeShape3
import all Erdos1160.RankFiveFourTwoThreeShape4
import all Erdos1160.RankFiveFourTwoThreeShape5
import all Erdos1160.RankFiveFourTwoThreeShape6
import all Erdos1160.RankFiveFourTwoThreeShape7
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The rank-five noncentral C4 by C2 cubed bound at order 1024
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

private theorem shape_total (m : Bool) (p : Fin 64) : tableCost' m p = (shapeTotals m)[p.val]! := by
  cases m
  · fin_cases p
    · exact shape_false_0
    · exact shape_false_1
    · exact shape_false_2
    · exact shape_false_3
    · exact shape_false_4
    · exact shape_false_5
    · exact shape_false_6
    · exact shape_false_7
    · exact shape_false_8
    · exact shape_false_9
    · exact shape_false_10
    · exact shape_false_11
    · exact shape_false_12
    · exact shape_false_13
    · exact shape_false_14
    · exact shape_false_15
    · exact shape_false_16
    · exact shape_false_17
    · exact shape_false_18
    · exact shape_false_19
    · exact shape_false_20
    · exact shape_false_21
    · exact shape_false_22
    · exact shape_false_23
    · exact shape_false_24
    · exact shape_false_25
    · exact shape_false_26
    · exact shape_false_27
    · exact shape_false_28
    · exact shape_false_29
    · exact shape_false_30
    · exact shape_false_31
    · exact shape_false_32
    · exact shape_false_33
    · exact shape_false_34
    · exact shape_false_35
    · exact shape_false_36
    · exact shape_false_37
    · exact shape_false_38
    · exact shape_false_39
    · exact shape_false_40
    · exact shape_false_41
    · exact shape_false_42
    · exact shape_false_43
    · exact shape_false_44
    · exact shape_false_45
    · exact shape_false_46
    · exact shape_false_47
    · exact shape_false_48
    · exact shape_false_49
    · exact shape_false_50
    · exact shape_false_51
    · exact shape_false_52
    · exact shape_false_53
    · exact shape_false_54
    · exact shape_false_55
    · exact shape_false_56
    · exact shape_false_57
    · exact shape_false_58
    · exact shape_false_59
    · exact shape_false_60
    · exact shape_false_61
    · exact shape_false_62
    · exact shape_false_63
  · fin_cases p
    · exact shape_true_0
    · exact shape_true_1
    · exact shape_true_2
    · exact shape_true_3
    · exact shape_true_4
    · exact shape_true_5
    · exact shape_true_6
    · exact shape_true_7
    · exact shape_true_8
    · exact shape_true_9
    · exact shape_true_10
    · exact shape_true_11
    · exact shape_true_12
    · exact shape_true_13
    · exact shape_true_14
    · exact shape_true_15
    · exact shape_true_16
    · exact shape_true_17
    · exact shape_true_18
    · exact shape_true_19
    · exact shape_true_20
    · exact shape_true_21
    · exact shape_true_22
    · exact shape_true_23
    · exact shape_true_24
    · exact shape_true_25
    · exact shape_true_26
    · exact shape_true_27
    · exact shape_true_28
    · exact shape_true_29
    · exact shape_true_30
    · exact shape_true_31
    · exact shape_true_32
    · exact shape_true_33
    · exact shape_true_34
    · exact shape_true_35
    · exact shape_true_36
    · exact shape_true_37
    · exact shape_true_38
    · exact shape_true_39
    · exact shape_true_40
    · exact shape_true_41
    · exact shape_true_42
    · exact shape_true_43
    · exact shape_true_44
    · exact shape_true_45
    · exact shape_true_46
    · exact shape_true_47
    · exact shape_true_48
    · exact shape_true_49
    · exact shape_true_50
    · exact shape_true_51
    · exact shape_true_52
    · exact shape_true_53
    · exact shape_true_54
    · exact shape_true_55
    · exact shape_true_56
    · exact shape_true_57
    · exact shape_true_58
    · exact shape_true_59
    · exact shape_true_60
    · exact shape_true_61
    · exact shape_true_62
    · exact shape_true_63

private theorem sum_eq' : (∑ m : Bool, ∑ p : Fin 64, tableCost' m p) = 51253725938843648 := by
  simp_rw [shape_total]
  decide +kernel

theorem gWith_rankFiveFourTwoThreeNoncentral_le : gWith RankFiveFourTwoThreeNoncentral 1024 ≤ 60260925193584640 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![RankFiveFourTwoThreeInvertingFrattini,other]
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankFiveFourTwoThreeNoncentral) (n := 1024)
    (fun P hP hp => (action_chart_cover hP hp).elim (fun hi => ⟨0,hi⟩) (fun hc => ⟨1,hc⟩))
  have ho : gWith other 1024 ≤ 51253725938843648 := by
    simpa only [shape_eq',table_eq',sum_eq'] using other_le
  simp only [F,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change gWith RankFiveFourTwoThreeNoncentral 1024 ≤ gWith RankFiveFourTwoThreeInvertingFrattini 1024 + gWith other 1024 at h
  have hi := order1024_rank_five_four_two_three_inverting_frattini_le
  omega

end Erdos1160.FourTwoThree

/-- info: 'Erdos1160.FourTwoThree.gWith_rankFiveFourTwoThreeNoncentral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FourTwoThree.gWith_rankFiveFourTwoThreeNoncentral_le
