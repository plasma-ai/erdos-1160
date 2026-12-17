module

public import Erdos1160.OrderOneHundredTwentyEightVerifiedCertificates
public import Erdos1160.OrderSixtyFourCount
public import Erdos1160.OrderThreeHundredEightyFourMapped

import all Erdos1160.OrderThreeHundredEightyFourBudget
import all Erdos1160.OrderThreeHundredEightyFourMapped
import Erdos1160.OrderSixtyFourRootIsomCoverage

/-!
# Sharper counts from the checked order-64 quotient representatives
-/

@[expose] public section

open CategoryTheory Equiv Finset GroupExtension

namespace Erdos1160

private theorem order128_rank_three_four_representative_caps :
    orderOneHundredTwentyEightRankCount 3 ≤ 7968 ∧
    orderOneHundredTwentyEightRankCount 4 ≤ 35584 :=
  g_one_hundred_twenty_eight_rank_three_four_caps_of_mapped_certificates
    order64_rank_three_root_isom_source_cover checkedRankThreeRootMaps rankThree64PivotCertificates_checked
    order64_rank_four_root_isom_source_cover checkedRankFourRootMaps rankFour64RepresentativePivots_checked

/-- The quotient representatives at ranks three and four and the
fixed-quotient count at rank two give a total cap of 92480. -/
theorem g_one_hundred_twenty_eight_le_92480 : g 128 ≤ 92480 := by
  let caps : Fin 8 → ℕ := ![0, 1, 2816, 7968, 35584, 45854, 256, 1]
  obtain ⟨h₂, _, _⟩ := g_one_hundred_twenty_eight_middle_rank_caps
  obtain ⟨h₃, h₄⟩ := order128_rank_three_four_representative_caps
  have hcaps (d : Fin 8) : orderOneHundredTwentyEightRankCount d ≤ caps d := by
    fin_cases d
    · exact order_one_hundred_twenty_eight_rank_zero_eq_zero.le
    · exact order_one_hundred_twenty_eight_rank_one_le_one
    · exact h₂
    · exact h₃
    · exact h₄
    · exact g_one_hundred_twenty_eight_rank_five_le
    · exact g_one_hundred_twenty_eight_rank_six_le
    · exact g_one_hundred_twenty_eight_rank_seven_le_one
  calc
    _ ≤ ∑ d : Fin 8, orderOneHundredTwentyEightRankCount d := g_two_pow_le_sum_rank 7
    _ ≤ ∑ d : Fin 8, caps d := sum_le_sum fun d _ => hcaps d
    _ = 92480 := by decide

/-- The sharper rank caps reduce the order-384 upper bound to 4287778. -/
theorem g_three_hundred_eighty_four_le_4287778 : g 384 ≤ 4287778 := by
  let Q : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasNormalThree, fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G,
      fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G]
  have h := Higman.gWith_le_sum_of_order_cover Q (P := fun _ => True) (n := 384) (by
    intro G _ _
    by_cases hthree : HasNormalThree G
    · exact ⟨0, hthree⟩
    · by_cases htwo : HasNormalSylowTwo G
      · exact ⟨1, htwo, hthree⟩
      · exact ⟨2, htwo, hthree⟩)
  rw [Fin.sum_univ_three] at h
  have hg : gWith (fun _ => True) 384 = g 384 := by simp [gWith, g]
  rw [hg] at h
  obtain ⟨h₂, _, _⟩ := g_one_hundred_twenty_eight_middle_rank_caps
  obtain ⟨h₃, h₄⟩ := order128_rank_three_four_representative_caps
  have hn := normal_sylow_three_hundred_eighty_four_classes_le_of_middle_ranks
    h₂ h₃ h₄ g_one_hundred_twenty_eight_rank_five_le
  have hm := mixed_sylow_three_hundred_eighty_four_classes_le
    gWith_symmetric_four_kernel_sixteen_le gWith_order_three_hundred_eighty_four_dihedral_le
  exact h.trans (Nat.add_le_add hn hm)

end Erdos1160

/--
info: 'Erdos1160.g_one_hundred_twenty_eight_le_92480' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_twenty_eight_le_92480

/--
info: 'Erdos1160.g_three_hundred_eighty_four_le_4287778' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_eighty_four_le_4287778
