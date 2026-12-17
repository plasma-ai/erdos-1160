module

public import Erdos1160.OrderOneHundredTwentyEightRankFiveSharedSpectral
public import Erdos1160.OrderThreeHundredEightyFourMappedDihedral
import all Erdos1160.OrderThreeHundredEightyFourRepresentativeBound
import all Erdos1160.OrderThreeHundredEightyFourBudget
import all Erdos1160.OrderSixtyFourCount

/-!
# Order-64, order-128, and order-384 bounds with the reduced rank counts
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- There are at most 419 isomorphism classes of groups of order 64. -/
theorem g_sixty_four_le_419 : g 64 ≤ 419 := by
  have h := g_two_pow_le_sum_rank 6
  obtain ⟨h2, _, _⟩ := order_sixty_four_middle_rank_caps
  obtain ⟨h3, h4⟩ := order_sixty_four_rank_three_four_mapped_caps
  let bounds : Fin 7 → ℕ := ![0, 1, 205, 137, 68, 7, 1]
  have hD (d : Fin 7) : orderSixtyFourRankCount d.val ≤ bounds d := by
    fin_cases d
    · exact order_sixty_four_rank_zero_eq_zero.le
    · exact order_sixty_four_rank_one_le_one
    · exact h2
    · exact h3
    · exact h4
    · exact g_sixty_four_rank_five_le_seven
    · exact order_sixty_four_rank_six_le_one
  calc
    g 64 ≤ ∑ d : Fin 7, orderSixtyFourRankCount d.val := h
    _ ≤ ∑ d : Fin 7, bounds d := sum_le_sum fun d _ => hD d
    _ = 419 := by decide +kernel

/-- info: 'Erdos1160.g_sixty_four_le_419' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_sixty_four_le_419

/-- The quotient representatives at ranks three and four and the
fixed-quotient count at rank two give a total cap of 73365. -/
theorem g_one_hundred_twenty_eight_le_73365 : g 128 ≤ 73365 := by
  let caps : Fin 8 → ℕ := ![0, 1, 2816, 7968, 35584, 26739, 256, 1]
  obtain ⟨h₂, _, _⟩ := g_one_hundred_twenty_eight_middle_rank_caps
  obtain ⟨h₃, h₄⟩ := order128_rank_three_four_representative_caps
  have hcaps (d : Fin 8) : orderOneHundredTwentyEightRankCount d ≤ caps d := by
    fin_cases d
    · exact order_one_hundred_twenty_eight_rank_zero_eq_zero.le
    · exact order_one_hundred_twenty_eight_rank_one_le_one
    · exact h₂
    · exact h₃
    · exact h₄
    · exact g_one_hundred_twenty_eight_rank_five_le_26739
    · exact g_one_hundred_twenty_eight_rank_six_le
    · exact g_one_hundred_twenty_eight_rank_seven_le_one
  calc
    _ ≤ ∑ d : Fin 8, orderOneHundredTwentyEightRankCount d := g_two_pow_le_sum_rank 7
    _ ≤ ∑ d : Fin 8, caps d := sum_le_sum fun d _ => hcaps d
    _ = 73365 := by decide

/-- The sharper rank caps reduce the order-384 upper bound to 2958358. -/
theorem g_three_hundred_eighty_four_le_2958358 : g 384 ≤ 2958358 := by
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
    h₂ h₃ h₄ g_one_hundred_twenty_eight_rank_five_le_26739
  have hm := mixed_sylow_three_hundred_eighty_four_classes_le
    gWith_symmetric_four_kernel_sixteen_le gWith_order_three_hundred_eighty_four_dihedral_le_837984
  exact h.trans (Nat.add_le_add hn hm)

end Erdos1160

/--
info: 'Erdos1160.g_three_hundred_eighty_four_le_2958358' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_eighty_four_le_2958358
