module

public import Erdos1160.OrderOneHundredNinetyTwoMarkedNormalThree
public import Erdos1160.OddPartThreeSplitCount
import all Erdos1160.OrderOneHundredNinetyTwoCombinedSharp
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Mathlib.Data.Fin.VecNotation

/-!
# Combining the marked order-192 Sylow counts
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private theorem ordinary_normal_two_count_le :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤ 530 := by
  let caps : Fin 7 → ℕ := ![0, 1, 53, 137, 68, 7, 1]
  let weights : Fin 7 → ℕ := ![0, 0, 1, 1, 4, 4, 40]
  calc
    _ ≤ ∑ d : Fin 7, weights d * orderSixtyFourRankCount d :=
      normal_sylow_two_nonnormal_three_one_hundred_ninety_two_classes_le
    _ ≤ ∑ d : Fin 7, weights d * caps d :=
      sum_le_sum fun d _ => Nat.mul_le_mul_left _ (order_sixty_four_deduplicated_rank_bounds d)
    _ = 530 := by decide +kernel

/-- The marked normal Sylow-three count combines with bounds for the other two families. -/
theorem g_one_hundred_ninety_two_le_of_marked_sylow_counts {B D : ℕ}
    (hB : gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤ B)
    (hD : gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤ D) :
    g 192 ≤ 2159 + B + D := by
  classical
  let A := classesWith HasNormalThree 192
  let B' := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192
  let C := classesWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 192} ⊆ (A ∪ B') ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hthree : HasNormalThree G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, hthree⟩, rfl⟩)
    · by_cases htwo : HasNormalSylowTwo G
      · exact Or.inl (Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩)
      · exact Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
  have hfinite : ((A ∪ B') ∪ C).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  calc
    _ ≤ ((A ∪ B') ∪ C).ncard := Set.ncard_le_ncard hcover hfinite
    _ ≤ A.ncard + B'.ncard + C.ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 2159 + B + D :=
      Nat.add_le_add (Nat.add_le_add normal_three_one_hundred_ninety_two_classes_le_2159 hB) hD

/-- The marked normal family and checked mixed counts give at most 4,361 classes at order 192. -/
theorem g_one_hundred_ninety_two_le_4361 : g 192 ≤ 4361 :=
  g_one_hundred_ninety_two_le_of_marked_sylow_counts (B := 530) (D := 1672)
    ordinary_normal_two_count_le sharp_mixed_count_le

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_ninety_two_le_4361' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_ninety_two_le_4361
