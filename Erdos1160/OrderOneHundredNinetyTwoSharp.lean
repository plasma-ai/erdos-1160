module

public import Erdos1160.OrderOneHundredNinetyTwo
public import Erdos1160.OrderSixtyFourDeduplicatedRanks
public import Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.OrderOneHundredNinetyTwoDihedral
import Erdos1160.OrderSixtyFourRankFiveCount

/-!
# A sharper count at order 192

The two normal Sylow families use the deduplicated order-64 models.
The mixed dihedral family uses the deduplicated order-32 models.
-/

@[expose] public section

open CategoryTheory Equiv Finset GroupExtension

namespace Erdos1160

private theorem dihedral_count_le :
    gWith (fun E => ∃ N : FiniteGrp.{0},
      Nat.card N = 32 ∧ HasTwoFixedDihedralRotation N E) 192 ≤ 4128 := by
  let low (N : FiniteGrp.{0}) := Group.rank N ≤ 3
  let high (N : FiniteGrp.{0}) := 4 ≤ Group.rank N
  let H (N E : FiniteGrp.{0}) := HasTwoFixedDihedralRotation N E
  let branch (R : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ R N ∧ H N E
  have hlow : gWith (branch low) 192 ≤ 51 * 48 := by
    apply (gWith_by_restricted_kernel_le low H 32 192 48
      hasTwoFixedDihedralRotation_change_kernel
      (fun N hN hR => (gWith_two_fixed_order_thirty_two_kernel_le N hN).2 hR)).trans
    apply Nat.mul_le_mul_right
    apply le_trans _ g_thirty_two_le_fifty_one
    apply Set.ncard_le_ncard _ (classes_finite 32)
    rintro _ ⟨N, ⟨hN, _⟩, rfl⟩
    exact ⟨N, hN, rfl⟩
  have hhigh : gWith (branch high) 192 ≤ 7 * 240 := by
    exact (gWith_by_restricted_kernel_le high H 32 192 240
      hasTwoFixedDihedralRotation_change_kernel
      (fun N hN _ => (gWith_two_fixed_order_thirty_two_kernel_le N hN).1)).trans
      (Nat.mul_le_mul_right _ g_thirty_two_rank_ge_four_le_seven)
  let X := classesWith (branch low) 192
  let Y := classesWith (branch high) 192
  have hcover : classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ H N E) 192 ⊆ X ∪ Y := by
    rintro _ ⟨E, ⟨hE, N, hN, h⟩, rfl⟩
    by_cases hl : Group.rank N ≤ 3
    · exact Or.inl ⟨E, ⟨hE, N, hN, hl, h⟩, rfl⟩
    · exact Or.inr ⟨E, ⟨hE, N, hN, by omega, h⟩, rfl⟩
  calc
    _ ≤ (X ∪ Y).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite (branch low) 192).union (classesWith_finite (branch high) 192))
    _ ≤ X.ncard + Y.ncard := Set.ncard_union_le _ _
    _ ≤ 4128 := Nat.add_le_add hlow hhigh

private theorem mixed_count_le {D : ℕ}
    (hfixed : gWith OrderOneHundredNinetyTwoFixedRotation 192 ≤ D) :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤ 1408 + D := by
  let A := classesWith (ExtensionOfKernelOrder 8 (Perm (Fin 4))) 192
  let B := classesWith OrderOneHundredNinetyTwoFixedRotation 192
  have hcover : classesWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
    rcases order_one_hundred_ninety_two_mixed_core_cases G hG htwo hthree with
      ⟨f, hf, hk⟩ | hfixed
    · have he := extensionOfKernelOrder_of_quotient f.ker (QuotientGroup.quotientKerEquivOfSurjective f hf)
      rw [hk] at he
      exact Or.inl ⟨G, ⟨hG, he⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hfixed⟩, rfl⟩
  have hA : A.Finite := classesWith_finite _ _
  have hB : B.Finite := classesWith_finite _ _
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover (hA.union hB)
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 1408 + D := Nat.add_le_add gWith_symmetric_four_kernel_eight_le hfixed

private theorem normal_count_le
    (hR : ∀ d : Fin 7,
      orderSixtyFourRankCount d ≤ (![0, 1, 205, 137, 68, 7, 1] : Fin 7 → ℕ) d) :
    gWith HasNormalThree 192 + gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤
      3976 := by
  have hthree : gWith HasNormalThree 192 ≤
      ∑ d : Fin 7, 2 ^ d.val * orderSixtyFourRankCount d :=
    normal_three_two_power_classes_le_sum_rank 6
  have htwo := normal_sylow_two_nonnormal_three_one_hundred_ninety_two_classes_le
  let caps : Fin 7 → ℕ := ![0, 1, 205, 137, 68, 7, 1]
  let weights : Fin 7 → ℕ := ![0, 0, 1, 1, 4, 4, 40]
  calc
    _ ≤ (∑ d : Fin 7, 2 ^ d.val * caps d) + ∑ d : Fin 7, weights d * caps d :=
      Nat.add_le_add
        (hthree.trans (Finset.sum_le_sum fun d _ => Nat.mul_le_mul_left _ (hR d)))
        (htwo.trans (Finset.sum_le_sum fun d _ => Nat.mul_le_mul_left _ (hR d)))
    _ = 3976 := by decide +kernel

private theorem deduplicated_rank_caps (d : Fin 7) :
    orderSixtyFourRankCount d ≤ (![0, 1, 205, 137, 68, 7, 1] : Fin 7 → ℕ) d := by
  obtain ⟨h2, _, _⟩ := order_sixty_four_middle_rank_caps
  obtain ⟨h3, h4⟩ := order_sixty_four_deduplicated_rank_caps
  fin_cases d
  · exact order_sixty_four_rank_zero_eq_zero.le
  · exact order_sixty_four_rank_one_le_one
  · exact h2
  · exact h3
  · exact h4
  · exact g_sixty_four_rank_five_le_seven
  · exact order_sixty_four_rank_six_le_one

/-- The fixed rotation count supplies the remaining budget at order 192. -/
theorem g_one_hundred_ninety_two_le_of_sharp_fixed_rotation {D : ℕ}
    (hD : gWith OrderOneHundredNinetyTwoFixedRotation 192 ≤ D) :
    g 192 ≤ 5384 + D := by
  classical
  let A := classesWith HasNormalThree 192
  let B := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192
  let C := classesWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 192} ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hthree : HasNormalThree G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, hthree⟩, rfl⟩)
    · by_cases htwo : HasNormalSylowTwo G
      · exact Or.inl (Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩)
      · exact Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
  have hfinite : ((A ∪ B) ∪ C).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover hfinite
    _ ≤ A.ncard + B.ncard + C.ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 3976 + (1408 + D) := Nat.add_le_add
      (normal_count_le deduplicated_rank_caps) (mixed_count_le hD)
    _ = 5384 + D := (Nat.add_assoc _ _ _).symm

/-- The deduplicated kernels give at most 9,512 classes at order 192. -/
theorem g_one_hundred_ninety_two_le_9512 : g 192 ≤ 9512 :=
  g_one_hundred_ninety_two_le_of_sharp_fixed_rotation dihedral_count_le

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_ninety_two_le_9512' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_ninety_two_le_9512
