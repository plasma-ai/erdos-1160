module

public import Erdos1160.OrderTwoHundredFortyThree
public import Erdos1160.OrderEightyOneClassThreeFour
import all Erdos1160.OrderTwoHundredFortyThreeNonabelian
import Erdos1160.OrderEightyOneMixedNormal
import Erdos1160.OrderTwoHundredFortyThreeAbelianCount

/-!
# Counting central extensions over the normalized order-81 quotients
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private def mixedRelators (i : Fin 3) : Fin 4 → FreeGroup (Fin 2) :=
  ![order81MixedClassTwoRelator 0 0, order81MixedClassTwoRelator 1 0,
    order81MixedClassTwoRelator 0 1] i

private def classThreeRelators (i : Fin 4) : Fin 5 → FreeGroup (Fin 2) :=
  let j := orderEightyOneClassThreeFourParameters i
  orderEightyOneClassThreeRelators (Fin.castLE (by decide) j.1, j.2, 0)

private theorem class_two_count : gWith Order243HasClassTwoQuotient 243 ≤ 6804 := by
  let P₁ (G : FiniteGrp.{0}) := ∃ i, HasCentralExtension CentralKernelThree
    (PresentedGroup (Set.range (mixedRelators i))) G
  let P₂ (G : FiniteGrp.{0}) := ∃ i, HasCentralExtension CentralKernelThree
    (PresentedGroup (Set.range (rankThreeRelator i))) G
  have hcover (G : FiniteGrp.{0}) (h : Order243HasClassTwoQuotient G) : P₁ G ∨ P₂ G := by
    obtain ⟨Q, hQ, hnc, hc, hExt⟩ := h
    rcases order_eighty_one_class_two_normalized_chart_exists hQ hnc hc with
      ⟨a, b, h⟩ | ⟨a, b, c, e, f, h⟩
    · left
      rcases order81_mixed_chart_normalize h with h | h | h
      · obtain ⟨u⟩ := order81_mixed_class_two_presented hQ h
        exact ⟨0, hExt.changeQuotient u⟩
      · obtain ⟨u⟩ := order81_mixed_class_two_presented hQ h
        exact ⟨1, hExt.changeQuotient u⟩
      · obtain ⟨u⟩ := order81_mixed_class_two_presented hQ h
        exact ⟨2, hExt.changeQuotient u⟩
    · right
      rcases order81_rank_three_chart_normalize h with h | h | h
      · obtain ⟨u⟩ := order81_rank_three_class_two_presented hQ h
        exact ⟨0, hExt.changeQuotient u⟩
      · obtain ⟨u⟩ := order81_rank_three_class_two_presented hQ h
        exact ⟨1, hExt.changeQuotient u⟩
      · obtain ⟨u⟩ := order81_rank_three_class_two_presented hQ h
        exact ⟨2, hExt.changeQuotient u⟩
  have h₁ : gWith P₁ 243 ≤ 243 := by
    simpa [Nat.card_fin] using gWith_order243_of_presentations mixedRelators P₁ (fun _ _ h => h)
  have h₂ : gWith P₂ 243 ≤ 6561 := by
    simpa [Nat.card_fin] using gWith_order243_of_presentations rankThreeRelator P₂ (fun _ _ h => h)
  let C (b : Bool) := if b then P₁ else P₂
  have hsum := gWith_le_sum_of_cover Order243HasClassTwoQuotient C 243 (by
    intro G _ h
    rcases hcover G h with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩)
  simp [C] at hsum
  omega

private theorem class_three_count : gWith Order243HasClassThreeQuotient 243 ≤ 972 := by
  have h := gWith_order243_of_presentations classThreeRelators Order243HasClassThreeQuotient (by
    intro G _ h
    obtain ⟨Q, hQ, hc, hExt⟩ := h
    obtain ⟨i, ⟨e⟩⟩ := exists_orderEightyOne_classThree_four_model hQ hc
    exact ⟨i, hExt.changeQuotient e⟩)
  simpa [Nat.card_fin] using h

/-- The normalized mixed and class-three quotient models give at most
10,020 isomorphism classes of groups of order 243. -/
theorem g_order243_le_10020 : g 243 ≤ 10020 := by
  let A (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 81 ∧ IsAbelian Q ∧
    HasCentralExtension CentralKernelThree Q G
  let P (i : Fin 3) : FiniteGrp.{0} → Prop :=
    ![A, Order243HasClassTwoQuotient, Order243HasClassThreeQuotient] i
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 243) : ∃ i, P i G := by
    obtain ⟨Q, hQ, hExt⟩ := exists_central_extension_order243 G hG
    by_cases ha : IsAbelian Q
    · exact ⟨0, Q, hQ, ha, hExt⟩
    by_cases hc : commutator Q ≤ Subgroup.center Q
    · exact ⟨1, Q, hQ, fun h => ha h.is_comm.comm, hc, hExt⟩
    · exact ⟨2, Q, hQ, hc, hExt⟩
  have hle := g_order243_le_sum_of_cover P hcover
  have ha : gWith A 243 ≤ 2244 := gWith_order243_abelian_central_quotient_le
  have h₂ := class_two_count
  have h₃ := class_three_count
  rw [Fin.sum_univ_three] at hle
  change g 243 ≤ gWith A 243 + gWith Order243HasClassTwoQuotient 243 +
    gWith Order243HasClassThreeQuotient 243 at hle
  omega

end Erdos1160

/-- info: 'Erdos1160.g_order243_le_10020' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order243_le_10020
