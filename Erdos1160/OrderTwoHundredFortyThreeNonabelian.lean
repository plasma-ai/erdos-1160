module

public import Erdos1160.OrderTwoHundredFortyThreeCentralQuotient
public import Mathlib.GroupTheory.Commutator.Basic
import all Erdos1160.OddExtensionFibers
import Erdos1160.OrderEightyOneShortClassTwo
import Erdos1160.OrderEightyOneClassTwoMixed
import Erdos1160.OrderEightyOneRankThreeNormal
import Erdos1160.OrderEightyOneClassThree
import Mathlib.Data.Fin.VecNotation

/-!
# Nonabelian central quotients of groups of order 243

Short presentations bound the size of each central extension fiber. The mixed
class-two charts use four relators, the elementary class-two charts use seven,
and the class-three charts use five.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem gWith_order243_of_presentations {I α J : Type} [Fintype I] [Finite J]
    (r : I → J → FreeGroup α) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 243 → P G →
      ∃ i, HasCentralExtension CentralKernelThree (PresentedGroup (Set.range (r i))) G) :
    gWith P 243 ≤ Fintype.card I * 3 ^ Nat.card J := by
  have hcard : Nat.card CentralKernelThree = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let Q (i : I) := PresentedGroup (Set.range (r i))
  let QP (i : I) := HasCentralExtension CentralKernelThree (Q i)
  calc
    _ ≤ ∑ i, gWith (QP i) 243 := gWith_le_sum_of_cover P QP 243 hcover
    _ ≤ ∑ _ : I, 3 ^ Nat.card J := by
      apply Finset.sum_le_sum
      intro i _
      have hker : (PresentedGroup.mk (Set.range (r i))).ker = Subgroup.normalClosure (Set.range (r i)) :=
        QuotientGroup.ker_mk' _
      simpa only [hcard] using gWith_central_presentation_le CentralKernelThree (Q i) 243
        (PresentedGroup.mk _) (PresentedGroup.mk_surjective _) (r i) hker
    _ = _ := by simp

private abbrev MixedIndex := Fin 3 × Fin 3

private def mixedRelator (i : MixedIndex) := order81MixedClassTwoRelator i.1 i.2

private def rankThreeRelator (i : Fin 3) : Fin 7 → FreeGroup (Fin 3) :=
  ![order81RankThreeClassTwoRelator 0 0 0, order81RankThreeClassTwoRelator 1 0 0,
    order81RankThreeClassTwoRelator 0 0 1] i

/-- A group of order 243 with a nonabelian class-two central quotient. -/
def Order243HasClassTwoQuotient (G : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 81 ∧ ¬ IsMulCommutative Q ∧
    commutator Q ≤ Subgroup.center Q ∧ HasCentralExtension CentralKernelThree Q G

/-- A group of order 243 with a central quotient whose commutator subgroup is noncentral. -/
def Order243HasClassThreeQuotient (G : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 81 ∧ ¬ commutator Q ≤ Subgroup.center Q ∧
    HasCentralExtension CentralKernelThree Q G

/-- The two nonabelian class-two presentation families give at most 7290 extensions. -/
theorem gWith_order243_class_two_quotient_le : gWith Order243HasClassTwoQuotient 243 ≤ 7290 := by
  let P₁ (G : FiniteGrp.{0}) := ∃ i, HasCentralExtension CentralKernelThree
    (PresentedGroup (Set.range (mixedRelator i))) G
  let P₂ (G : FiniteGrp.{0}) := ∃ i, HasCentralExtension CentralKernelThree
    (PresentedGroup (Set.range (rankThreeRelator i))) G
  have hcover (G : FiniteGrp.{0}) (h : Order243HasClassTwoQuotient G) : P₁ G ∨ P₂ G := by
    obtain ⟨Q, hQ, hnc, hc, hExt⟩ := h
    rcases order_eighty_one_class_two_normalized_chart_exists hQ hnc hc with
      ⟨a, b, h⟩ | ⟨a, b, c, e, f, h⟩
    · left
      obtain ⟨e⟩ := order81_mixed_class_two_presented hQ h
      exact ⟨(a, b), hExt.changeQuotient e⟩
    · right
      rcases order81_rank_three_chart_normalize h with h | h | h
      · obtain ⟨e⟩ := order81_rank_three_class_two_presented hQ h
        exact ⟨0, hExt.changeQuotient e⟩
      · obtain ⟨e⟩ := order81_rank_three_class_two_presented hQ h
        exact ⟨1, hExt.changeQuotient e⟩
      · obtain ⟨e⟩ := order81_rank_three_class_two_presented hQ h
        exact ⟨2, hExt.changeQuotient e⟩
  have h1 : gWith P₁ 243 ≤ 729 := by
    simpa [Nat.card_fin] using gWith_order243_of_presentations mixedRelator P₁ (fun _ _ h => h)
  have h2 : gWith P₂ 243 ≤ 6561 := by
    simpa [Nat.card_fin] using gWith_order243_of_presentations rankThreeRelator P₂ (fun _ _ h => h)
  let C (b : Bool) := if b then P₁ else P₂
  have hsum := gWith_le_sum_of_cover Order243HasClassTwoQuotient C 243 (by
    intro G _ h
    rcases hcover G h with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩)
  simp [C] at hsum
  omega

/-- Five relators for each of twenty-seven normalized class-three quotients give at most 6561 extensions. -/
theorem gWith_order243_class_three_quotient_le : gWith Order243HasClassThreeQuotient 243 ≤ 6561 := by
  have h := gWith_order243_of_presentations orderEightyOneClassThreeRelators Order243HasClassThreeQuotient (by
    intro G _ h
    obtain ⟨Q, hQ, hc, hExt⟩ := h
    obtain ⟨i, ⟨e⟩⟩ := exists_orderEightyOne_classThree_model hQ hc
    exact ⟨i, hExt.changeQuotient e⟩)
  simpa [Nat.card_fin] using h

end Erdos1160
