module

public import Erdos1160.Classes

import Erdos1160.AbelianOrderEightyOneModels
import Erdos1160.OrderEightyOneClassThreeFour
import Erdos1160.OrderEightyOneClassTwoMixed
import Erdos1160.OrderEightyOneMixedNormal
import Erdos1160.OrderEightyOneRankThreeNormal
import all Erdos1160.OrderEightyOneShortClassTwo

/-!
# An order-eighty-one count from the normalized presentations

The abelian, mixed class-two, elementary class-two, and class-three families
have five, three, three, and four models, respectively.
-/

@[expose] public section

namespace Erdos1160

private def cyclicProductModel {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    FiniteGrp.{0} :=
  let (i : Fin n) : NeZero (m i) := ⟨(hm i).ne'⟩
  FiniteGrp.of ((i : Fin n) → Multiplicative (ZMod (m i)))

private def abelianModel (i : Fin 5) : FiniteGrp.{0} :=
  ![cyclicProductModel ![81] (by decide),
    cyclicProductModel ![27, 3] (by decide),
    cyclicProductModel ![9, 9] (by decide),
    cyclicProductModel ![9, 3, 3] (by decide),
    cyclicProductModel (fun _ : Fin 4 => 3) (by decide)] i

private def mixedModel (i : Fin 3) : FiniteGrp.{0} :=
  let a : Fin 3 := if i = 1 then 1 else 0
  let b : Fin 3 := if i = 2 then 1 else 0
  let : Finite (PresentedGroup (Set.range (order81MixedClassTwoRelator a b))) :=
    (card_mixed_class_two a b).1
  FiniteGrp.of (PresentedGroup (Set.range (order81MixedClassTwoRelator a b)))

private def rankThreeModel (i : Fin 3) : FiniteGrp.{0} :=
  let a : Fin 3 := if i = 1 then 1 else 0
  let c : Fin 3 := if i = 2 then 1 else 0
  let : Finite (PresentedGroup (Set.range (order81RankThreeClassTwoRelator a 0 c))) :=
    (card_rank_three_class_two a 0 c).1
  FiniteGrp.of (PresentedGroup (Set.range (order81RankThreeClassTwoRelator a 0 c)))

private abbrev OrderEightyOneModelIndex :=
  Fin 5 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ Fin 4))

private def orderEightyOneModel : OrderEightyOneModelIndex → FiniteGrp.{0} :=
  Sum.elim abelianModel (Sum.elim mixedModel (Sum.elim rankThreeModel
    fun i => FiniteGrp.of (OrderEightyOneClassThreeFourModel i)))

private theorem exists_order_eighty_one_model (G : FiniteGrp.{0}) (hG : Nat.card G = 81) :
    ∃ i, Nonempty (G ≃* orderEightyOneModel i) := by
  classical
  by_cases hab : IsMulCommutative G
  · let : CommGroup G := { (inferInstance : Group G) with mul_comm := isMulCommutative_iff.mp hab }
    rcases exists_orderEightyOne_abelian_product G hG with h | h | h | h | h
    · exact ⟨Sum.inl 0, h⟩
    · exact ⟨Sum.inl 1, h⟩
    · exact ⟨Sum.inl 2, h⟩
    · exact ⟨Sum.inl 3, h⟩
    · exact ⟨Sum.inl 4, h⟩
  by_cases hc : commutator G ≤ Subgroup.center G
  · rcases order_eighty_one_class_two_normalized_chart_exists hG hab hc with
      ⟨a, b, h⟩ | ⟨a, b, c, e, f, h⟩
    · rcases order81_mixed_chart_normalize h with h | h | h
      · exact ⟨Sum.inr (Sum.inl 0), order81_mixed_class_two_presented hG h⟩
      · exact ⟨Sum.inr (Sum.inl 1), order81_mixed_class_two_presented hG h⟩
      · exact ⟨Sum.inr (Sum.inl 2), order81_mixed_class_two_presented hG h⟩
    · rcases order81_rank_three_chart_normalize h with h | h | h
      · exact ⟨Sum.inr (Sum.inr (Sum.inl 0)), order81_rank_three_class_two_presented hG h⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl 1)), order81_rank_three_class_two_presented hG h⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl 2)), order81_rank_three_class_two_presented hG h⟩
  · obtain ⟨i, h⟩ := exists_orderEightyOne_classThree_four_model hG hc
    exact ⟨Sum.inr (Sum.inr (Sum.inr i)), h⟩

/-- The normalized presentations cover the groups of order 81 with at most 15 models. -/
theorem g_eighty_one_le_15 : g 81 ≤ 15 := by
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 81} ⊆
      Set.range (cls ∘ orderEightyOneModel) := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨i, hi⟩ := exists_order_eighty_one_model G hG
    exact ⟨i, ((cls_eq_iff G _).mpr hi).symm⟩
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 81}).ncard ≤ 15
  calc
    _ ≤ (Set.range (cls ∘ orderEightyOneModel)).ncard :=
      Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card OrderEightyOneModelIndex := Finite.card_range_le _
    _ = 15 := by simp [OrderEightyOneModelIndex]

end Erdos1160

/-- info: 'Erdos1160.g_eighty_one_le_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_eighty_one_le_15
