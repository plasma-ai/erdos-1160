module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.CumulativeTwelveTwiceSixtyPrime
import all Erdos1160.Order2100NonsolvableCount
import all Erdos1160.Order2184NonsolvableCount
import all Erdos1160.Order2268ModelBudget
import all Erdos1160.Order2448NonsolvableCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.ProperSocleLargeCounts
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue

/-! # Simple factors at orders 2100 to 2464 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_2100 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2100) : Nat.card (MulAut H) ≤ 27000000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_2100 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2100 ≤ 1 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order2100_nonsolvable_le

private theorem aut_2160 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2160) : Nat.card (MulAut H) ≤ 557256278016 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_2160 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2160 ≤ 247269335040 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order2160_simple_le

private theorem aut_2184 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2184) : Nat.card (MulAut H) ≤ 2184 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_2184 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2184 ≤ 39953376 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order2184_nonsolvable_le

private theorem aut_2268 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2268) : Nat.card (MulAut H) ≤ 918330048 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_2268 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2268 ≤ 12451283811325359000 := by
  exact (factor_count_le_simple _).trans gWith_order2268_simple_le

private theorem aut_2280 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2280) : Nat.card (MulAut H) ≤ 6840 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_2280 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2280 ≤ 4608 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_order2280_le

private theorem aut_2448 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2448) : Nat.card (MulAut H) ≤ 4896 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_2448 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2448 ≤ 5329056896 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order2448_nonsolvable_le

private theorem aut_2464 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2464) : Nat.card (MulAut H) ≤ 175616000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_2464 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2464 ≤ 0 := by
  exact (catalogueCap_le (s := 2464) (by decide +kernel)).trans (by decide +kernel)

theorem ordinary_factor_bounds_3 {s : ℕ}
    (hs : s ∈ ([2100, 2160, 2184, 2268, 2280, 2448, 2464].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_2100 H hi hna he, cap_2100⟩
  · exact ⟨fun H hi hna he => @aut_2160 H hi hna he, cap_2160⟩
  · exact ⟨fun H hi hna he => @aut_2184 H hi hna he, cap_2184⟩
  · exact ⟨fun H hi hna he => @aut_2268 H hi hna he, cap_2268⟩
  · exact ⟨fun H hi hna he => @aut_2280 H hi hna he, cap_2280⟩
  · exact ⟨fun H hi hna he => @aut_2448 H hi hna he, cap_2448⟩
  · exact ⟨fun H hi hna he => @aut_2464 H hi hna he, cap_2464⟩

end Erdos1160.SeedFifteen
