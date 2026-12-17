module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order1080Count
import all Erdos1160.Order1092Count
import all Erdos1160.Order1320Count
import all Erdos1160.Order1404Count
import all Erdos1160.Order1512NonsolvableCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.OrderOneThousandEight
import all Erdos1160.OrderOneThousandTwoHundredTwentyFourSharp
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue

/-! # Simple factors at orders 1008 to 1512 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_1008 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1008) : Nat.card (MulAut H) ≤ 10077696 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1008 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1008 ≤ 451524544 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_one_thousand_eight_le

private theorem aut_1080 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1080) : Nat.card (MulAut H) ≤ 2985984 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1080 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1080 ≤ 5038478449896 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_order1080_le

private theorem aut_1092 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1092) : Nat.card (MulAut H) ≤ 2184 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1092 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1092 ≤ 372 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans order1092_le

private theorem aut_1224 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1224) : Nat.card (MulAut H) ≤ 4896 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1224 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1224 ≤ 83266512 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_one_thousand_two_hundred_twenty_four_sharp_le

private theorem aut_1320 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1320) : Nat.card (MulAut H) ≤ 1320 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1320 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1320 ≤ 522330816 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans order1320_le

private theorem aut_1404 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1404) : Nat.card (MulAut H) ≤ 104976 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1404 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1404 ≤ 5175012 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans order1404_le

private theorem aut_1512 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1512) : Nat.card (MulAut H) ≤ 10077696 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1512 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1512 ≤ 44998363226880 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order1512_nonsolvable_le

theorem ordinary_factor_bounds_1 {s : ℕ}
    (hs : s ∈ ([1008, 1080, 1092, 1224, 1320, 1404, 1512].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_1008 H hi hna he, cap_1008⟩
  · exact ⟨fun H hi hna he => @aut_1080 H hi hna he, cap_1080⟩
  · exact ⟨fun H hi hna he => @aut_1092 H hi hna he, cap_1092⟩
  · exact ⟨fun H hi hna he => @aut_1224 H hi hna he, cap_1224⟩
  · exact ⟨fun H hi hna he => @aut_1320 H hi hna he, cap_1320⟩
  · exact ⟨fun H hi hna he => @aut_1404 H hi hna he, cap_1404⟩
  · exact ⟨fun H hi hna he => @aut_1512 H hi hna he, cap_1512⟩

end Erdos1160.SeedFifteen
