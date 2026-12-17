module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order660Count
import all Erdos1160.Order720SimpleFactorCap
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.OrderOneHundredSixtyEight
import all Erdos1160.OrderOneThousandEightSplitFiveHundredFour
import all Erdos1160.OrderThreeHundredSixtyAlternatingCount
import all Erdos1160.OrderThreeHundredThirtySix
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SimpleOrderSixty

/-! # Simple factors at orders 60 to 720 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_60 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 60) : Nat.card (MulAut H) ≤ 120 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_60 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 60 ≤ 1 := by
  exact (factor_count_le_simple _).trans simple_order_sixty_classes_le

private theorem aut_168 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 168) : Nat.card (MulAut H) ≤ 336 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_168 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 168 ≤ 1400 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_one_hundred_sixty_eight_le_1400

private theorem aut_336 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 336) : Nat.card (MulAut H) ≤ 336 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_336 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 336 ≤ 93864 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_three_hundred_thirty_six_le_93864

private theorem aut_360 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 360) : Nat.card (MulAut H) ≤ 4320 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_360 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 360 ≤ 252000 := by
  exact (factor_count_le_simple _).trans order_three_hundred_sixty_simple_classes_le_252000

private theorem aut_504 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 504) : Nat.card (MulAut H) ≤ 362880 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_504 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 504 ≤ 311040 := by
  exact (factor_count_le_simple _).trans simple_five_hundred_four_classes_le_311040

private theorem aut_660 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 660) : Nat.card (MulAut H) ≤ 1320 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_660 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 660 ≤ 660 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans order660_le

private theorem aut_720 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 720) : Nat.card (MulAut H) ≤ 2985984 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_720 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 720 ≤ 14666400 := by
  exact order720_simple_factor_cap

theorem ordinary_factor_bounds_0 {s : ℕ}
    (hs : s ∈ ([60, 168, 336, 360, 504, 660, 720].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_60 H hi hna he, cap_60⟩
  · exact ⟨fun H hi hna he => @aut_168 H hi hna he, cap_168⟩
  · exact ⟨fun H hi hna he => @aut_336 H hi hna he, cap_336⟩
  · exact ⟨fun H hi hna he => @aut_360 H hi hna he, cap_360⟩
  · exact ⟨fun H hi hna he => @aut_504 H hi hna he, cap_504⟩
  · exact ⟨fun H hi hna he => @aut_660 H hi hna he, cap_660⟩
  · exact ⟨fun H hi hna he => @aut_720 H hi hna he, cap_720⟩

end Erdos1160.SeedFifteen
