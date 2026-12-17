module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order1560
import all Erdos1160.Order1620NonsolvableCount
import all Erdos1160.Order1680Nonsolvable
import all Erdos1160.Order1716Count
import all Erdos1160.Order1920Nonsolvable
import all Erdos1160.Order1980Count
import all Erdos1160.Order2016Nonsolvable
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue

/-! # Simple factors at orders 1560 to 2016 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_1560 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1560) : Nat.card (MulAut H) ≤ 230400 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1560 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1560 ≤ 5760 := by
  exact (factor_count_le_nonsolvable _).trans gWith_nonsolvable_order1560_le

private theorem aut_1620 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1620) : Nat.card (MulAut H) ≤ 11019960576 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1620 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1620 ≤ 168634534392 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order1620_nonsolvable_le

private theorem aut_1680 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1680) : Nat.card (MulAut H) ≤ 373248000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1680 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1680 ≤ 32563787904 := by
  exact (factor_count_le_nonsolvable _).trans gWith_nonsolvable_order1680_le

private theorem aut_1716 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1716) : Nat.card (MulAut H) ≤ 627264 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1716 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1716 ≤ 12936 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_order1716_le

private theorem aut_1920 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1920) : Nat.card (MulAut H) ≤ 21743271936 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1920 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1920 ≤ 3616362463232 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order1920_nonsolvable_le

private theorem aut_1980 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 1980) : Nat.card (MulAut H) ≤ 91125000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_1980 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 1980 ≤ 99540 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order1980_nonsolvable_le

private theorem aut_2016 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2016) : Nat.card (MulAut H) ≤ 10077696 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_2016 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2016 ≤ 2514758205440 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order2016_nonsolvable_le

theorem ordinary_factor_bounds_2 {s : ℕ}
    (hs : s ∈ ([1560, 1620, 1680, 1716, 1920, 1980, 2016].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_1560 H hi hna he, cap_1560⟩
  · exact ⟨fun H hi hna he => @aut_1620 H hi hna he, cap_1620⟩
  · exact ⟨fun H hi hna he => @aut_1680 H hi hna he, cap_1680⟩
  · exact ⟨fun H hi hna he => @aut_1716 H hi hna he, cap_1716⟩
  · exact ⟨fun H hi hna he => @aut_1920 H hi hna he, cap_1920⟩
  · exact ⟨fun H hi hna he => @aut_1980 H hi hna he, cap_1980⟩
  · exact ⟨fun H hi hna he => @aut_2016 H hi hna he, cap_2016⟩

end Erdos1160.SeedFifteen
