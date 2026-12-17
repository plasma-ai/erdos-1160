module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order2520CompleteCount
import all Erdos1160.Order2800Solvable
import all Erdos1160.Order2976NonsolvableCount
import all Erdos1160.Order3120NonsolvableCount
import all Erdos1160.Order3240NonsolvableCount
import all Erdos1160.Order3360NonsolvableCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue

/-! # Simple factors at orders 2520 to 3360 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_2520 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2520) : Nat.card (MulAut H) ≤ 373248000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_2520 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2520 ≤ 45115325229837292975 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.Order2520.gWith_order2520_nonsolvable_le

private theorem aut_2800 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2800) : Nat.card (MulAut H) ≤ 27000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 400) (r := 3) (M := 50)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_2800 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2800 ≤ 270064312619 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_order2800_le

private theorem aut_2976 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 2976) : Nat.card (MulAut H) ≤ 29760 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_2976 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2976 ≤ 285702681600 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order2976_nonsolvable_le

private theorem aut_3024 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 3024) : Nat.card (MulAut H) ≤ 10077696 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_3024 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 3024 ≤ 17417532568633344000 := by
  exact (catalogueCap_le (s := 3024) (by decide +kernel)).trans (by decide +kernel)

private theorem aut_3120 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 3120) : Nat.card (MulAut H) ≤ 110592000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_3120 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 3120 ≤ 4154880 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order3120_nonsolvable_le

private theorem aut_3240 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 3240) : Nat.card (MulAut H) ≤ 11019960576 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_3240 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 3240 ≤ 29384790574825800 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order3240_nonsolvable_le

private theorem aut_3360 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 3360) : Nat.card (MulAut H) ≤ 268738560000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_3360 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 3360 ≤ 2348752456704 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order3360_nonsolvable_le

theorem ordinary_factor_bounds_4 {s : ℕ}
    (hs : s ∈ ([2520, 2800, 2976, 3024, 3120, 3240, 3360].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_2520 H hi hna he, cap_2520⟩
  · exact ⟨fun H hi hna he => @aut_2800 H hi hna he, cap_2800⟩
  · exact ⟨fun H hi hna he => @aut_2976 H hi hna he, cap_2976⟩
  · exact ⟨fun H hi hna he => @aut_3024 H hi hna he, cap_3024⟩
  · exact ⟨fun H hi hna he => @aut_3120 H hi hna he, cap_3120⟩
  · exact ⟨fun H hi hna he => @aut_3240 H hi hna he, cap_3240⟩
  · exact ⟨fun H hi hna he => @aut_3360 H hi hna he, cap_3360⟩

end Erdos1160.SeedFifteen
