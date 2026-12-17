module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.CumulativeTwelveTwiceSixtyPrime
import all Erdos1160.Order3420NonsolvableCount
import all Erdos1160.Order3696Count
import all Erdos1160.Order3840Nonsolvable
import all Erdos1160.Order3960NonsolvableCount
import all Erdos1160.Order4032NonsolvableCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue

/-! # Simple factors at orders 3420 to 4032 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_3420 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 3420) : Nat.card (MulAut H) ≤ 6840 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_3420 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 3420 ≤ 711374856199236 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_order3420_le

private theorem aut_3432 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 3432) : Nat.card (MulAut H) ≤ 627264 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_3432 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 3432 ≤ 0 := by
  exact (catalogueCap_le (s := 3432) (by decide +kernel)).trans (by decide +kernel)

private theorem aut_3480 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 3480) : Nat.card (MulAut H) ≤ 24360 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_3480 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 3480 ≤ 1536 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_order3480_le

private theorem aut_3696 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 3696) : Nat.card (MulAut H) ≤ 175616000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 336) (r := 3) (M := 56)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_3696 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 3696 ≤ 1501824 := by
  exact (Set.ncard_le_ncard (Set.image_mono fun _ hh => hh.1) (classes_finite _)).trans
    g_order3696_le

private theorem aut_3840 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 3840) : Nat.card (MulAut H) ≤ 21743271936 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 768) (r := 4) (M := 96)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_3840 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 3840 ≤ 7160294597984256 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order3840_nonsolvable_le

private theorem aut_3960 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 3960) : Nat.card (MulAut H) ≤ 91125000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_3960 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 3960 ≤ 11586954240 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order3960_nonsolvable_le

private theorem aut_4032 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 4032) : Nat.card (MulAut H) ≤ 65548320768 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_4032 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 4032 ≤ 922797700471728512 := by
  apply le_trans _ gWith_order4032_nonsolvable_simple_le
  apply Higman.gWith_le_of_order_cover
  rintro H _ ⟨hi, hna⟩
  let : IsSimpleGroup H := hi
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact ⟨hns, hi⟩

theorem ordinary_factor_bounds_5 {s : ℕ}
    (hs : s ∈ ([3420, 3432, 3480, 3696, 3840, 3960, 4032].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_3420 H hi hna he, cap_3420⟩
  · exact ⟨fun H hi hna he => @aut_3432 H hi hna he, cap_3432⟩
  · exact ⟨fun H hi hna he => @aut_3480 H hi hna he, cap_3480⟩
  · exact ⟨fun H hi hna he => @aut_3696 H hi hna he, cap_3696⟩
  · exact ⟨fun H hi hna he => @aut_3840 H hi hna he, cap_3840⟩
  · exact ⟨fun H hi hna he => @aut_3960 H hi hna he, cap_3960⟩
  · exact ⟨fun H hi hna he => @aut_4032 H hi hna he, cap_4032⟩

end Erdos1160.SeedFifteen
