module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.IndexFiveMarkedSimpleCounts
import all Erdos1160.Order4080Count
import all Erdos1160.Order4200MarkedSylow
import all Erdos1160.Order4536Simple
import all Erdos1160.Order4620ReciprocalNormalizer
import all Erdos1160.Order4680And6240SimpleCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedThirteenAffineNonsolvableCounts

/-! # Simple factors at orders 4080 to 4896 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_4080 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 4080) : Nat.card (MulAut H) ≤ 3686400 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_4080 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 4080 ≤ 20922789888000 := by
  exact (factor_count_le_simple _).trans gWith_order4080_simple_le

private theorem aut_4200 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 4200) : Nat.card (MulAut H) ≤ 8100000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 600) (r := 4) (M := 50)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_4200 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 4200 ≤ 795745067024793600 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order4200_simple_le

private theorem aut_4536 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 4536) : Nat.card (MulAut H) ≤ 892616806656 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 648) (r := 4) (M := 162)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_4536 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 4536 ≤ 7160910155660613253120 := by
  exact gWith_order4536_nonabelian_simple_le

private theorem aut_4620 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 4620) : Nat.card (MulAut H) ≤ 9261000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 420) (r := 3) (M := 210)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_4620 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 4620 ≤ 848400 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedThirteen.gWith_order4620_nonsolvable_le

private theorem aut_4680 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 4680) : Nat.card (MulAut H) ≤ 110592000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 360) (r := 3) (M := 40)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_4680 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 4680 ≤ 319830986772877770815625 := by
  exact (factor_count_le_simple _).trans gWith_order4680_simple_le

private theorem aut_4800 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 4800) : Nat.card (MulAut H) ≤ 2764800000000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_4800 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 4800 ≤ 25141503019537458118656 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order4800_simple_le

private theorem aut_4896 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 4896) : Nat.card (MulAut H) ≤ 4896 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_4896 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 4896 ≤ 1265044526167552 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedThirteen.gWith_order4896_nonsolvable_le

theorem ordinary_factor_bounds_6 {s : ℕ}
    (hs : s ∈ ([4080, 4200, 4536, 4620, 4680, 4800, 4896].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_4080 H hi hna he, cap_4080⟩
  · exact ⟨fun H hi hna he => @aut_4200 H hi hna he, cap_4200⟩
  · exact ⟨fun H hi hna he => @aut_4536 H hi hna he, cap_4536⟩
  · exact ⟨fun H hi hna he => @aut_4620 H hi hna he, cap_4620⟩
  · exact ⟨fun H hi hna he => @aut_4680 H hi hna he, cap_4680⟩
  · exact ⟨fun H hi hna he => @aut_4800 H hi hna he, cap_4800⟩
  · exact ⟨fun H hi hna he => @aut_4896 H hi hna he, cap_4896⟩

end Erdos1160.SeedFifteen
