module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.FifteenSpecialFactorAutomorphisms
import all Erdos1160.MarkedSylowSimpleCounts
import all Erdos1160.Order6720SimpleCount
import all Erdos1160.Order6804SimpleCount
import all Erdos1160.Order6888SimpleCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedThirteenAffineNonsolvableCounts
import all Erdos1160.SeedThirteenNormalizerIncidenceRows
import all Erdos1160.SeedThirteenRepeatedCycleRows

/-! # Simple factors at orders 6720 to 7080 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_6720 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 6720) : Nat.card (MulAut H) ≤ 268738560000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 960) (r := 4) (M := 120)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_6720 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 6720 ≤ 46009701534740225458176000 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order6720_simple_le

private theorem aut_6804 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 6804) : Nat.card (MulAut H) ≤ 892616806656 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 972) (r := 4) (M := 162)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_6804 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 6804 ≤ 213458046676875 := by
  exact (factor_count_le_simple _).trans gWith_order6804_simple_le

private theorem aut_6840 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 6840) : Nat.card (MulAut H) ≤ 129600 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 19) (q := 360) (r := 2) (M := 20)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_6840 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 6840 ≤ 7113748664442000 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedThirteen.gWith_order6840_nonsolvable_le

private theorem aut_6888 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 6888) : Nat.card (MulAut H) ≤ 68880 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_6888 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 6888 ≤ 24961276182528000 := by
  exact (factor_count_le_simple _).trans gWith_order6888_simple_le

private theorem aut_7020 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 7020) : Nat.card (MulAut H) ≤ 34012224 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 540) (r := 3) (M := 27)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_7020 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 7020 ≤ 1723680 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedThirteen.repeatedCycle_nonsolvable_7020

private theorem aut_7056 (H : FiniteGrp.{0}) [IsSimpleGroup H] (_hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 7056) : Nat.card (MulAut H) ≤ 8916100448256 := by
  exact card_mulAut_order7056_le H he

private theorem cap_7056 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 7056 ≤ 7409940437251200452198400 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order7056_simple_le

private theorem aut_7080 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 7080) : Nat.card (MulAut H) ≤ 205320 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_7080 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 7080 ≤ 1560 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedThirteen.incidence_nonsolvable_7080

theorem ordinary_factor_bounds_9 {s : ℕ}
    (hs : s ∈ ([6720, 6804, 6840, 6888, 7020, 7056, 7080].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_6720 H hi hna he, cap_6720⟩
  · exact ⟨fun H hi hna he => @aut_6804 H hi hna he, cap_6804⟩
  · exact ⟨fun H hi hna he => @aut_6840 H hi hna he, cap_6840⟩
  · exact ⟨fun H hi hna he => @aut_6888 H hi hna he, cap_6888⟩
  · exact ⟨fun H hi hna he => @aut_7020 H hi hna he, cap_7020⟩
  · exact ⟨fun H hi hna he => @aut_7056 H hi hna he, cap_7056⟩
  · exact ⟨fun H hi hna he => @aut_7080 H hi hna he, cap_7080⟩

end Erdos1160.SeedFifteen
