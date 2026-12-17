module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order4680And6240SimpleCount
import all Erdos1160.Order4960And6072Nonsolvable
import all Erdos1160.Order5940SimpleCount
import all Erdos1160.Order6048SevenGeneratorBound
import all Erdos1160.Order6048SimpleCount
import all Erdos1160.Order6300SimpleCount
import all Erdos1160.Order6480Automorphisms
import all Erdos1160.Order6480SimpleCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedThirteenAffineNonsolvableCounts

/-! # Simple factors at orders 5940 to 6480 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_5940 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 5940) : Nat.card (MulAut H) ≤ 91125000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 540) (r := 3) (M := 45)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_5940 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 5940 ≤ 24535299769344000000 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order5940_simple_le

private theorem aut_5952 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 5952) : Nat.card (MulAut H) ≤ 29760 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_5952 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 5952 ≤ 9364762497484800 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedThirteen.gWith_order5952_nonsolvable_le

private theorem aut_6048 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 6048) : Nat.card (MulAut H) ≤ 5159780352 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_order6048_le H he hns

private theorem cap_6048 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 6048 ≤ 783557504099590347725722140 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order6048_simple_le

private theorem aut_6072 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 6072) : Nat.card (MulAut H) ≤ 12144 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_6072 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 6072 ≤ 316234143225 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order6072_nonsolvable_le

private theorem aut_6240 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 6240) : Nat.card (MulAut H) ≤ 110592000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 480) (r := 3) (M := 40)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_6240 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 6240 ≤ 20575793482388469922471875 := by
  exact (factor_count_le_simple _).trans gWith_order6240_simple_le

private theorem aut_6300 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 6300) : Nat.card (MulAut H) ≤ 3321506250000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 900) (r := 4) (M := 225)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_6300 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 6300 ≤ 748650358271961417600 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order6300_simple_le

private theorem aut_6480 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 6480) : Nat.card (MulAut H) ≤ 557256278016 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact Order12960.card_automorphisms_of_simple_order6480 H he hns

private theorem cap_6480 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 6480 ≤ 65601161591939568337526784 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order6480_simple_le

theorem ordinary_factor_bounds_8 {s : ℕ}
    (hs : s ∈ ([5940, 5952, 6048, 6072, 6240, 6300, 6480].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_5940 H hi hna he, cap_5940⟩
  · exact ⟨fun H hi hna he => @aut_5952 H hi hna he, cap_5952⟩
  · exact ⟨fun H hi hna he => @aut_6048 H hi hna he, cap_6048⟩
  · exact ⟨fun H hi hna he => @aut_6072 H hi hna he, cap_6072⟩
  · exact ⟨fun H hi hna he => @aut_6240 H hi hna he, cap_6240⟩
  · exact ⟨fun H hi hna he => @aut_6300 H hi hna he, cap_6300⟩
  · exact ⟨fun H hi hna he => @aut_6480 H hi hna he, cap_6480⟩

end Erdos1160.SeedFifteen
