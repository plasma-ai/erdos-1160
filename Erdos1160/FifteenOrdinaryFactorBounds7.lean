module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.IndexFiveMarkedSimpleCounts
import all Erdos1160.MarkedSylowSimpleCounts
import all Erdos1160.Order4960And6072Nonsolvable
import all Erdos1160.Order5040SimpleCount
import all Erdos1160.Order5616SimpleCount
import all Erdos1160.Order5760FourFiveAutomorphisms
import all Erdos1160.Order5760SimpleCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue

/-! # Simple factors at orders 4960 to 5880 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_4960 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 4960) : Nat.card (MulAut H) ≤ 29760 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_4960 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 4960 ≤ 191898783962510625 := by
  exact (factor_count_le_nonsolvable _).trans gWith_order4960_nonsolvable_le

private theorem aut_5040 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 5040) : Nat.card (MulAut H) ≤ 268738560000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_5040 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 5040 ≤ 6085711561766702874886144 := by
  exact gWith_order5040_nonabelian_simple_le

private theorem aut_5400 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 5400) : Nat.card (MulAut H) ≤ 3936600000000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_5400 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 5400 ≤ 63031187037886616740294656 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order5400_simple_le

private theorem aut_5600 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 5600) : Nat.card (MulAut H) ≤ 33177600000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 800) (r := 4) (M := 400)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_5600 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 5600 ≤ 795745067024793600 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order5600_simple_le

private theorem aut_5616 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 5616) : Nat.card (MulAut H) ≤ 5159780352 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 432) (r := 3) (M := 144)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_5616 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 5616 ≤ 390145172402821632 := by
  exact gWith_order5616_nonabelian_simple_le

private theorem aut_5760 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 5760) : Nat.card (MulAut H) ≤ 21743271936 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_order5760_le_of_four_fives H he hns

private theorem cap_5760 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 5760 ≤ 5648944627190568517632000 := by
  exact (factor_count_le_simple _).trans gWith_order5760_simple_le

private theorem aut_5880 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 5880) : Nat.card (MulAut H) ≤ 377801998336 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 1176) (r := 4) (M := 196)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_5880 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 5880 ≤ 178175756705300640000 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order5880_simple_le

theorem ordinary_factor_bounds_7 {s : ℕ}
    (hs : s ∈ ([4960, 5040, 5400, 5600, 5616, 5760, 5880].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_4960 H hi hna he, cap_4960⟩
  · exact ⟨fun H hi hna he => @aut_5040 H hi hna he, cap_5040⟩
  · exact ⟨fun H hi hna he => @aut_5400 H hi hna he, cap_5400⟩
  · exact ⟨fun H hi hna he => @aut_5600 H hi hna he, cap_5600⟩
  · exact ⟨fun H hi hna he => @aut_5616 H hi hna he, cap_5616⟩
  · exact ⟨fun H hi hna he => @aut_5760 H hi hna he, cap_5760⟩
  · exact ⟨fun H hi hna he => @aut_5880 H hi hna he, cap_5880⟩

end Erdos1160.SeedFifteen
