module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order7200SimpleCount
import all Erdos1160.Order7560SevenGenerator
import all Erdos1160.Order7800ThirteenPair
import all Erdos1160.Order7920SimpleCount
import all Erdos1160.Order8064SimpleCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedThirteenNormalizerIncidenceRows

/-! # Simple factors at orders 7200 to 8064 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_7200 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 7200) : Nat.card (MulAut H) ≤ 9331200000000 := by
  have hm : Nat.card H ∈ catalogueOrders ∪ extraOrders := by rw [he]; decide +kernel
  have ha := markedAut_sound H inferInstance hna hm
  rw [he] at ha
  exact ha.trans (by decide +kernel)

private theorem cap_7200 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 7200 ≤ 25141503019537458118656 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order7200_simple_le

private theorem aut_7392 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 7392) : Nat.card (MulAut H) ≤ 175616000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 672) (r := 3) (M := 56)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_7392 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 7392 ≤ 2632499724288 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedThirteen.incidence_nonsolvable_7392

private theorem aut_7560 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 7560) : Nat.card (MulAut H) ≤ 110199605760000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1080) (r := 4) (M := 540)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_7560 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 7560 ≤ 2822326781995470563573760 := by
  exact (factor_count_le_simple _).trans Erdos1160.Order7560.simple_count_le

private theorem aut_7800 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 7800) : Nat.card (MulAut H) ≤ 46656000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 600) (r := 3) (M := 300)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_7800 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 7800 ≤ 90074500185897175 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.simple_pair_le_7800

private theorem aut_7920 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 7920) : Nat.card (MulAut H) ≤ 2985984000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 720) (r := 3) (M := 144)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_7920 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 7920 ≤ 7817067140941934611391250 := by
  exact (factor_count_le_simple _).trans gWith_order7920_simple_le

private theorem aut_7980 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 7980) : Nat.card (MulAut H) ≤ 54010152000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 19) (q := 420) (r := 3) (M := 210)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_7980 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 7980 ≤ 93600 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedThirteen.incidence_nonsolvable_7980

private theorem aut_8064 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 8064) : Nat.card (MulAut H) ≤ 8916100448256 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1152) (r := 4) (M := 288)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_8064 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 8064 ≤ 3800997510231307918694400 := by
  exact (factor_count_le_simple _).trans gWith_order8064_simple_le

theorem ordinary_factor_bounds_10 {s : ℕ}
    (hs : s ∈ ([7200, 7392, 7560, 7800, 7920, 7980, 8064].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_7200 H hi hna he, cap_7200⟩
  · exact ⟨fun H hi hna he => @aut_7392 H hi hna he, cap_7392⟩
  · exact ⟨fun H hi hna he => @aut_7560 H hi hna he, cap_7560⟩
  · exact ⟨fun H hi hna he => @aut_7800 H hi hna he, cap_7800⟩
  · exact ⟨fun H hi hna he => @aut_7920 H hi hna he, cap_7920⟩
  · exact ⟨fun H hi hna he => @aut_7980 H hi hna he, cap_7980⟩
  · exact ⟨fun H hi hna he => @aut_8064 H hi hna he, cap_8064⟩

end Erdos1160.SeedFifteen
