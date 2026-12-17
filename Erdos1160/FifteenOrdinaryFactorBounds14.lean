module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order13440Nonsolvable
import all Erdos1160.Order13608SimpleCount
import all Erdos1160.Order13800SimpleCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.OrderElevenThreeSocleCounts
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenOrder14784
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSharedSylowActions
import all Erdos1160.SeedFourteenThirteenPairCatalogue

/-! # Simple factors at orders 13440 to 14784 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_13440 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 13440) : Nat.card (MulAut H) ≤ 1100753141760000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1920) (r := 4) (M := 960)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_13440 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 13440 ≤ 484638464739065067821056 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.simple_order13440_le

private theorem aut_13500 (H : FiniteGrp.{0}) [IsSimpleGroup H] (_hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 13500) : Nat.card (MulAut H) ≤ 448403343750000000000 := by
  exact aut_le_of_prime_generator_bound (p := 5) (r := 5) he (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)

private theorem cap_13500 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 13500 ≤ 2859571880895625560064 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order13500_simple_le

private theorem aut_13608 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 13608) : Nat.card (MulAut H) ≤ 892616806656 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1944) (r := 4) (M := 162)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_13608 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 13608 ≤ 1541080238620485084512256 := by
  exact (factor_count_le_simple _).trans gWith_order13608_simple_le

private theorem aut_13800 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 13800) : Nat.card (MulAut H) ≤ 287496000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 23) (q := 600) (r := 3) (M := 300)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_13800 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 13800 ≤
      18174407807933446339650288852992 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order13800_simple_le

private theorem aut_13860 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 13860) : Nat.card (MulAut H) ≤ 9261000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 1260) (r := 3) (M := 210)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_13860 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 13860 ≤ 34932776 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_order13860_le

private theorem aut_14040 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 14040) : Nat.card (MulAut H) ≤ 110592000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 1080) (r := 3) (M := 40)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_14040 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 14040 ≤
      7626689710605412617296003894 := by
  exact (factor_count_le_nonsolvable _).trans
    Erdos1160.SeedFourteen.nonsolvable_thirteen_catalogue_14040

private theorem aut_14784 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 14784) : Nat.card (MulAut H) ≤ 303464448000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 1344) (r := 3) (M := 672)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_14784 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 14784 ≤ 1363065347897281984 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_le_14784

theorem ordinary_factor_bounds_14 {s : ℕ}
    (hs : s ∈ ([13440, 13500, 13608, 13800, 13860, 14040, 14784].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_13440 H hi hna he, cap_13440⟩
  · exact ⟨fun H hi hna he => @aut_13500 H hi hna he, cap_13500⟩
  · exact ⟨fun H hi hna he => @aut_13608 H hi hna he, cap_13608⟩
  · exact ⟨fun H hi hna he => @aut_13800 H hi hna he, cap_13800⟩
  · exact ⟨fun H hi hna he => @aut_13860 H hi hna he, cap_13860⟩
  · exact ⟨fun H hi hna he => @aut_14040 H hi hna he, cap_14040⟩
  · exact ⟨fun H hi hna he => @aut_14784 H hi hna he, cap_14784⟩

end Erdos1160.SeedFifteen
