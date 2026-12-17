module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.Order8100SimpleCount
import all Erdos1160.Order8400SquareSylow
import all Erdos1160.Order9072NonsolvableCount
import all Erdos1160.Order9360SylowMover
import all Erdos1160.SeedFourteenAdditionalIncidenceRows
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenLinkedPrimeLifts
import all Erdos1160.SeedFourteenPrimeSquareLocalRows
import all Erdos1160.SeedFourteenProperCatalogue

/-! # Simple factors at orders 8100 to 9660 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_8100 (H : FiniteGrp.{0}) [IsSimpleGroup H] (_hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 8100) : Nat.card (MulAut H) ≤ 8368282562400 := by
  exact card_mulAut_order8100_le he

private theorem cap_8100 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 8100 ≤ 17815005420160063192200720 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedThirteen.gWith_order8100_simple_le

private theorem aut_8400 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 8400) : Nat.card (MulAut H) ≤ 33177600000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1200) (r := 4) (M := 400)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_8400 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 8400 ≤
      1298923413753892741882031250000000 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order8400_simple_le

private theorem aut_8820 (H : FiniteGrp.{0}) [IsSimpleGroup H] (_hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 8820) : Nat.card (MulAut H) ≤ 6051657497760000 := by
  exact aut_le_of_prime_generator_bound (p := 7) (r := 4) he (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)

private theorem cap_8820 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 8820 ≤ 27521280 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_le_8820

private theorem aut_9072 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 9072) : Nat.card (MulAut H) ≤ 892616806656 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1296) (r := 4) (M := 162)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_9072 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 9072 ≤
      2081326320837352436294975488 := by
  exact gWith_order9072_nonabelian_simple_le

private theorem aut_9240 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 9240) : Nat.card (MulAut H) ≤ 9261000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 840) (r := 3) (M := 210)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_9240 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 9240 ≤ 690655175256 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_order9240_le

private theorem aut_9360 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 9360) : Nat.card (MulAut H) ≤ 110592000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 720) (r := 3) (M := 40)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_9360 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 9360 ≤
      159683015719016770736580078592 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order9360_simple_le

private theorem aut_9660 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 9660) : Nat.card (MulAut H) ≤ 2371600 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 23) (q := 420) (r := 2) (M := 70)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_9660 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 9660 ≤ 108000 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_le_9660

theorem ordinary_factor_bounds_11 {s : ℕ}
    (hs : s ∈ ([8100, 8400, 8820, 9072, 9240, 9360, 9660].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_8100 H hi hna he, cap_8100⟩
  · exact ⟨fun H hi hna he => @aut_8400 H hi hna he, cap_8400⟩
  · exact ⟨fun H hi hna he => @aut_8820 H hi hna he, cap_8820⟩
  · exact ⟨fun H hi hna he => @aut_9072 H hi hna he, cap_9072⟩
  · exact ⟨fun H hi hna he => @aut_9240 H hi hna he, cap_9240⟩
  · exact ⟨fun H hi hna he => @aut_9360 H hi hna he, cap_9360⟩
  · exact ⟨fun H hi hna he => @aut_9660 H hi hna he, cap_9660⟩

end Erdos1160.SeedFifteen
