module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order12096NonsolvableFull
import all Erdos1160.Order13200Simple
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.SeedFourteenAdditionalSocleRows
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenOrder12600
import all Erdos1160.SeedFourteenPrimeSuccessorCaps
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSharedSylowActions
import all Erdos1160.SeedFourteenThirteenPairCatalogue

/-! # Simple factors at orders 12000 to 13200 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_12000 (H : FiniteGrp.{0}) [IsSimpleGroup H] (_hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 12000) : Nat.card (MulAut H) ≤ 248832000000000000000 := by
  exact aut_le_of_prime_generator_bound (p := 5) (r := 5) he (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)

private theorem cap_12000 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 12000 ≤ 1420653834332185600 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order12000_simple_le

private theorem aut_12012 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 12012) : Nat.card (MulAut H) ≤ 474552000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 1092) (r := 3) (M := 78)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_12012 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 12012 ≤ 406224 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_le_12012

private theorem aut_12096 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 12096) : Nat.card (MulAut H) ≤ 8916100448256 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1728) (r := 4) (M := 288)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_12096 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 12096 ≤
      8350049712444434666171337277440000 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order12096_simple_le

private theorem aut_12180 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 12180) : Nat.card (MulAut H) ≤ 705600 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 29) (q := 420) (r := 2) (M := 30)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_12180 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 12180 ≤ 606917269909048575 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order12180_simple_le

private theorem aut_12480 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 12480) : Nat.card (MulAut H) ≤ 110592000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 960) (r := 3) (M := 40)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_12480 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 12480 ≤
      1038892388719321279711384472721 := by
  exact (factor_count_le_nonsolvable _).trans
    Erdos1160.SeedFourteen.nonsolvable_thirteen_catalogue_12480

private theorem aut_12600 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 12600) : Nat.card (MulAut H) ≤ 3321506250000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1800) (r := 4) (M := 225)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_12600 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 12600 ≤
      280644915262898628735393722283925961 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.Order12600.gWith_order12600_nonsolvable_le

private theorem aut_13200 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 13200) : Nat.card (MulAut H) ≤ 1000000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 1200) (r := 3) (M := 100)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_13200 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 13200 ≤ 669791922064496 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_order13200_le

theorem ordinary_factor_bounds_13 {s : ℕ}
    (hs : s ∈ ([12000, 12012, 12096, 12180, 12480, 12600, 13200].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_12000 H hi hna he, cap_12000⟩
  · exact ⟨fun H hi hna he => @aut_12012 H hi hna he, cap_12012⟩
  · exact ⟨fun H hi hna he => @aut_12096 H hi hna he, cap_12096⟩
  · exact ⟨fun H hi hna he => @aut_12180 H hi hna he, cap_12180⟩
  · exact ⟨fun H hi hna he => @aut_12480 H hi hna he, cap_12480⟩
  · exact ⟨fun H hi hna he => @aut_12600 H hi hna he, cap_12600⟩
  · exact ⟨fun H hi hna he => @aut_13200 H hi hna he, cap_13200⟩

end Erdos1160.SeedFifteen
