module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order15840Nonsolvable
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenOrder15120
import all Erdos1160.SeedFourteenOrder16380
import all Erdos1160.SeedFourteenPrimeSuccessorCaps
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSylowActionCaps
import all Erdos1160.SeedFourteenTransitive15600

/-! # Simple factors at orders 14880 to 16380 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_14880 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 14880) : Nat.card (MulAut H) ≤ 921600 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 31) (q := 480) (r := 2) (M := 32)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_14880 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 14880 ≤ 22481059424730751231 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order14880_simple_le

private theorem aut_15120 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 15120) : Nat.card (MulAut H) ≤ 110199605760000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 2160) (r := 4) (M := 540)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_15120 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 15120 ≤
      4953615037989573023204058327525120 := by
  exact (factor_count_le_simple _).trans Erdos1160.Order15120.simple_le

private theorem aut_15400 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 15400) : Nat.card (MulAut H) ≤ 1000000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 1400) (r := 3) (M := 100)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_15400 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 15400 ≤ 13168189440000 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order15400_simple_le

private theorem aut_15600 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 15600) : Nat.card (MulAut H) ≤ 46656000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 1200) (r := 3) (M := 300)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_15600 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 15600 ≤
      124039586174130409115258231885832 := by
  exact (factor_count_le_simple _).trans Erdos1160.Order15600.transitive_simple_le

private theorem aut_15840 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 15840) : Nat.card (MulAut H) ≤ 2985984000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 1440) (r := 3) (M := 144)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_15840 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 15840 ≤
      5936085358712840080261230468750 := by
  exact (factor_count_le_simple _).trans Erdos1160.Order15840.simple_count

private theorem aut_16380 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 16380) : Nat.card (MulAut H) ≤ 2000376000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 1260) (r := 3) (M := 105)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_16380 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 16380 ≤ 34604168 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_le_16380

theorem ordinary_factor_bounds_15 {s : ℕ}
    (hs : s ∈ ([14880, 15120, 15400, 15600, 15840, 16380].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_14880 H hi hna he, cap_14880⟩
  · exact ⟨fun H hi hna he => @aut_15120 H hi hna he, cap_15120⟩
  · exact ⟨fun H hi hna he => @aut_15400 H hi hna he, cap_15400⟩
  · exact ⟨fun H hi hna he => @aut_15600 H hi hna he, cap_15600⟩
  · exact ⟨fun H hi hna he => @aut_15840 H hi hna he, cap_15840⟩
  · exact ⟨fun H hi hna he => @aut_16380 H hi hna he, cap_16380⟩

end Erdos1160.SeedFifteen
