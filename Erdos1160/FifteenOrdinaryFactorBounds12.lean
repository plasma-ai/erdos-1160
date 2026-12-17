module

public import Erdos1160.FifteenOrdinaryFactorData
import all Erdos1160.Order10920Nonsolvable
import all Erdos1160.Order11340SimpleCount
import all Erdos1160.Order11760SquareSylow
import all Erdos1160.Order11880NonsolvableCount
import all Erdos1160.Order8100MarkedAutomorphisms
import all Erdos1160.Order9828SimpleCount
import all Erdos1160.SeedFourteenFourSimpleFactors
import all Erdos1160.SeedFourteenOrder10944
import all Erdos1160.SeedFourteenOrder11200
import all Erdos1160.SeedFourteenProperCatalogue

/-! # Simple factors at orders 9828 to 11880 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem aut_9828 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 9828) : Nat.card (MulAut H) ≤ 93329542656 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 756) (r := 3) (M := 378)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_9828 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 9828 ≤ 10640780605471889341497600 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order9828_simple_le

private theorem aut_10920 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 10920) : Nat.card (MulAut H) ≤ 2000376000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 840) (r := 3) (M := 105)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_10920 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 10920 ≤ 88043733432 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_order10920_le

private theorem aut_10944 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 10944) : Nat.card (MulAut H) ≤ 5159780352 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 19) (q := 576) (r := 3) (M := 96)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_10944 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 10944 ≤
      104732873507076919482061651968000 := by
  exact (factor_count_le_simple _).trans Erdos1160.Order10944.simple_le

private theorem aut_11200 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 11200) : Nat.card (MulAut H) ≤ 33177600000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1600) (r := 4) (M := 400)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_11200 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 11200 ≤
      139745591765600509126036684800 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_le_11200

private theorem aut_11340 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 11340) : Nat.card (MulAut H) ≤ 32520160641024 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 2268) (r := 5) (M := 126)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_11340 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 11340 ≤
      169523465559908511074556789453120 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order11340_simple_le

private theorem aut_11760 (H : FiniteGrp.{0}) [IsSimpleGroup H] (_hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 11760) : Nat.card (MulAut H) ≤ 19126226165760000 := by
  exact aut_le_of_prime_generator_bound (p := 7) (r := 4) he (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)

private theorem cap_11760 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 11760 ≤
      169931421984861205425621461875824 := by
  exact (factor_count_le_simple _).trans Erdos1160.SeedFourteen.gWith_order11760_simple_le

private theorem aut_11880 (H : FiniteGrp.{0}) [IsSimpleGroup H] (hna : ¬ IsMulCommutative H)
    (he : Nat.card H = 11880) : Nat.card (MulAut H) ≤ 157464000000 := by
  have hns : ¬ Group.IsSolvable H := fun hs => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 1080) (r := 3) (M := 540)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

private theorem cap_11880 :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 11880 ≤ 19377031101386768 := by
  exact (factor_count_le_nonsolvable _).trans Erdos1160.SeedFourteen.nonsolvable_order11880_le

theorem ordinary_factor_bounds_12 {s : ℕ}
    (hs : s ∈ ([9828, 10920, 10944, 11200, 11340, 11760, 11880].toFinset : Finset ℕ)) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun H hi hna he => @aut_9828 H hi hna he, cap_9828⟩
  · exact ⟨fun H hi hna he => @aut_10920 H hi hna he, cap_10920⟩
  · exact ⟨fun H hi hna he => @aut_10944 H hi hna he, cap_10944⟩
  · exact ⟨fun H hi hna he => @aut_11200 H hi hna he, cap_11200⟩
  · exact ⟨fun H hi hna he => @aut_11340 H hi hna he, cap_11340⟩
  · exact ⟨fun H hi hna he => @aut_11760 H hi hna he, cap_11760⟩
  · exact ⟨fun H hi hna he => @aut_11880 H hi hna he, cap_11880⟩

end Erdos1160.SeedFifteen
