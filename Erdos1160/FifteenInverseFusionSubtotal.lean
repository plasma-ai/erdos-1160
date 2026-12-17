module

public import Erdos1160.FifteenBinaryFrobeniusRows
public import Erdos1160.FifteenInverseFusionRows
public import Erdos1160.FifteenScreenedInverseFusionRows
import all Erdos1160.SeedFourteenTwoSocleRows

/-! # Removing the inverse-fusion solvable orders from the single-socle subtotal -/

@[expose] public section

open Finset
namespace Erdos1160.FiniteRange

def fifteenInverseFusionOrders : Finset ℕ :=
  [16960, 17360, 17556, 18032, 18560, 18576, 19968, 23112, 23616, 26496, 27200, 30192, 32136].toFinset

theorem nonsolvable_eq_zero_of_mem_fifteenInverseFusionOrders {n : ℕ} (hn : n ∈ fifteenInverseFusionOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  simp only [fifteenInverseFusionOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SeedFifteen.inverseFusion_zero_16960
  · exact SeedFifteen.inverseFusion_zero_17360
  · exact SeedFifteen.inverseFusion_zero_17556
  · exact SeedFifteen.inverseFusion_zero_18032
  · exact SeedFifteen.inverseFusion_zero_18560
  · exact SeedFifteen.inverseFusion_zero_18576
  · exact SeedFifteen.inverseFusion_zero_19968
  · exact SeedFifteen.inverseFusion_zero_23112
  · exact SeedFifteen.inverseFusion_zero_23616
  · exact SeedFifteen.inverseFusion_zero_26496
  · exact SeedFifteen.inverseFusion_zero_27200
  · exact SeedFifteen.inverseFusion_zero_30192
  · exact SeedFifteen.inverseFusion_zero_32136

private theorem sum_single_socle_eq_sdiff_inverse_fusion (s : Finset ℕ) :
    (∑ n ∈ s, dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n) =
      ∑ n ∈ s \ fifteenInverseFusionOrders,
        dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n := by
  classical
  symm
  apply sum_subset sdiff_subset
  intro n hn hout
  have hm : n ∈ fifteenInverseFusionOrders := by
    by_contra h
    exact hout (mem_sdiff.mpr ⟨hn, h⟩)
  have hs : gWith SeedFourteen.HasSimpleRadicalSocle n ≤ gWith (fun G => ¬ Group.IsSolvable G) n :=
    Higman.gWith_le_of_order_cover fun _ _ h => h.1
  rw [nonsolvable_eq_zero_of_mem_fifteenInverseFusionOrders hm] at hs
  rw [Nat.le_zero.mp hs, mul_zero]

/-- It suffices to bound the single-socle subtotal outside the thirteen inverse-fusion orders. -/
theorem cumulative_fifteen_lt_of_remaining_inverse_fusion_subtotal
    (hcount : (∑ n ∈ (((fifteenUnpaidCandidateOrders.filter SeedFourteen.remainingNonsolvable) \
        fifteenPaidNonsolvableOrders).filter (fun n => HasFrobeniusPrimeWitness n 2)) \ fifteenInverseFusionOrders,
        dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n) ≤
      38422369760812955181901706144845408621067417638) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  apply cumulative_fifteen_lt_of_binary_witness_single_socle_subtotal
  rw [sum_single_socle_eq_sdiff_inverse_fusion]
  exact hcount

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_remaining_inverse_fusion_subtotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_remaining_inverse_fusion_subtotal
