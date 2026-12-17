module

public import Erdos1160.FifteenRemainderSocleReduction
public import Erdos1160.FiniteRangeSupportedRows
import all Erdos1160.SeedFourteenTwoSocleRows
import Erdos1160.Order21504NonsolvableCount
import Erdos1160.Order30720NonsolvableCount
import Erdos1160.Order32256NonsolvableCount

/-! # Three paid nonsolvable rows for exponent fifteen -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

def fifteenPaidNonsolvableOrders : Finset ℕ := {21504, 30720, 32256}

private def fifteenPaidNonsolvableCap : ℕ → ℕ
  | 21504 => 716558764273349600854981879681232854780477440
  | 30720 => 618268933283343887206104967413760
  | 32256 => 10062658461491608787733860221751039220945099581
  | _ => 0

private theorem fifteenPaidNonsolvableCap_bounds {n : ℕ} (hn : n ∈ fifteenPaidNonsolvableOrders) :
    dyadicRowWeight 13 n = 2 ∧
      gWith (fun G => ¬ Group.IsSolvable G) n ≤ fifteenPaidNonsolvableCap n := by
  simp only [fifteenPaidNonsolvableOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨by decide +kernel, gWith_order21504_nonsolvable_le⟩
  · exact ⟨by decide +kernel, gWith_order30720_nonsolvable_le⟩
  · exact ⟨by decide +kernel, gWith_order32256_nonsolvable_le⟩

theorem sum_single_socle_le_of_fifteenPaidNonsolvableOrders (s : Finset ℕ) :
    (∑ n ∈ s, dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n) ≤
      (∑ n ∈ s \ fifteenPaidNonsolvableOrders,
        dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n) +
        21558434451531153315044250890638956361385981562 := by
  let f (n : ℕ) := dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n
  have hpaid : (∑ n ∈ fifteenPaidNonsolvableOrders, f n) ≤
      21558434451531153315044250890638956361385981562 := by
    calc
      _ ≤ ∑ n ∈ fifteenPaidNonsolvableOrders, 2 * fifteenPaidNonsolvableCap n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hw, hc⟩ := fifteenPaidNonsolvableCap_bounds hn
        have hs : gWith SeedFourteen.HasSimpleRadicalSocle n ≤ gWith (fun G => ¬ Group.IsSolvable G) n :=
          Higman.gWith_le_of_order_cover fun _ _ h => h.1
        dsimp only [f]
        rw [hw]
        exact Nat.mul_le_mul_left _ (hs.trans hc)
      _ = _ := by norm_num [fifteenPaidNonsolvableOrders, sum_insert, fifteenPaidNonsolvableCap]
  have h := sum_sdiff (f := f) (inter_subset_left (s₂ := fifteenPaidNonsolvableOrders) (s₁ := s))
  rw [sdiff_inter_self_left] at h
  change (∑ n ∈ s, f n) ≤ (∑ n ∈ s \ fifteenPaidNonsolvableOrders, f n) + _
  rw [← h]
  exact Nat.add_le_add_left ((sum_le_sum_of_subset (inter_subset_right ..)).trans hpaid) _

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.sum_single_socle_le_of_fifteenPaidNonsolvableOrders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.sum_single_socle_le_of_fifteenPaidNonsolvableOrders
