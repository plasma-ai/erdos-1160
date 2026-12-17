module

public import Erdos1160.Classes

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderThreeHundredFiftyOne
import Erdos1160.SplitActionCount

import all Erdos1160.Order1728NormalSylow
import all Erdos1160.OrderSevenHundredTwo

/-!
# Groups of order 1404 with a normal odd Hall subgroup
-/

@[expose] public section

namespace Erdos1160

/-- A normal subgroup of order 351 gives at most 4,751,360 classes. -/
theorem gWith_order1404_normal_odd_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 351) 1404 ≤
      4751360 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbound (N Q : FiniteGrp.{0}) (hN : Nat.card N = 351) (hQ : Nat.card Q = 4) :
      gWith (HasSplitPresentation N Q) 1404 ≤ 128 ^ 2 := by
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 2 (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N Q 1404 128 2 (IsPGroup.of_card (n := 2) hQ)
      (rank_le_of_card_two_pow Q (a := 2) hQ) S
      (card_sylow_two_mulAut_order351_le hN S) (by decide)
  calc
    _ ≤ g 351 * (g 4 * 128 ^ 2) := normal_hall_splits_count (by decide) (by decide) hbound
    _ ≤ 4751360 := by
      rw [g_four]
      exact Nat.mul_le_mul_right _ g_three_hundred_fifty_one_le

end Erdos1160

/-- info: 'Erdos1160.gWith_order1404_normal_odd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1404_normal_odd_le
