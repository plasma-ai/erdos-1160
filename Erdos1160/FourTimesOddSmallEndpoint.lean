module

public import Erdos1160.FourTimesOddTransferCount

import all Erdos1160.OddFifteenPointwise
import Erdos1160.TwiceOddSmallActionBudget
import OddOrder.FeitThompson

/-! # The exponent-twelve comparison for orders four times an odd integer -/

@[expose] public section

namespace Erdos1160

/-- At exponent twelve, the existing odd-order and Sylow action bounds pay for
both binary complements of the odd Hall subgroup. -/
theorem g_four_mul_odd_le_g_two_pow_twelve_of_not_three_dvd {q : ℕ}
    (hq : Odd q) (h3 : ¬ 3 ∣ q) (hqm : 4 * q ≤ 2 ^ 12) :
    g (4 * q) ≤ g (2 ^ 12) := by
  have hq10 : q ≤ 2 ^ 10 := by omega
  have hkernel : g q ≤ 2 ^ 35 :=
    g_odd_le_smallOddChiefBudget hq hq10 (by decide) (by decide)
  have hcap : (2 ^ 13 + (2 ^ 13) ^ 2) * 2 ^ 35 ≤ Higman.higmanLowerBoundEval 12 := by
    decide +kernel
  calc
    _ ≤ gWith (HasNormalSolvable q) (4 * q) := by
      apply Set.ncard_le_ncard _ (classesWith_finite _ _)
      rintro _ ⟨G, hG, rfl⟩
      obtain ⟨K, hnormal, hK⟩ := exists_normal_odd_hall_of_card_four_mul hq h3 hG
      exact ⟨G, ⟨hG, K, hnormal, OddOrder.feitThompson (hK ▸ hq), hK⟩, rfl⟩
    _ ≤ (2 ^ 13 + (2 ^ 13) ^ 2) * g q := by
      apply gWith_four_mul_normal_solvable_le_of_sylow_aut_bound hq
      intro K hK S
      have hodd : Odd (Nat.card K) := hK ▸ hq
      have h := card_sylow_mulAut_le_prod_linear_of_not_dvd_card hodd.not_two_dvd_nat S
      rw [hK] at h
      exact h.trans (twiceOddSylowProduct_le hq hq10 (by decide) (by decide))
    _ ≤ (2 ^ 13 + (2 ^ 13) ^ 2) * 2 ^ 35 := Nat.mul_le_mul_left _ hkernel
    _ ≤ _ := hcap.trans (Higman.higmanLowerBoundEval_le 12)

end Erdos1160

/-- info: 'Erdos1160.g_four_mul_odd_le_g_two_pow_twelve_of_not_three_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_mul_odd_le_g_two_pow_twelve_of_not_three_dvd
