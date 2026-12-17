module

public import Erdos1160.CoprimeSylowAutomorphismProduct
import Mathlib.Tactic.IntervalCases

/-! # Small Sylow action bounds for twice-odd orders -/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

/-- The base-two exponent bounding the Sylow action product at each
odd-order cutoff from nine through eleven. -/
def twiceOddSylowProductBits (m : ℕ) : ℕ :=
  if m = 9 then 11 else if m = 10 then 13 else 14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem twiceOddSylowProductCertificate (m : ℕ) (hm : 9 ≤ m) (hm' : m ≤ 11) :
    ∀ i : Fin (2 ^ (m - 1)),
      let q := 2 * i.val + 1
      (∏ p ∈ q.primeFactors, sylowLinearBound 2 p (q.factorization p)) ≤
        2 ^ twiceOddSylowProductBits m := by
  interval_cases m <;> decide +kernel

/-- Bound the action multiplier using the prime factorization of the odd
order and the corresponding linear group orders. -/
theorem twiceOddSylowProduct_le {q m : ℕ} (hq : Odd q) (hq' : q ≤ 2 ^ m)
    (hm : 9 ≤ m) (hm' : m ≤ 11) :
    (∏ p ∈ q.primeFactors, sylowLinearBound 2 p (q.factorization p)) ≤
      2 ^ twiceOddSylowProductBits m := by
  obtain ⟨i, hi⟩ := hq
  have hq : q = 2 * i + 1 := by omega
  have hpow : (2 : ℕ) ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega)]
    rw [pow_succ]
  have hi' : i < 2 ^ (m - 1) := by
    rw [hpow] at hq'
    omega
  rw [hq]
  exact twiceOddSylowProductCertificate m hm hm' ⟨i, hi'⟩

end Erdos1160

/-- info: 'Erdos1160.twiceOddSylowProduct_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twiceOddSylowProduct_le
