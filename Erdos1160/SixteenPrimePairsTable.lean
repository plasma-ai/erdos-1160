module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! # The two Sylow congruences for a cofactor of sixteen -/

@[expose] public section

namespace Erdos1160

def SixteenSylowCount (p r : ℕ) : Prop :=
  ∃ u ∈ (16 : ℕ).divisors, (r < u ∧ u ≡ 1 [MOD r]) ∨
    (u ≤ 8 ∧ r < u * p ∧ u * p ≡ 1 [MOD r])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem simple_sixteen_pair_cases : ∀ (p : Fin 17) (q : Fin 129),
    p.val.Prime → q.val.Prime → 2 < p.val → p.val < q.val →
    SixteenSylowCount p.val q.val → SixteenSylowCount q.val p.val →
      16 * p.val * q.val ∈ ({240, 336, 528, 560, 1040, 1104, 1232, 1456, 1520, 5104} : Finset ℕ) := by
  unfold SixteenSylowCount
  decide +kernel

end Erdos1160
