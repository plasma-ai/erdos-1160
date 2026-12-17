module

public import Erdos1160.Order20160Tests
public import Erdos1160.SeedThirteenPrimeSocleDivisors

/-! # Character degrees at five for order 20160 -/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem test_five_two : ∀ b ∈ ({63, 64} : Finset ℕ),
    characterSearch 20160 5 2 2 1 b = false := by decide +kernel

theorem five_traces : ∀ u ∈ SeedThirteen.socleFactoredDivisors 20160,
    8 * u ∣ 20160 → InvolutionValue 20160 5 u 63 → ¬ InvolutionValue 20160 5 u 64 := by
  decide +kernel

end Erdos1160.CharacterRows
