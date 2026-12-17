module

public import Erdos1160.SevenNormalizers

/-! # Prime character tests at order 20160 -/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem test_seven_two : ∀ b ∈ ({15, 16} : Finset ℕ),
    characterSearch 20160 7 2 2 1 b = false := by decide +kernel

theorem test_seven_six : complementTest 20160 7 4 = false := by decide +kernel

theorem test_five_four : complementTest 20160 5 8 = false := by decide +kernel

theorem test_five_more : complementTest 20160 5 18 = false := by decide +kernel

end Erdos1160.CharacterRows
