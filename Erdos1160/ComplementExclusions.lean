module

public import Erdos1160.ComplementTest

/-!
# Three exclusions from class multiplication

The complement in the Sylow centralizer has order greater than one.
Averaging over this complement leaves a square condition on the traces.
-/

@[expose] public section

open Erdos1160.CharacterRows

namespace Erdos1160.SeedFifteen

set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

theorem simple_17640_eq_zero : gWith (fun G => IsSimpleGroup G) 17640 = 0 := by
  exact simple_zero_of_complement_test (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) full_17640 (by decide +kernel)

theorem simple_22680_eq_zero : gWith (fun G => IsSimpleGroup G) 22680 = 0 := by
  exact simple_zero_of_complement_test (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) full_22680 (by decide +kernel)

theorem simple_24192_eq_zero : gWith (fun G => IsSimpleGroup G) 24192 = 0 := by
  exact simple_zero_of_complement_test (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) full_24192 (by decide +kernel)

end Erdos1160.SeedFifteen
