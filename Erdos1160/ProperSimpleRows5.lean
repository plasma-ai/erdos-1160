module

public import Erdos1160.ProperSimpleFactorReduction

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order8160_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 8160 ≤
    gWith (fun G => IsSimpleGroup G) 8160 + 18893279355203648 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 8160)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 8160 = 18893279355203648 by decide +kernel] at h
  exact h

end Erdos1160.SeedThirteen
