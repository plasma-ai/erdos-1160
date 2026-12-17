module

public import Erdos1160.ProperSimpleFactorReduction

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order4320_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 4320 ≤
    gWith (fun G => IsSimpleGroup G) 4320 + 102686136655368470329 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 4320)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 4320 = 102686136655368470329 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order4536_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 4536 ≤
    gWith (fun G => IsSimpleGroup G) 4536 + 5041612274116820881394200 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 4536)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 4536 = 5041612274116820881394200 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order4680_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 4680 ≤
    gWith (fun G => IsSimpleGroup G) 4680 + 3870744 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 4680)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 4680 = 3870744 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order4928_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 4928 ≤
    gWith (fun G => IsSimpleGroup G) 4928 + 72257920 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 4928)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 4928 = 72257920 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order5040_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 5040 ≤
    gWith (fun G => IsSimpleGroup G) 5040 + 6682211288335102923618845 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 5040)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 5040 = 6682211288335102923618845 by decide +kernel] at h
  exact h

end Erdos1160.SeedThirteen
