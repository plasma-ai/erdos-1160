module

public import Erdos1160.ProperSimpleFactorReduction

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order6048_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 6048 ≤
    gWith (fun G => IsSimpleGroup G) 6048 + 60034336719261865766280 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 6048)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 6048 = 60034336719261865766280 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order6240_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 6240 ≤
    gWith (fun G => IsSimpleGroup G) 6240 + 99771639109004 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 6240)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 6240 = 99771639109004 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order6300_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 6300 ≤
    gWith (fun G => IsSimpleGroup G) 6300 + 1750449445 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 6300)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 6300 = 1750449445 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order6336_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 6336 ≤
    gWith (fun G => IsSimpleGroup G) 6336 + 0 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 6336)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 6336 = 0 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order6480_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 6480 ≤
    gWith (fun G => IsSimpleGroup G) 6480 + 7903313514606610705277289 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 6480)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 6480 = 7903313514606610705277289 by decide +kernel] at h
  exact h

end Erdos1160.SeedThirteen
