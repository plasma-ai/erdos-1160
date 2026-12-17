module

public import Erdos1160.ProperSimpleFactorReduction

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order5148_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 5148 ≤
    gWith (fun G => IsSimpleGroup G) 5148 + 4721640 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 5148)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 5148 = 4721640 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order5460_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 5460 ≤
    gWith (fun G => IsSimpleGroup G) 5460 + 33808 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 5460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 5460 = 33808 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order5616_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 5616 ≤
    gWith (fun G => IsSimpleGroup G) 5616 + 28338365712 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 5616)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 5616 = 28338365712 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order5760_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 5760 ≤
    gWith (fun G => IsSimpleGroup G) 5760 + 4999275155467474651786939 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 5760)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 5760 = 4999275155467474651786939 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order5940_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 5940 ≤
    gWith (fun G => IsSimpleGroup G) 5940 + 4581030208 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 5940)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 5940 = 4581030208 by decide +kernel] at h
  exact h

end Erdos1160.SeedThirteen
