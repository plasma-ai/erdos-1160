module

public import Erdos1160.ProperSimpleFactorReduction

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order7560_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 7560 ≤
    gWith (fun G => IsSimpleGroup G) 7560 + 6682211594943877930042594 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 7560)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 7560 = 6682211594943877930042594 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order7800_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 7800 ≤
    gWith (fun G => IsSimpleGroup G) 7800 + 846744 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 7800)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 7800 = 846744 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order7920_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 7920 ≤
    gWith (fun G => IsSimpleGroup G) 7920 + 480723680946339 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 7920)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 7920 = 480723680946339 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order8064_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 8064 ≤
    gWith (fun G => IsSimpleGroup G) 8064 + 37643601868841285697027855 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 8064)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 8064 = 37643601868841285697027855 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order8100_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 8100 ≤
    gWith (fun G => IsSimpleGroup G) 8100 + 1147126976667654064 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 8100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 8100 = 1147126976667654064 by decide +kernel] at h
  exact h

end Erdos1160.SeedThirteen
