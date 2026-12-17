module

public import Erdos1160.ProperSimpleFactorReduction

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order6600_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 6600 ≤
    gWith (fun G => IsSimpleGroup G) 6600 + 479001944 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 6600)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 6600 = 479001944 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order6720_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 6720 ≤
    gWith (fun G => IsSimpleGroup G) 6720 + 1796018600923170169900 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 6720)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 6720 = 1796018600923170169900 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order6804_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 6804 ≤
    gWith (fun G => IsSimpleGroup G) 6804 + 5041611974202276954835800 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 6804)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 6804 = 5041611974202276954835800 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order6864_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 6864 ≤
    gWith (fun G => IsSimpleGroup G) 6864 + 1723398600 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 6864)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 6864 = 1723398600 by decide +kernel] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem radical_free_order7488_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 7488 ≤
    gWith (fun G => IsSimpleGroup G) 7488 + 0 := by
  have h := radical_free_le_simple_add_factor_subtotal (by decide : 1 < 7488)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show properSimpleSubtotal 7488 = 0 by decide +kernel] at h
  exact h

end Erdos1160.SeedThirteen
