module

public import Erdos1160.KleinParityTest
public import Erdos1160.KleinSupport

/-!
# Exclusions from centralizers and character degrees

The first five orders use the parity of the number of Sylow subgroups.
The remaining orders also use the involution section.
-/

@[expose] public section

namespace Erdos1160.CharacterRows

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

theorem parity79380 : gWith (fun G => IsSimpleGroup G) 79380 = 0 := by
  exact zero_of_parity (p := 5) (a := 15876) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide +kernel)

theorem parity81900 : gWith (fun G => IsSimpleGroup G) 81900 = 0 := by
  exact zero_of_parity (p := 13) (a := 6300) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide +kernel)

theorem parity192780 : gWith (fun G => IsSimpleGroup G) 192780 = 0 := by
  exact zero_of_parity (p := 5) (a := 38556) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide +kernel)

theorem parity238140 : gWith (fun G => IsSimpleGroup G) 238140 = 0 := by
  exact zero_of_parity (p := 5) (a := 47628) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide +kernel)

theorem parity249900 : gWith (fun G => IsSimpleGroup G) 249900 = 0 := by
  exact zero_of_parity (p := 17) (a := 14700) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide +kernel)

end Erdos1160.CharacterRows

namespace Erdos1160.Klein

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem central49140 : gWith (fun G => IsSimpleGroup G) 49140 = 0 := by
  exact zero_of_centralizer_test (m := 12285) (p := 13) (a := 3780)
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide +kernel)

theorem central64260 : gWith (fun G => IsSimpleGroup G) 64260 = 0 := by
  exact zero_of_centralizer_test (m := 16065) (p := 17) (a := 3780)
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide +kernel)

theorem central69300 : gWith (fun G => IsSimpleGroup G) 69300 = 0 := by
  exact zero_of_centralizer_test (m := 17325) (p := 11) (a := 6300)
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide +kernel)

theorem central107100 : gWith (fun G => IsSimpleGroup G) 107100 = 0 := by
  exact zero_of_centralizer_test (m := 26775) (p := 17) (a := 6300)
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide +kernel)

theorem central161700 : gWith (fun G => IsSimpleGroup G) 161700 = 0 := by
  exact zero_of_centralizer_test (m := 40425) (p := 11) (a := 14700)
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide +kernel)

end Erdos1160.Klein

namespace Erdos1160.Klein

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem support153900 : gWith (fun G => IsSimpleGroup G) 153900 = 0 := by
  exact zero_of_missing_degrees (m := 38475) (p := 19) (a := 8100) (t := 6) (k := 3)
    (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide +kernel)
    (by decide) rfl (by decide) {9} (by decide) (by decide +kernel) (by decide +kernel)

theorem support182700 : gWith (fun G => IsSimpleGroup G) 182700 = 0 := by
  exact zero_of_missing_degrees (m := 45675) (p := 29) (a := 6300) (t := 7) (k := 4)
    (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide +kernel)
    (by decide) rfl (by decide) {15} (by decide) (by decide +kernel) (by decide +kernel)

end Erdos1160.Klein

namespace Erdos1160.KleinCounts

open SeedThirteen

def excludedOrders : List ℕ := [
  49140, 64260, 69300, 79380, 81900, 107100, 153900, 161700, 182700, 192780, 238140, 249900]

theorem simple_zero {n : ℕ} (h : n ∈ excludedOrders) : gWith (fun G => IsSimpleGroup G) n = 0 := by
  simp only [excludedOrders, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Klein.central49140
  · exact Klein.central64260
  · exact Klein.central69300
  · exact CharacterRows.parity79380
  · exact CharacterRows.parity81900
  · exact Klein.central107100
  · exact Klein.support153900
  · exact Klein.central161700
  · exact Klein.support182700
  · exact CharacterRows.parity192780
  · exact CharacterRows.parity238140
  · exact CharacterRows.parity249900

end Erdos1160.KleinCounts

/-- info: 'Erdos1160.KleinCounts.simple_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.KleinCounts.simple_zero
