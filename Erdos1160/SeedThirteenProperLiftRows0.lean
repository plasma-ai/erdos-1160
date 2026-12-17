module

public import Erdos1160.SeedThirteenProperTerminalCap

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def terminals4200 : Finset ℕ := [60, 120, 168, 300, 420, 600, 840, 1400, 2100].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4200 : gWith (fun G => ¬ Group.IsSolvable G) 4200 ≤
    gWith (fun G => solvableRadical G = ⊥) 4200 + 5995065336 := by
  have hsub : terminals4200 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4200) (fuel := 7) (by decide)
    terminals4200 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4200, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 4200 =
      5995065336 := by decide +kernel
  rwa [hsum] at h

private def terminals4212 : Finset ℕ := [1404].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4212 : gWith (fun G => ¬ Group.IsSolvable G) 4212 ≤
    gWith (fun G => solvableRadical G = ⊥) 4212 + 15090334992 := by
  have hsub : terminals4212 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4212) (fuel := 2) (by decide)
    terminals4212 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4212, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 2 4212 =
      15090334992 := by decide +kernel
  rwa [hsum] at h

private def terminals4320 : Finset ℕ := [60, 120, 180, 240, 360, 480, 540, 720, 1080, 1440, 2160].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4320 : gWith (fun G => ¬ Group.IsSolvable G) 4320 ≤
    gWith (fun G => solvableRadical G = ⊥) 4320 + 9229436099336287629312 := by
  have hsub : terminals4320 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4320) (fuel := 7) (by decide)
    terminals4320 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4320, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 4320 =
      9229436099336287629312 := by decide +kernel
  rwa [hsum] at h

private def terminals4400 : Finset ℕ := [2200].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4400 : gWith (fun G => ¬ Group.IsSolvable G) 4400 ≤
    gWith (fun G => solvableRadical G = ⊥) 4400 + 0 := by
  have hsub : terminals4400 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4400) (fuel := 1) (by decide)
    terminals4400 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4400, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 1 4400 =
      0 := by decide +kernel
  rwa [hsum] at h

private def terminals4500 : Finset ℕ := [60, 180, 300, 900, 1500].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4500 : gWith (fun G => ¬ Group.IsSolvable G) 4500 ≤
    gWith (fun G => solvableRadical G = ⊥) 4500 + 18170918116500 := by
  have hsub : terminals4500 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4500) (fuel := 7) (by decide)
    terminals4500 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4500, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 4500 =
      18170918116500 := by decide +kernel
  rwa [hsum] at h

private def terminals4536 : Finset ℕ := [168, 504, 756, 1512, 2268].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4536 : gWith (fun G => ¬ Group.IsSolvable G) 4536 ≤
    gWith (fun G => solvableRadical G = ⊥) 4536 + 99872702437802424768 := by
  have hsub : terminals4536 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4536) (fuel := 5) (by decide)
    terminals4536 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4536, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 5 4536 =
      99872702437802424768 := by decide +kernel
  rwa [hsum] at h

end Erdos1160.SeedThirteen
