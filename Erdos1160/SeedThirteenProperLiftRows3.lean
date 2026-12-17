module

public import Erdos1160.SeedThirteenProperTerminalCap

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def terminals5600 : Finset ℕ := [1400, 2800].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5600 : gWith (fun G => ¬ Group.IsSolvable G) 5600 ≤
    gWith (fun G => solvableRadical G = ⊥) 5600 + 2648398746463232 := by
  have hsub : terminals5600 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5600) (fuel := 2) (by decide)
    terminals5600 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5600, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 2 5600 =
      2648398746463232 := by decide +kernel
  rwa [hsum] at h

private def terminals5616 : Finset ℕ := [1404, 2808].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5616 : gWith (fun G => ¬ Group.IsSolvable G) 5616 ≤
    gWith (fun G => solvableRadical G = ⊥) 5616 + 467655484416 := by
  have hsub : terminals5616 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5616) (fuel := 2) (by decide)
    terminals5616 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5616, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 2 5616 =
      467655484416 := by decide +kernel
  rwa [hsum] at h

private def terminals5760 : Finset ℕ := [60, 120, 180, 240, 360, 480, 720, 960, 1440, 1920, 2880].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5760 : gWith (fun G => ¬ Group.IsSolvable G) 5760 ≤
    gWith (fun G => solvableRadical G = ⊥) 5760 + 6673718811726433386364928 := by
  have hsub : terminals5760 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5760) (fuel := 7) (by decide)
    terminals5760 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5760, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 5760 =
      6673718811726433386364928 := by decide +kernel
  rwa [hsum] at h

private def terminals5880 : Finset ℕ := [60, 120, 168, 420, 840, 1176, 2940].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5880 : gWith (fun G => ¬ Group.IsSolvable G) 5880 ≤
    gWith (fun G => solvableRadical G = ⊥) 5880 + 2800531491768 := by
  have hsub : terminals5880 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5880) (fuel := 7) (by decide)
    terminals5880 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5880, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 5880 =
      2800531491768 := by decide +kernel
  rwa [hsum] at h

private def terminals5940 : Finset ℕ := [60, 180, 540, 660, 1980].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5940 : gWith (fun G => ¬ Group.IsSolvable G) 5940 ≤
    gWith (fun G => solvableRadical G = ⊥) 5940 + 31203411840 := by
  have hsub : terminals5940 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5940) (fuel := 7) (by decide)
    terminals5940 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5940, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 5940 =
      31203411840 := by decide +kernel
  rwa [hsum] at h

private def terminals5952 : Finset ℕ := [2976].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5952 : gWith (fun G => ¬ Group.IsSolvable G) 5952 ≤
    gWith (fun G => solvableRadical G = ⊥) 5952 + 9361905470668800 := by
  have hsub : terminals5952 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5952) (fuel := 1) (by decide)
    terminals5952 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5952, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 1 5952 =
      9361905470668800 := by decide +kernel
  rwa [hsum] at h

end Erdos1160.SeedThirteen
