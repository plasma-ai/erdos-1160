module

public import Erdos1160.SeedThirteenProperTerminalCap

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def terminals4620 : Finset ℕ := [60, 420, 660].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4620 : gWith (fun G => ¬ Group.IsSolvable G) 4620 ≤
    gWith (fun G => solvableRadical G = ⊥) 4620 + 848400 := by
  have hsub : terminals4620 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4620) (fuel := 7) (by decide)
    terminals4620 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4620, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 4620 =
      848400 := by decide +kernel
  rwa [hsum] at h

private def terminals4680 : Finset ℕ := [60, 120, 180, 360, 780, 1560, 2340].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4680 : gWith (fun G => ¬ Group.IsSolvable G) 4680 ≤
    gWith (fun G => solvableRadical G = ⊥) 4680 + 7538291911974304 := by
  have hsub : terminals4680 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4680) (fuel := 7) (by decide)
    terminals4680 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4680, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 4680 =
      7538291911974304 := by decide +kernel
  rwa [hsum] at h

private def terminals4800 : Finset ℕ := [60, 120, 240, 300, 480, 600, 960, 1200, 2400].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4800 : gWith (fun G => ¬ Group.IsSolvable G) 4800 ≤
    gWith (fun G => solvableRadical G = ⊥) 4800 + 86194306538774970368 := by
  have hsub : terminals4800 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4800) (fuel := 7) (by decide)
    terminals4800 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4800, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 4800 =
      86194306538774970368 := by decide +kernel
  rwa [hsum] at h

private def terminals4896 : Finset ℕ := [612, 1224, 2448].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4896 : gWith (fun G => ¬ Group.IsSolvable G) 4896 ≤
    gWith (fun G => solvableRadical G = ⊥) 4896 + 1265027250798592 := by
  have hsub : terminals4896 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4896) (fuel := 3) (by decide)
    terminals4896 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4896, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 3 4896 =
      1265027250798592 := by decide +kernel
  rwa [hsum] at h

private def terminals4928 : Finset ℕ := [1232, 2464].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4928 : gWith (fun G => ¬ Group.IsSolvable G) 4928 ≤
    gWith (fun G => solvableRadical G = ⊥) 4928 + 1484448071680 := by
  have hsub : terminals4928 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4928) (fuel := 2) (by decide)
    terminals4928 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4928, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 2 4928 =
      1484448071680 := by decide +kernel
  rwa [hsum] at h

private def terminals4960 : Finset ℕ := ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_4960 : gWith (fun G => ¬ Group.IsSolvable G) 4960 ≤
    gWith (fun G => solvableRadical G = ⊥) 4960 + 0 := by
  have hsub : terminals4960 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 4960) (fuel := 0) (by decide)
    terminals4960 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals4960, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 0 4960 =
      0 := by decide +kernel
  rwa [hsum] at h

end Erdos1160.SeedThirteen
