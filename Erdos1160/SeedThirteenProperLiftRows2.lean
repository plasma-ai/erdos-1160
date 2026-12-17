module

public import Erdos1160.SeedThirteenProperTerminalCap

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def terminals5040 : Finset ℕ := [60, 120, 168, 180, 240, 336, 360, 420, 504, 720, 840, 1008, 1260, 1680, 2520].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5040 : gWith (fun G => ¬ Group.IsSolvable G) 5040 ≤
    gWith (fun G => solvableRadical G = ⊥) 5040 + 2887380817425617999248 := by
  have hsub : terminals5040 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5040) (fuel := 7) (by decide)
    terminals5040 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5040, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 5040 =
      2887380817425617999248 := by decide +kernel
  rwa [hsum] at h

private def terminals5148 : Finset ℕ := [1716].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5148 : gWith (fun G => ¬ Group.IsSolvable G) 5148 ≤
    gWith (fun G => solvableRadical G = ⊥) 5148 + 155232 := by
  have hsub : terminals5148 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5148) (fuel := 2) (by decide)
    terminals5148 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5148, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 2 5148 =
      155232 := by decide +kernel
  rwa [hsum] at h

private def terminals5292 : Finset ℕ := [756, 1764].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5292 : gWith (fun G => ¬ Group.IsSolvable G) 5292 ≤
    gWith (fun G => solvableRadical G = ⊥) 5292 + 3555707786784 := by
  have hsub : terminals5292 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5292) (fuel := 3) (by decide)
    terminals5292 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5292, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 3 5292 =
      3555707786784 := by decide +kernel
  rwa [hsum] at h

private def terminals5400 : Finset ℕ := [60, 120, 180, 300, 360, 540, 600, 900, 1080, 1800, 2700].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5400 : gWith (fun G => ¬ Group.IsSolvable G) 5400 ≤
    gWith (fun G => solvableRadical G = ⊥) 5400 + 27212069542368672 := by
  have hsub : terminals5400 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5400) (fuel := 7) (by decide)
    terminals5400 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5400, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 5400 =
      27212069542368672 := by decide +kernel
  rwa [hsum] at h

private def terminals5460 : Finset ℕ := [60, 420, 780, 1092].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5460 : gWith (fun G => ¬ Group.IsSolvable G) 5460 ≤
    gWith (fun G => solvableRadical G = ⊥) 5460 + 37124127507504 := by
  have hsub : terminals5460 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5460) (fuel := 7) (by decide)
    terminals5460 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5460, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 5460 =
      37124127507504 := by decide +kernel
  rwa [hsum] at h

private def terminals5472 : Finset ℕ := ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_5472 : gWith (fun G => ¬ Group.IsSolvable G) 5472 ≤
    gWith (fun G => solvableRadical G = ⊥) 5472 + 0 := by
  have hsub : terminals5472 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 5472) (fuel := 0) (by decide)
    terminals5472 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals5472, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 0 5472 =
      0 := by decide +kernel
  rwa [hsum] at h

end Erdos1160.SeedThirteen
