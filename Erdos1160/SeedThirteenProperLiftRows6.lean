module

public import Erdos1160.SeedThirteenProperTerminalCap

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def terminals6888 : Finset ℕ := [168, 3444].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6888 : gWith (fun G => ¬ Group.IsSolvable G) 6888 ≤
    gWith (fun G => solvableRadical G = ⊥) 6888 + 235200 := by
  have hsub : terminals6888 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6888) (fuel := 6) (by decide)
    terminals6888 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6888, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 6 6888 =
      235200 := by decide +kernel
  rwa [hsum] at h

private def terminals7000 : Finset ℕ := [1400].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_7000 : gWith (fun G => ¬ Group.IsSolvable G) 7000 ≤
    gWith (fun G => solvableRadical G = ⊥) 7000 + 71565316550000 := by
  have hsub : terminals7000 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 7000) (fuel := 3) (by decide)
    terminals7000 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals7000, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 3 7000 =
      71565316550000 := by decide +kernel
  rwa [hsum] at h

private def terminals7056 : Finset ℕ := [168, 336, 504, 1008, 1176, 1764, 2352, 3528].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_7056 : gWith (fun G => ¬ Group.IsSolvable G) 7056 ≤
    gWith (fun G => solvableRadical G = ⊥) 7056 + 3748529073287168 := by
  have hsub : terminals7056 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 7056) (fuel := 6) (by decide)
    terminals7056 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals7056, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 6 7056 =
      3748529073287168 := by decide +kernel
  rwa [hsum] at h

private def terminals7200 : Finset ℕ := [60, 120, 180, 240, 300, 360, 480, 600, 720, 900, 1200, 1440, 1800, 2400, 3600].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_7200 : gWith (fun G => ¬ Group.IsSolvable G) 7200 ≤
    gWith (fun G => solvableRadical G = ⊥) 7200 + 39434367941284864 := by
  have hsub : terminals7200 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 7200) (fuel := 7) (by decide)
    terminals7200 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals7200, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 7200 =
      39434367941284864 := by decide +kernel
  rwa [hsum] at h

private def terminals7296 : Finset ℕ := [3648].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_7296 : gWith (fun G => ¬ Group.IsSolvable G) 7296 ≤
    gWith (fun G => solvableRadical G = ⊥) 7296 + 0 := by
  have hsub : terminals7296 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 7296) (fuel := 1) (by decide)
    terminals7296 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals7296, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 1 7296 =
      0 := by decide +kernel
  rwa [hsum] at h

private def terminals7488 : Finset ℕ := [3744].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_7488 : gWith (fun G => ¬ Group.IsSolvable G) 7488 ≤
    gWith (fun G => solvableRadical G = ⊥) 7488 + 0 := by
  have hsub : terminals7488 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 7488) (fuel := 1) (by decide)
    terminals7488 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals7488, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 1 7488 =
      0 := by decide +kernel
  rwa [hsum] at h

end Erdos1160.SeedThirteen
