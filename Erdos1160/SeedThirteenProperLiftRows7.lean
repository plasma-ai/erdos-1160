module

public import Erdos1160.SeedThirteenProperTerminalCap

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def terminals7560 : Finset ℕ := [60, 120, 168, 180, 360, 420, 504, 540, 756, 840, 1080, 1260, 1512, 2520, 3780].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_7560 : gWith (fun G => ¬ Group.IsSolvable G) 7560 ≤
    gWith (fun G => solvableRadical G = ⊥) 7560 + 9744983729957323282536 := by
  have hsub : terminals7560 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 7560) (fuel := 7) (by decide)
    terminals7560 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals7560, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 7560 =
      9744983729957323282536 := by decide +kernel
  rwa [hsum] at h

private def terminals7644 : Finset ℕ := [1092].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_7644 : gWith (fun G => ¬ Group.IsSolvable G) 7644 ≤
    gWith (fun G => solvableRadical G = ⊥) 7644 + 2843568 := by
  have hsub : terminals7644 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 7644) (fuel := 3) (by decide)
    terminals7644 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals7644, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 3 7644 =
      2843568 := by decide +kernel
  rwa [hsum] at h

private def terminals7800 : Finset ℕ := [60, 120, 300, 600, 780, 1560, 3900].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_7800 : gWith (fun G => ¬ Group.IsSolvable G) 7800 ≤
    gWith (fun G => solvableRadical G = ⊥) 7800 + 4454897769881328 := by
  have hsub : terminals7800 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 7800) (fuel := 8) (by decide)
    terminals7800 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals7800, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 8 7800 =
      4454897769881328 := by decide +kernel
  rwa [hsum] at h

private def terminals7920 : Finset ℕ := [60, 120, 180, 240, 360, 660, 720, 1320, 1980, 2640, 3960].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_7920 : gWith (fun G => ¬ Group.IsSolvable G) 7920 ≤
    gWith (fun G => solvableRadical G = ⊥) 7920 + 5159643321552 := by
  have hsub : terminals7920 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 7920) (fuel := 8) (by decide)
    terminals7920 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals7920, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 8 7920 =
      5159643321552 := by decide +kernel
  rwa [hsum] at h

private def terminals8064 : Finset ℕ := [168, 336, 504, 672, 1008, 1344, 2016, 2688, 4032].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_8064 : gWith (fun G => ¬ Group.IsSolvable G) 8064 ≤
    gWith (fun G => solvableRadical G = ⊥) 8064 + 17673688789301027791986304 := by
  have hsub : terminals8064 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 8064) (fuel := 6) (by decide)
    terminals8064 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals8064, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 6 8064 =
      17673688789301027791986304 := by decide +kernel
  rwa [hsum] at h

private def terminals8100 : Finset ℕ := [60, 180, 300, 540, 900, 1620, 2700].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_8100 : gWith (fun G => ¬ Group.IsSolvable G) 8100 ≤
    gWith (fun G => solvableRadical G = ⊥) 8100 + 3191075489289492 := by
  have hsub : terminals8100 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 8100) (fuel := 8) (by decide)
    terminals8100 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals8100, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 8 8100 =
      3191075489289492 := by decide +kernel
  rwa [hsum] at h

end Erdos1160.SeedThirteen
