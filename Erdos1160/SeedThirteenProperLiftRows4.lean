module

public import Erdos1160.SeedThirteenProperTerminalCap

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def terminals6000 : Finset ℕ := [60, 120, 240, 300, 600, 1200, 1500, 3000].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6000 : gWith (fun G => ¬ Group.IsSolvable G) 6000 ≤
    gWith (fun G => solvableRadical G = ⊥) 6000 + 151679740952144000 := by
  have hsub : terminals6000 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6000) (fuel := 7) (by decide)
    terminals6000 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6000, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 6000 =
      151679740952144000 := by decide +kernel
  rwa [hsum] at h

private def terminals6048 : Finset ℕ := [168, 336, 504, 672, 756, 1008, 1512, 2016, 3024].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6048 : gWith (fun G => ¬ Group.IsSolvable G) 6048 ≤
    gWith (fun G => solvableRadical G = ⊥) 6048 + 18117189915058752482304 := by
  have hsub : terminals6048 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6048) (fuel := 6) (by decide)
    terminals6048 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6048, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 6 6048 =
      18117189915058752482304 := by decide +kernel
  rwa [hsum] at h

private def terminals6072 : Finset ℕ := ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6072 : gWith (fun G => ¬ Group.IsSolvable G) 6072 ≤
    gWith (fun G => solvableRadical G = ⊥) 6072 + 0 := by
  have hsub : terminals6072 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6072) (fuel := 0) (by decide)
    terminals6072 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6072, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 0 6072 =
      0 := by decide +kernel
  rwa [hsum] at h

private def terminals6240 : Finset ℕ := [60, 120, 240, 480, 780, 1040, 1560, 2080, 3120].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6240 : gWith (fun G => ¬ Group.IsSolvable G) 6240 ≤
    gWith (fun G => solvableRadical G = ⊥) 6240 + 4909923581630747200 := by
  have hsub : terminals6240 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6240) (fuel := 7) (by decide)
    terminals6240 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6240, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 6240 =
      4909923581630747200 := by decide +kernel
  rwa [hsum] at h

private def terminals6300 : Finset ℕ := [60, 180, 300, 420, 900, 1260, 1575, 2100, 3150].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6300 : gWith (fun G => ¬ Group.IsSolvable G) 6300 ≤
    gWith (fun G => solvableRadical G = ⊥) 6300 + 27176786344640 := by
  have hsub : terminals6300 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6300) (fuel := 7) (by decide)
    terminals6300 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6300, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 6300 =
      27176786344640 := by decide +kernel
  rwa [hsum] at h

private def terminals6336 : Finset ℕ := [3168].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6336 : gWith (fun G => ¬ Group.IsSolvable G) 6336 ≤
    gWith (fun G => solvableRadical G = ⊥) 6336 + 0 := by
  have hsub : terminals6336 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6336) (fuel := 1) (by decide)
    terminals6336 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6336, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 1 6336 =
      0 := by decide +kernel
  rwa [hsum] at h

end Erdos1160.SeedThirteen
