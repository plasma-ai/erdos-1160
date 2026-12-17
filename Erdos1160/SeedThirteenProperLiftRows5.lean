module

public import Erdos1160.SeedThirteenProperTerminalCap

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def terminals6480 : Finset ℕ := [60, 120, 180, 240, 360, 540, 720, 1080, 1620, 2160, 3240].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6480 : gWith (fun G => ¬ Group.IsSolvable G) 6480 ≤
    gWith (fun G => solvableRadical G = ⊥) 6480 + 104878910447920822837968 := by
  have hsub : terminals6480 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6480) (fuel := 7) (by decide)
    terminals6480 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6480, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 6480 =
      104878910447920822837968 := by decide +kernel
  rwa [hsum] at h

private def terminals6600 : Finset ℕ := [60, 120, 300, 600, 660, 1320, 2200, 3300].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6600 : gWith (fun G => ¬ Group.IsSolvable G) 6600 ≤
    gWith (fun G => solvableRadical G = ⊥) 6600 + 3163021490400 := by
  have hsub : terminals6600 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6600) (fuel := 7) (by decide)
    terminals6600 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6600, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 6600 =
      3163021490400 := by decide +kernel
  rwa [hsum] at h

private def terminals6720 : Finset ℕ := [60, 120, 168, 240, 336, 420, 480, 672, 840, 960, 1344, 1680, 3360].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6720 : gWith (fun G => ¬ Group.IsSolvable G) 6720 ≤
    gWith (fun G => solvableRadical G = ⊥) 6720 + 58999636195008386816 := by
  have hsub : terminals6720 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6720) (fuel := 7) (by decide)
    terminals6720 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6720, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 6720 =
      58999636195008386816 := by decide +kernel
  rwa [hsum] at h

private def terminals6804 : Finset ℕ := [756, 2268].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6804 : gWith (fun G => ¬ Group.IsSolvable G) 6804 ≤
    gWith (fun G => solvableRadical G = ⊥) 6804 + 2940943431160930149436464 := by
  have hsub : terminals6804 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6804) (fuel := 4) (by decide)
    terminals6804 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6804, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 4 6804 =
      2940943431160930149436464 := by decide +kernel
  rwa [hsum] at h

private def terminals6840 : Finset ℕ := [60, 120, 180, 360, 760, 1140, 2280, 3420].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6840 : gWith (fun G => ¬ Group.IsSolvable G) 6840 ≤
    gWith (fun G => solvableRadical G = ⊥) 6840 + 5690998949005696 := by
  have hsub : terminals6840 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6840) (fuel := 7) (by decide)
    terminals6840 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6840, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 6840 =
      5690998949005696 := by decide +kernel
  rwa [hsum] at h

private def terminals6864 : Finset ℕ := [1716, 3432].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_6864 : gWith (fun G => ¬ Group.IsSolvable G) 6864 ≤
    gWith (fun G => solvableRadical G = ⊥) 6864 + 1427306496 := by
  have hsub : terminals6864 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 6864) (fuel := 2) (by decide)
    terminals6864 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals6864, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 2 6864 =
      1427306496 := by decide +kernel
  rwa [hsum] at h

end Erdos1160.SeedThirteen
