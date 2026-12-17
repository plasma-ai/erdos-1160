module

public import Erdos1160.SeedThirteenProperTerminalCap

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def terminals8160 : Finset ℕ := [60, 120, 240, 480, 1020, 2040, 4080].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem proper_lifts_8160 : gWith (fun G => ¬ Group.IsSolvable G) 8160 ≤
    gWith (fun G => solvableRadical G = ⊥) 8160 + 6434421858167865344 := by
  have hsub : terminals8160 ⊆ properTerminalOrders := by decide +kernel
  have h := nonsolvable_le_radical_free_add_proper_lifts (n := 8160) (fuel := 8) (by decide)
    terminals8160 (by decide) (by decide +kernel) (fun _ h => properTerminalCap_sound (hsub h))
    (by decide +kernel)
  have hsum : ∑ d ∈ terminals8160, properTerminalCap d * refinedRadicalChiefLiftMultiplier d 8 8160 =
      6434421858167865344 := by decide +kernel
  rwa [hsum] at h

end Erdos1160.SeedThirteen
