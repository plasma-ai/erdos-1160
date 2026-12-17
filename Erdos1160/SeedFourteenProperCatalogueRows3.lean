module

public import Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

theorem nonsolvable_proper_catalogue_11628 :
    gWith (fun G => ¬ Group.IsSolvable G) 11628 ≤ gWith (fun G => IsSimpleGroup G) 11628 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 11628) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 11628 0 ∅ ∅ = 0 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_11700 :
    gWith (fun G => ¬ Group.IsSolvable G) 11700 ≤ gWith (fun G => IsSimpleGroup G) 11700 + 56829656 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 11700) {60} {60, 180, 300, 780, 900, 2340, 3900}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 11700 8 {60} {60, 180, 300, 780, 900, 2340, 3900} = 56829656 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_12000 :
    gWith (fun G => ¬ Group.IsSolvable G) 12000 ≤ gWith (fun G => IsSimpleGroup G) 12000 + 27079343749485856 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 12000) {60} {60, 120, 240, 300, 480, 600, 1200, 1500, 2400, 3000, 6000}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 12000 8 {60} {60, 120, 240, 300, 480, 600, 1200, 1500, 2400, 3000, 6000} = 27079343749485856 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_12144 :
    gWith (fun G => ¬ Group.IsSolvable G) 12144 ≤ gWith (fun G => IsSimpleGroup G) 12144 + 20871453452850 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 1) (by decide : 1 < 12144) {6072} {6072}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 12144 1 {6072} {6072} = 20871453452850 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_12180 :
    gWith (fun G => ¬ Group.IsSolvable G) 12180 ≤ gWith (fun G => IsSimpleGroup G) 12180 + 133924 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 12180) {60} {60, 420, 1740}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 12180 8 {60} {60, 420, 1740} = 133924 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_12240 :
    gWith (fun G => ¬ Group.IsSolvable G) 12240 ≤ gWith (fun G => IsSimpleGroup G) 12240 + 19934074117021299 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 12240) {60, 360, 720, 1224, 2448, 4080} {60, 120, 180, 240, 360, 720, 1020, 1224, 2040, 2448, 3060, 4080, 6120}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 12240 8 {60, 360, 720, 1224, 2448, 4080} {60, 120, 180, 240, 360, 720, 1020, 1224, 2040, 2448, 3060, 4080, 6120} = 19934074117021299 by decide +kernel] at h

end Erdos1160.SeedFourteen
