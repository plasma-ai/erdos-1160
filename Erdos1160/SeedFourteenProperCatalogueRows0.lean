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

theorem nonsolvable_proper_catalogue_8424 :
    gWith (fun G => ¬ Group.IsSolvable G) 8424 ≤ gWith (fun G => IsSimpleGroup G) 8424 + 393570012624 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 3) (by decide : 1 < 8424) {1404, 2808} {1404, 2808, 4212}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 8424 3 {1404, 2808} {1404, 2808, 4212} = 393570012624 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_8580 :
    gWith (fun G => ¬ Group.IsSolvable G) 8580 ≤ gWith (fun G => IsSimpleGroup G) 8580 + 27061900 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 8580) {60, 660, 1716} {60, 660, 780, 1716}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 8580 8 {60, 660, 1716} {60, 660, 780, 1716} = 27061900 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_8800 :
    gWith (fun G => ¬ Group.IsSolvable G) 8800 ≤ gWith (fun G => IsSimpleGroup G) 8800 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 8800) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 8800 0 ∅ ∅ = 0 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_9000 :
    gWith (fun G => ¬ Group.IsSolvable G) 9000 ≤ gWith (fun G => IsSimpleGroup G) 9000 + 103068560405360 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 9000) {60, 360} {60, 120, 180, 300, 360, 600, 900, 1500, 1800, 3000, 4500}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 9000 8 {60, 360} {60, 120, 180, 300, 360, 600, 900, 1500, 1800, 3000, 4500} = 103068560405360 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_9408 :
    gWith (fun G => ¬ Group.IsSolvable G) 9408 ≤ gWith (fun G => IsSimpleGroup G) 9408 + 3740518280405866432 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 6) (by decide : 1 < 9408) {168, 336, 1344} {168, 336, 672, 1176, 1344, 2352, 4704}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 9408 6 {168, 336, 1344} {168, 336, 672, 1176, 1344, 2352, 4704} = 3740518280405866432 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_9504 :
    gWith (fun G => ¬ Group.IsSolvable G) 9504 ≤ gWith (fun G => IsSimpleGroup G) 9504 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 2) (by decide : 1 < 9504) {3168} {3168}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 9504 2 {3168} {3168} = 0 by decide +kernel] at h

end Erdos1160.SeedFourteen
