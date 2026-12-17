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

theorem nonsolvable_proper_catalogue_10500 :
    gWith (fun G => ¬ Group.IsSolvable G) 10500 ≤ gWith (fun G => IsSimpleGroup G) 10500 + 74950682365 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 10500) {60, 2100} {60, 300, 420, 1500, 2100}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 10500 8 {60, 2100} {60, 300, 420, 1500, 2100} = 74950682365 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_10584 :
    gWith (fun G => ¬ Group.IsSolvable G) 10584 ≤ gWith (fun G => IsSimpleGroup G) 10584 + 776180170808956480 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 6) (by decide : 1 < 10584) {168, 504, 1512} {168, 504, 1176, 1512, 3528}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 10584 6 {168, 504, 1512} {168, 504, 1176, 1512, 3528} = 776180170808956480 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_11016 :
    gWith (fun G => ¬ Group.IsSolvable G) 11016 ≤ gWith (fun G => IsSimpleGroup G) 11016 + 181133973412224 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 4) (by decide : 1 < 11016) {1224} {1224, 3672}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 11016 4 {1224} {1224, 3672} = 181133973412224 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_11100 :
    gWith (fun G => ¬ Group.IsSolvable G) 11100 ≤ gWith (fun G => IsSimpleGroup G) 11100 + 778804 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 11100) {60} {60, 300, 2220}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 11100 8 {60} {60, 300, 2220} = 778804 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_11340 :
    gWith (fun G => ¬ Group.IsSolvable G) 11340 ≤ gWith (fun G => IsSimpleGroup G) 11340 + 5069852633276588307821056 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 11340) {60, 1620, 2268} {60, 180, 420, 540, 1260, 1620, 2268, 3780}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 11340 8 {60, 1620, 2268} {60, 180, 420, 540, 1260, 1620, 2268, 3780} = 5069852633276588307821056 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_11448 :
    gWith (fun G => ¬ Group.IsSolvable G) 11448 ≤ gWith (fun G => IsSimpleGroup G) 11448 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 11448) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 11448 0 ∅ ∅ = 0 by decide +kernel] at h

end Erdos1160.SeedFourteen
