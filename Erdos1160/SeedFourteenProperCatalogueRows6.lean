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

theorem nonsolvable_proper_catalogue_15200 :
    gWith (fun G => ¬ Group.IsSolvable G) 15200 ≤ gWith (fun G => IsSimpleGroup G) 15200 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 15200) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 15200 0 ∅ ∅ = 0 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_15288 :
    gWith (fun G => ¬ Group.IsSolvable G) 15288 ≤ gWith (fun G => IsSimpleGroup G) 15288 + 616504801808 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 7) (by decide : 1 < 15288) {168, 1092, 2184} {168, 1092, 1176, 2184, 7644}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 15288 7 {168, 1092, 2184} {168, 1092, 1176, 2184, 7644} = 616504801808 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_15312 :
    gWith (fun G => ¬ Group.IsSolvable G) 15312 ≤ gWith (fun G => IsSimpleGroup G) 15312 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 15312) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 15312 0 ∅ ∅ = 0 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_15400 :
    gWith (fun G => ¬ Group.IsSolvable G) 15400 ≤ gWith (fun G => IsSimpleGroup G) 15400 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 15400) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 15400 0 ∅ ∅ = 0 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_15876 :
    gWith (fun G => ¬ Group.IsSolvable G) 15876 ≤ gWith (fun G => IsSimpleGroup G) 15876 + 5239288555980918536097000 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 3) (by decide : 1 < 15876) {2268} {2268}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 15876 3 {2268} {2268} = 5239288555980918536097000 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_16020 :
    gWith (fun G => ¬ Group.IsSolvable G) 16020 ≤ gWith (fun G => IsSimpleGroup G) 16020 + 3268 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 9) (by decide : 1 < 16020) {60} {60, 180, 5340}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 16020 9 {60} {60, 180, 5340} = 3268 by decide +kernel] at h

end Erdos1160.SeedFourteen
