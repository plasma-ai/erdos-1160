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

theorem nonsolvable_proper_catalogue_13944 :
    gWith (fun G => ¬ Group.IsSolvable G) 13944 ≤ gWith (fun G => IsSimpleGroup G) 13944 + 238000 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 7) (by decide : 1 < 13944) {168} {168}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 13944 7 {168} {168} = 238000 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_14080 :
    gWith (fun G => ¬ Group.IsSolvable G) 14080 ≤ gWith (fun G => IsSimpleGroup G) 14080 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 14080) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 14080 0 ∅ ∅ = 0 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_14560 :
    gWith (fun G => ¬ Group.IsSolvable G) 14560 ≤ gWith (fun G => IsSimpleGroup G) 14560 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 14560) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 14560 0 ∅ ∅ = 0 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_14700 :
    gWith (fun G => ¬ Group.IsSolvable G) 14700 ≤ gWith (fun G => IsSimpleGroup G) 14700 + 5926334965 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 14700) {60, 2100} {60, 300, 420, 2100, 2940}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 14700 8 {60, 2100} {60, 300, 420, 2100, 2940} = 5926334965 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_14880 :
    gWith (fun G => ¬ Group.IsSolvable G) 14880 ≤ gWith (fun G => IsSimpleGroup G) 14880 + 7293006935974414838 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 14880) {60, 2976, 4960} {60, 120, 240, 480, 1860, 2976, 3720, 4960, 7440}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 14880 8 {60, 2976, 4960} {60, 120, 240, 480, 1860, 2976, 3720, 4960, 7440} = 7293006935974414838 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_14904 :
    gWith (fun G => ¬ Group.IsSolvable G) 14904 ≤ gWith (fun G => IsSimpleGroup G) 14904 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 14904) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 14904 0 ∅ ∅ = 0 by decide +kernel] at h

end Erdos1160.SeedFourteen
