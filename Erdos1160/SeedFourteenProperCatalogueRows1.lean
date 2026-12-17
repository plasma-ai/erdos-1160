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

theorem nonsolvable_proper_catalogue_9520 :
    gWith (fun G => ¬ Group.IsSolvable G) 9520 ≤ gWith (fun G => IsSimpleGroup G) 9520 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 9520) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 9520 0 ∅ ∅ = 0 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_9720 :
    gWith (fun G => ¬ Group.IsSolvable G) 9720 ≤ gWith (fun G => IsSimpleGroup G) 9720 + 7933914018903007792140904 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 9720) {60, 360, 1080, 1620, 3240} {60, 120, 180, 360, 540, 1080, 1620, 3240, 4860}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 9720 8 {60, 360, 1080, 1620, 3240} {60, 120, 180, 360, 540, 1080, 1620, 3240, 4860} = 7933914018903007792140904 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_9828 :
    gWith (fun G => ¬ Group.IsSolvable G) 9828 ≤ gWith (fun G => IsSimpleGroup G) 9828 + 7652887704 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 4) (by decide : 1 < 9828) {1092, 1404} {1092, 1404, 3276}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 9828 4 {1092, 1404} {1092, 1404, 3276} = 7652887704 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_9900 :
    gWith (fun G => ¬ Group.IsSolvable G) 9900 ≤ gWith (fun G => IsSimpleGroup G) 9900 + 5629310816 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 9900) {60, 660, 1980} {60, 180, 300, 660, 900, 1980, 3300}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 9900 8 {60, 660, 1980} {60, 180, 300, 660, 900, 1980, 3300} = 5629310816 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_9920 :
    gWith (fun G => ¬ Group.IsSolvable G) 9920 ≤ gWith (fun G => IsSimpleGroup G) 9920 + 6289290745587323223750 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 1) (by decide : 1 < 9920) {4960} {4960}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 9920 1 {4960} {4960} = 6289290745587323223750 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_10208 :
    gWith (fun G => ¬ Group.IsSolvable G) 10208 ≤ gWith (fun G => IsSimpleGroup G) 10208 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 0) (by decide : 1 < 10208) ∅ ∅
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 10208 0 ∅ ∅ = 0 by decide +kernel] at h

end Erdos1160.SeedFourteen
