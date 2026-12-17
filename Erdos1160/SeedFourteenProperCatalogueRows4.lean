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

theorem nonsolvable_proper_catalogue_12320 :
    gWith (fun G => ¬ Group.IsSolvable G) 12320 ≤ gWith (fun G => IsSimpleGroup G) 12320 + 0 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 3) (by decide : 1 < 12320) {2464} {2464}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 12320 3 {2464} {2464} = 0 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_12432 :
    gWith (fun G => ¬ Group.IsSolvable G) 12432 ≤ gWith (fun G => IsSimpleGroup G) 12432 + 76975368 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 7) (by decide : 1 < 12432) {168, 336} {168, 336, 6216}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 12432 7 {168, 336} {168, 336, 6216} = 76975368 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_12636 :
    gWith (fun G => ¬ Group.IsSolvable G) 12636 ≤ gWith (fun G => IsSimpleGroup G) 12636 + 7516056397496160 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 4) (by decide : 1 < 12636) {1404} {1404, 4212}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 12636 4 {1404} {1404, 4212} = 7516056397496160 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_13500 :
    gWith (fun G => ¬ Group.IsSolvable G) 13500 ≤ gWith (fun G => IsSimpleGroup G) 13500 + 3105032514064 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 13500) {60} {60, 180, 300, 540, 900, 1500, 2700, 4500}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 13500 8 {60} {60, 180, 300, 540, 900, 1500, 2700, 4500} = 3105032514064 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_13776 :
    gWith (fun G => ¬ Group.IsSolvable G) 13776 ≤ gWith (fun G => IsSimpleGroup G) 13776 + 1847134437584047368 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 7) (by decide : 1 < 13776) {168, 336, 6888} {168, 336, 6888}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 13776 7 {168, 336, 6888} {168, 336, 6888} = 1847134437584047368 by decide +kernel] at h

theorem nonsolvable_proper_catalogue_13800 :
    gWith (fun G => ¬ Group.IsSolvable G) 13800 ≤ gWith (fun G => IsSimpleGroup G) 13800 + 30643240 := by
  have h := nonsolvable_le_simple_add_catalogue (fuel := 8) (by decide : 1 < 13800) {60} {60, 120, 300, 600, 1380, 2760, 6900}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 13800 8 {60} {60, 120, 300, 600, 1380, 2760, 6900} = 30643240 by decide +kernel] at h

end Erdos1160.SeedFourteen
