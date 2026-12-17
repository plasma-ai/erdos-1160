module

public import Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.SeedThirteenInverseFusionRows

public section

open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem inverseFusion_zero_612 : gWith (fun G => ¬ Group.IsSolvable G) 612 = 0 :=
  inverseFusion_test (p := 17) (k := 8) (q := 36) (source := 3) (fiber := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_8288 : gWith (fun G => ¬ Group.IsSolvable G) 8288 = 0 :=
  inverseFusion_test (p := 37) (k := 18) (q := 224) (source := 7) (fiber := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_9568 : gWith (fun G => ¬ Group.IsSolvable G) 9568 = 0 :=
  inverseFusion_test (p := 23) (k := 11) (q := 416) (source := 0) (fiber := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_9672 : gWith (fun G => ¬ Group.IsSolvable G) 9672 = 0 :=
  inverseFusion_test (p := 31) (k := 15) (q := 312) (source := 3) (fiber := 14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_10224 : gWith (fun G => ¬ Group.IsSolvable G) 10224 = 0 :=
  inverseFusion_test (p := 71) (k := 35) (q := 144) (source := 3) (fiber := 34)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_11856 : gWith (fun G => ¬ Group.IsSolvable G) 11856 = 0 :=
  inverseFusion_test (p := 13) (k := 6) (q := 912) (source := 3) (fiber := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_12312 : gWith (fun G => ¬ Group.IsSolvable G) 12312 = 0 :=
  inverseFusion_test (p := 19) (k := 9) (q := 648) (source := 3) (fiber := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_12640 : gWith (fun G => ¬ Group.IsSolvable G) 12640 = 0 :=
  inverseFusion_test (p := 79) (k := 39) (q := 160) (source := 0) (fiber := 40)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedFourteen
