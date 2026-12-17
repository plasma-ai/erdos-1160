module

public import Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.SeedThirteenInverseFusionRows

/-! # Exponent-fifteen solvability from inverse fusion at a prime Sylow subgroup -/

public section

open Erdos1160.SeedThirteen
namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem inverseFusion_zero_16960 : gWith (fun G => ¬ Group.IsSolvable G) 16960 = 0 :=
  inverseFusion_test (p := 53) (k := 26) (q := 320) (source := 0) (fiber := 27)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_17360 : gWith (fun G => ¬ Group.IsSolvable G) 17360 = 0 :=
  inverseFusion_test (p := 31) (k := 15) (q := 560) (source := 7) (fiber := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_18032 : gWith (fun G => ¬ Group.IsSolvable G) 18032 = 0 :=
  inverseFusion_test (p := 23) (k := 11) (q := 784) (source := 7) (fiber := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_18560 : gWith (fun G => ¬ Group.IsSolvable G) 18560 = 0 :=
  inverseFusion_test (p := 29) (k := 14) (q := 640) (source := 0) (fiber := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_18576 : gWith (fun G => ¬ Group.IsSolvable G) 18576 = 0 :=
  inverseFusion_test (p := 43) (k := 21) (q := 432) (source := 3) (fiber := 20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_19968 : gWith (fun G => ¬ Group.IsSolvable G) 19968 = 0 :=
  inverseFusion_test (p := 13) (k := 6) (q := 1536) (source := 3) (fiber := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_23112 : gWith (fun G => ¬ Group.IsSolvable G) 23112 = 0 :=
  inverseFusion_test (p := 107) (k := 53) (q := 216) (source := 3) (fiber := 52)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_23616 : gWith (fun G => ¬ Group.IsSolvable G) 23616 = 0 :=
  inverseFusion_test (p := 41) (k := 20) (q := 576) (source := 3) (fiber := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_27200 : gWith (fun G => ¬ Group.IsSolvable G) 27200 = 0 :=
  inverseFusion_test (p := 17) (k := 8) (q := 1600) (source := 0) (fiber := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_30192 : gWith (fun G => ¬ Group.IsSolvable G) 30192 = 0 :=
  inverseFusion_test (p := 37) (k := 18) (q := 816) (source := 3) (fiber := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem inverseFusion_zero_32136 : gWith (fun G => ¬ Group.IsSolvable G) 32136 = 0 :=
  inverseFusion_test (p := 13) (k := 6) (q := 2472) (source := 3) (fiber := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedFifteen
