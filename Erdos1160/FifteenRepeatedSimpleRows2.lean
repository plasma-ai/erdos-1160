module

public import Erdos1160.FifteenRepeatedSimpleTest

public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem repeated_simple_zero_21060 : gWith (fun G => IsSimpleGroup G) 21060 = 0 :=
  simple_zero_of_repeated (p := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_21252 : gWith (fun G => IsSimpleGroup G) 21252 = 0 :=
  simple_zero_of_repeated (p := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_22200 : gWith (fun G => IsSimpleGroup G) 22200 = 0 :=
  simple_zero_of_repeated (p := 37) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_22360 : gWith (fun G => IsSimpleGroup G) 22360 = 0 :=
  simple_zero_of_repeated (p := 43) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_23408 : gWith (fun G => IsSimpleGroup G) 23408 = 0 :=
  simple_zero_of_repeated (p := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_23436 : gWith (fun G => IsSimpleGroup G) 23436 = 0 :=
  simple_zero_of_repeated (p := 31) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFifteen
