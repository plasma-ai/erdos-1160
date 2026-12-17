module

public import Erdos1160.FifteenRepeatedSimpleTest

public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem repeated_simple_zero_28980 : gWith (fun G => IsSimpleGroup G) 28980 = 0 :=
  simple_zero_of_repeated (p := 23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_29184 : gWith (fun G => IsSimpleGroup G) 29184 = 0 :=
  simple_zero_of_repeated (p := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_29640 : gWith (fun G => IsSimpleGroup G) 29640 = 0 :=
  simple_zero_of_repeated (p := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_31248 : gWith (fun G => IsSimpleGroup G) 31248 = 0 :=
  simple_zero_of_repeated (p := 31) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_31416 : gWith (fun G => IsSimpleGroup G) 31416 = 0 :=
  simple_zero_of_repeated (p := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_32200 : gWith (fun G => IsSimpleGroup G) 32200 = 0 :=
  simple_zero_of_repeated (p := 23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFifteen
