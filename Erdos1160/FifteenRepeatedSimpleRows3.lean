module

public import Erdos1160.FifteenRepeatedSimpleTest

public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem repeated_simple_zero_23712 : gWith (fun G => IsSimpleGroup G) 23712 = 0 :=
  simple_zero_of_repeated (p := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_23800 : gWith (fun G => IsSimpleGroup G) 23800 = 0 :=
  simple_zero_of_repeated (p := 17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_24960 : gWith (fun G => IsSimpleGroup G) 24960 = 0 :=
  simple_zero_of_repeated (p := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_25272 : gWith (fun G => IsSimpleGroup G) 25272 = 0 :=
  simple_zero_of_repeated (p := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_25520 : gWith (fun G => IsSimpleGroup G) 25520 = 0 :=
  simple_zero_of_repeated (p := 29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_25536 : gWith (fun G => IsSimpleGroup G) 25536 = 0 :=
  simple_zero_of_repeated (p := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFifteen
