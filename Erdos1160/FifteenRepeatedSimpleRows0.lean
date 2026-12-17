module

public import Erdos1160.FifteenRepeatedSimpleTest

public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem repeated_simple_zero_16640 : gWith (fun G => IsSimpleGroup G) 16640 = 0 :=
  simple_zero_of_repeated (p := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_17248 : gWith (fun G => IsSimpleGroup G) 17248 = 0 :=
  simple_zero_of_repeated (p := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_17680 : gWith (fun G => IsSimpleGroup G) 17680 = 0 :=
  simple_zero_of_repeated (p := 17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_17784 : gWith (fun G => IsSimpleGroup G) 17784 = 0 :=
  simple_zero_of_repeated (p := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_17820 : gWith (fun G => IsSimpleGroup G) 17820 = 0 :=
  simple_zero_of_repeated (p := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_18876 : gWith (fun G => IsSimpleGroup G) 18876 = 0 :=
  simple_zero_of_repeated (p := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFifteen
