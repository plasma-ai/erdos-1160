module

public import Erdos1160.FifteenRepeatedSimpleTest

public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem repeated_simple_zero_19040 : gWith (fun G => IsSimpleGroup G) 19040 = 0 :=
  simple_zero_of_repeated (p := 17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_19320 : gWith (fun G => IsSimpleGroup G) 19320 = 0 :=
  simple_zero_of_repeated (p := 23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_19712 : gWith (fun G => IsSimpleGroup G) 19712 = 0 :=
  simple_zero_of_repeated (p := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_20416 : gWith (fun G => IsSimpleGroup G) 20416 = 0 :=
  simple_zero_of_repeated (p := 29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_20800 : gWith (fun G => IsSimpleGroup G) 20800 = 0 :=
  simple_zero_of_repeated (p := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_20944 : gWith (fun G => IsSimpleGroup G) 20944 = 0 :=
  simple_zero_of_repeated (p := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFifteen
