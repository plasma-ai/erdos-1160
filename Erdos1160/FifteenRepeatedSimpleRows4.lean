module

public import Erdos1160.FifteenRepeatedSimpleTest

public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem repeated_simple_zero_25760 : gWith (fun G => IsSimpleGroup G) 25760 = 0 :=
  simple_zero_of_repeated (p := 23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_25872 : gWith (fun G => IsSimpleGroup G) 25872 = 0 :=
  simple_zero_of_repeated (p := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_26000 : gWith (fun G => IsSimpleGroup G) 26000 = 0 :=
  simple_zero_of_repeated (p := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_26520 : gWith (fun G => IsSimpleGroup G) 26520 = 0 :=
  simple_zero_of_repeated (p := 17) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_26676 : gWith (fun G => IsSimpleGroup G) 26676 = 0 :=
  simple_zero_of_repeated (p := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem repeated_simple_zero_27456 : gWith (fun G => IsSimpleGroup G) 27456 = 0 :=
  simple_zero_of_repeated (p := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFifteen
