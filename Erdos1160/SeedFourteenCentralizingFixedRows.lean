module

public import Erdos1160.CentralizingSylowFixedCountScreen

@[expose] public section

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem gWith_order8800_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 8800 = 0 :=
  simple_zero_of_centralizing_fixed_count (p := 11) (a := 800)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem gWith_order10296_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 10296 = 0 :=
  simple_zero_of_centralizing_fixed_count (p := 11) (a := 936)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem gWith_order13728_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 13728 = 0 :=
  simple_zero_of_centralizing_fixed_count (p := 11) (a := 1248)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem gWith_order14904_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 14904 = 0 :=
  simple_zero_of_centralizing_fixed_count (p := 23) (a := 648)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem gWith_order14976_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 14976 = 0 :=
  simple_zero_of_centralizing_fixed_count (p := 13) (a := 1152)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFourteen
