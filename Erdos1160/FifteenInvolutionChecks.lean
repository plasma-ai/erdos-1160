module

public import Erdos1160.SimpleCharacterTest

/-! # Incompatible involution traces at two orders -/

@[expose] public section

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


theorem simple_31680_eq_zero : gWith (fun G => IsSimpleGroup G) 31680 = 0 :=
  simple_zero_of_incompatible_values (p := 11) (a := 2880) (d := 32) (e := 45)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem simple_32760_eq_zero : gWith (fun G => IsSimpleGroup G) 32760 = 0 :=
  simple_zero_of_incompatible_values (p := 13) (a := 2520) (d := 90) (e := 105)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedFifteen
