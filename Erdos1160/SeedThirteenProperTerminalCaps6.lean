module

public import Erdos1160.SeedThirteenProperRadicalLifts
import all Erdos1160.CumulativeTwelveTwiceOdd
import all Erdos1160.Order2352And3000Count
import all Erdos1160.Order2464And3432Solvable
import all Erdos1160.Order3024NonsolvableCount
import all Erdos1160.Order3120NonsolvableCount
import all Erdos1160.Order3168Solvable
import all Erdos1160.Order3240NonsolvableCount
import all Erdos1160.Order3300NonsolvableCount
import all Erdos1160.Order3360NonsolvableCount
import all Erdos1160.Order3420NonsolvableCount
import all Erdos1160.Order3444Solvable
import all Erdos1160.Order3528NonsolvableCount

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

theorem properTerminal_3000 : gWith (fun G => solvableRadical G = ⊥) 3000 ≤ properTerminalCap 3000 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3000)).trans (gWith_order3000_nonsolvable_le)

theorem properTerminal_3024 : gWith (fun G => solvableRadical G = ⊥) 3024 ≤ properTerminalCap 3024 :=
  gWith_order3024_radical_free_le

theorem properTerminal_3120 : gWith (fun G => solvableRadical G = ⊥) 3120 ≤ properTerminalCap 3120 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3120)).trans (gWith_order3120_nonsolvable_le)

theorem properTerminal_3150 : gWith (fun G => solvableRadical G = ⊥) 3150 ≤ properTerminalCap 3150 :=
  (properTerminal_le_all 3150).trans ((Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (by decide +kernel : 3150 ∈ cumulativeTwelveTwiceOddOrders)).trans cumulative_twelve_twice_odd_subtotal_le)

theorem properTerminal_3168 : gWith (fun G => solvableRadical G = ⊥) 3168 ≤ properTerminalCap 3168 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3168)).trans (gWith_order3168_nonsolvable_eq_zero.le)

theorem properTerminal_3240 : gWith (fun G => solvableRadical G = ⊥) 3240 ≤ properTerminalCap 3240 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3240)).trans (gWith_order3240_nonsolvable_le)

theorem properTerminal_3300 : gWith (fun G => solvableRadical G = ⊥) 3300 ≤ properTerminalCap 3300 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3300)).trans (gWith_order3300_nonsolvable_le)

theorem properTerminal_3360 : gWith (fun G => solvableRadical G = ⊥) 3360 ≤ properTerminalCap 3360 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3360)).trans (gWith_order3360_nonsolvable_le)

theorem properTerminal_3420 : gWith (fun G => solvableRadical G = ⊥) 3420 ≤ properTerminalCap 3420 :=
  (properTerminal_le_all 3420).trans (g_order3420_le)

theorem properTerminal_3432 : gWith (fun G => solvableRadical G = ⊥) 3432 ≤ properTerminalCap 3432 :=
  evenFixed_radical_free_zero (by decide) (by decide)

theorem properTerminal_3444 : gWith (fun G => solvableRadical G = ⊥) 3444 ≤ properTerminalCap 3444 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3444)).trans (gWith_order3444_nonsolvable_eq_zero.le)

theorem properTerminal_3528 : gWith (fun G => solvableRadical G = ⊥) 3528 ≤ properTerminalCap 3528 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3528)).trans (gWith_order3528_nonsolvable_le)

end Erdos1160.SeedThirteen
