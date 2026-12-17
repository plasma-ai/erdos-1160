module

public import Erdos1160.SeedThirteenProperRadicalLifts
import all Erdos1160.Order2400NonsolvableCount
import all Erdos1160.Order2448NonsolvableCount
import all Erdos1160.Order2464And3432Solvable
import all Erdos1160.Order2520CompleteCount
import all Erdos1160.Order2640SmallSylowImage
import all Erdos1160.Order2688Count
import all Erdos1160.Order2700NonsolvableCount
import all Erdos1160.Order2800Solvable
import all Erdos1160.Order2808Solvable
import all Erdos1160.Order2880NonsolvableCount
import all Erdos1160.Order2940NonsolvableCount
import all Erdos1160.Order2976NonsolvableCount

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

theorem properTerminal_2400 : gWith (fun G => solvableRadical G = ⊥) 2400 ≤ properTerminalCap 2400 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2400)).trans (gWith_order2400_nonsolvable_le)

theorem properTerminal_2448 : gWith (fun G => solvableRadical G = ⊥) 2448 ≤ properTerminalCap 2448 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2448)).trans (gWith_order2448_nonsolvable_le)

theorem properTerminal_2464 : gWith (fun G => solvableRadical G = ⊥) 2464 ≤ properTerminalCap 2464 :=
  evenFixed_radical_free_zero (by decide) (by decide)

theorem properTerminal_2520 : gWith (fun G => solvableRadical G = ⊥) 2520 ≤ properTerminalCap 2520 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2520)).trans (Order2520.gWith_order2520_nonsolvable_le)

theorem properTerminal_2640 : gWith (fun G => solvableRadical G = ⊥) 2640 ≤ properTerminalCap 2640 :=
  (properTerminal_le_all 2640).trans (g_order2640_le)

theorem properTerminal_2688 : gWith (fun G => solvableRadical G = ⊥) 2688 ≤ properTerminalCap 2688 :=
  (properTerminal_le_all 2688).trans (order2688_le)

theorem properTerminal_2700 : gWith (fun G => solvableRadical G = ⊥) 2700 ≤ properTerminalCap 2700 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2700)).trans (gWith_order2700_nonsolvable_le)

theorem properTerminal_2800 : gWith (fun G => solvableRadical G = ⊥) 2800 ≤ properTerminalCap 2800 :=
  (properTerminal_le_all 2800).trans (g_order2800_le)

theorem properTerminal_2808 : gWith (fun G => solvableRadical G = ⊥) 2808 ≤ properTerminalCap 2808 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2808)).trans (gWith_order2808_nonsolvable_eq_zero.le)

theorem properTerminal_2880 : gWith (fun G => solvableRadical G = ⊥) 2880 ≤ properTerminalCap 2880 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2880)).trans (gWith_order2880_nonsolvable_le)

theorem properTerminal_2940 : gWith (fun G => solvableRadical G = ⊥) 2940 ≤ properTerminalCap 2940 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2940)).trans (gWith_order2940_nonsolvable_le)

theorem properTerminal_2976 : gWith (fun G => solvableRadical G = ⊥) 2976 ≤ properTerminalCap 2976 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2976)).trans (gWith_order2976_nonsolvable_le)

end Erdos1160.SeedThirteen
