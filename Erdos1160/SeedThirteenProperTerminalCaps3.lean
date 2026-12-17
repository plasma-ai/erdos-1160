module

public import Erdos1160.SeedThirteenProperRadicalLifts
import all Erdos1160.Order1404Count
import all Erdos1160.Order1440
import all Erdos1160.Order1512NonsolvableCount
import all Erdos1160.Order1560
import all Erdos1160.Order1620NonsolvableCount
import all Erdos1160.Order1680Nonsolvable
import all Erdos1160.Order1716Count
import all Erdos1160.Order1800Count
import all Erdos1160.OrderFifteenHundredCount
import all Erdos1160.OrderFifteenSeventyFive
import all Erdos1160.PrimeSquareMixedTransferCounts

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

theorem properTerminal_1400 : gWith (fun G => solvableRadical G = ⊥) 1400 ≤ properTerminalCap 1400 :=
  (properTerminal_le_all 1400).trans (g_order1400_le)

theorem properTerminal_1404 : gWith (fun G => solvableRadical G = ⊥) 1404 ≤ properTerminalCap 1404 :=
  (properTerminal_le_all 1404).trans (order1404_le)

theorem properTerminal_1440 : gWith (fun G => solvableRadical G = ⊥) 1440 ≤ properTerminalCap 1440 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 1440)).trans (gWith_nonsolvable_order1440_le)

theorem properTerminal_1500 : gWith (fun G => solvableRadical G = ⊥) 1500 ≤ properTerminalCap 1500 :=
  (properTerminal_le_all 1500).trans (g_fifteen_hundred_le)

theorem properTerminal_1512 : gWith (fun G => solvableRadical G = ⊥) 1512 ≤ properTerminalCap 1512 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 1512)).trans (gWith_order1512_nonsolvable_le)

theorem properTerminal_1560 : gWith (fun G => solvableRadical G = ⊥) 1560 ≤ properTerminalCap 1560 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 1560)).trans (gWith_nonsolvable_order1560_le)

theorem properTerminal_1575 : gWith (fun G => solvableRadical G = ⊥) 1575 ≤ properTerminalCap 1575 :=
  (properTerminal_le_all 1575).trans (g_fifteen_seventy_five_le)

theorem properTerminal_1620 : gWith (fun G => solvableRadical G = ⊥) 1620 ≤ properTerminalCap 1620 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 1620)).trans (gWith_order1620_nonsolvable_le)

theorem properTerminal_1680 : gWith (fun G => solvableRadical G = ⊥) 1680 ≤ properTerminalCap 1680 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 1680)).trans (gWith_nonsolvable_order1680_le)

theorem properTerminal_1716 : gWith (fun G => solvableRadical G = ⊥) 1716 ≤ properTerminalCap 1716 :=
  (properTerminal_le_all 1716).trans (g_order1716_le)

theorem properTerminal_1764 : gWith (fun G => solvableRadical G = ⊥) 1764 ≤ properTerminalCap 1764 :=
  (properTerminal_le_all 1764).trans (g_order1764_le)

theorem properTerminal_1800 : gWith (fun G => solvableRadical G = ⊥) 1800 ≤ properTerminalCap 1800 :=
  (properTerminal_le_all 1800).trans (g_one_thousand_eight_hundred_le)

end Erdos1160.SeedThirteen
