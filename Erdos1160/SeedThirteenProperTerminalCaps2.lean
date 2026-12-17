module

public import Erdos1160.SeedThirteenProperRadicalLifts
import all Erdos1160.CumulativeTwelveExpandedPrime
import all Erdos1160.Order1040Solvable
import all Erdos1160.Order1080Count
import all Erdos1160.Order1092Count
import all Erdos1160.Order1232Count
import all Erdos1160.Order1260NonsolvableCount
import all Erdos1160.Order1344Count
import all Erdos1160.Order3960NonsolvableReduction
import all Erdos1160.OrderOneThousandOneHundredSeventySix
import all Erdos1160.OrderOneThousandTwoHundredTwentyFourSharp
import all Erdos1160.OrderTwelveHundred
import all Erdos1160.SixtyPrimeSylowFive

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

theorem properTerminal_1020 : gWith (fun G => solvableRadical G = ⊥) 1020 ≤ properTerminalCap 1020 :=
  (properTerminal_le_all 1020).trans (g_le_exponent_ten_cap (by decide) (by decide) (by decide))

theorem properTerminal_1040 : gWith (fun G => solvableRadical G = ⊥) 1040 ≤ properTerminalCap 1040 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 1040)).trans (gWith_order1040_nonsolvable_eq_zero.le)

theorem properTerminal_1080 : gWith (fun G => solvableRadical G = ⊥) 1080 ≤ properTerminalCap 1080 :=
  (properTerminal_le_all 1080).trans (g_order1080_le)

theorem properTerminal_1092 : gWith (fun G => solvableRadical G = ⊥) 1092 ≤ properTerminalCap 1092 :=
  (properTerminal_le_all 1092).trans (order1092_le)

theorem properTerminal_1140 : gWith (fun G => solvableRadical G = ⊥) 1140 ≤ properTerminalCap 1140 :=
  (properTerminal_le_all 1140).trans (g_order1140_le)

theorem properTerminal_1176 : gWith (fun G => solvableRadical G = ⊥) 1176 ≤ properTerminalCap 1176 :=
  (properTerminal_le_all 1176).trans (g_one_thousand_one_hundred_seventy_six_le)

theorem properTerminal_1200 : gWith (fun G => solvableRadical G = ⊥) 1200 ≤ properTerminalCap 1200 :=
  (properTerminal_le_all 1200).trans (g_twelve_hundred_le)

theorem properTerminal_1224 : gWith (fun G => solvableRadical G = ⊥) 1224 ≤ properTerminalCap 1224 :=
  (properTerminal_le_all 1224).trans (g_one_thousand_two_hundred_twenty_four_sharp_le)

theorem properTerminal_1232 : gWith (fun G => solvableRadical G = ⊥) 1232 ≤ properTerminalCap 1232 :=
  (properTerminal_le_all 1232).trans (order1232_le)

theorem properTerminal_1260 : gWith (fun G => solvableRadical G = ⊥) 1260 ≤ properTerminalCap 1260 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 1260)).trans (gWith_nonsolvable_order1260_le)

theorem properTerminal_1320 : gWith (fun G => solvableRadical G = ⊥) 1320 ≤ properTerminalCap 1320 :=
  gWith_radical_free_1320_le

theorem properTerminal_1344 : gWith (fun G => solvableRadical G = ⊥) 1344 ≤ properTerminalCap 1344 :=
  (properTerminal_le_all 1344).trans (g_order1344_le_19321873413612)

end Erdos1160.SeedThirteen
