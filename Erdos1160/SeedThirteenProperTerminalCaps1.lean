module

public import Erdos1160.SeedThirteenProperRadicalLifts
import all Erdos1160.CumulativeTwelveExpandedPrime
import all Erdos1160.Order2688SmallQuotientCounts
import all Erdos1160.Order3300NonsolvableCount
import all Erdos1160.Order720Count
import all Erdos1160.Order840Count
import all Erdos1160.Order960Nonsolvable
import all Erdos1160.OrderNineHundred
import all Erdos1160.OrderOneThousandEight
import all Erdos1160.OrderSevenHundredFiftySix
import all Erdos1160.OrderSevenHundredSixty
import all Erdos1160.OrderSixHundred
import all Erdos1160.OrderSixHundredTwelve

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

theorem properTerminal_600 : gWith (fun G => solvableRadical G = ⊥) 600 ≤ properTerminalCap 600 :=
  (properTerminal_le_all 600).trans (g_six_hundred_le)

theorem properTerminal_612 : gWith (fun G => solvableRadical G = ⊥) 612 ≤ properTerminalCap 612 :=
  (properTerminal_le_all 612).trans (g_six_hundred_twelve_le)

theorem properTerminal_660 : gWith (fun G => solvableRadical G = ⊥) 660 ≤ properTerminalCap 660 :=
  gWith_radical_free_660_le

theorem properTerminal_672 : gWith (fun G => solvableRadical G = ⊥) 672 ≤ properTerminalCap 672 :=
  (properTerminal_le_all 672).trans (g_order672_le_233897440)

theorem properTerminal_720 : gWith (fun G => solvableRadical G = ⊥) 720 ≤ properTerminalCap 720 :=
  (properTerminal_le_all 720).trans (g_order720_le)

theorem properTerminal_756 : gWith (fun G => solvableRadical G = ⊥) 756 ≤ properTerminalCap 756 :=
  (properTerminal_le_all 756).trans (g_seven_hundred_fifty_six_le)

theorem properTerminal_760 : gWith (fun G => solvableRadical G = ⊥) 760 ≤ properTerminalCap 760 :=
  (properTerminal_le_all 760).trans (g_seven_hundred_sixty_le)

theorem properTerminal_780 : gWith (fun G => solvableRadical G = ⊥) 780 ≤ properTerminalCap 780 :=
  (properTerminal_le_all 780).trans (g_le_exponent_ten_cap (by decide) (by decide) (by decide))

theorem properTerminal_840 : gWith (fun G => solvableRadical G = ⊥) 840 ≤ properTerminalCap 840 :=
  (properTerminal_le_all 840).trans (order840_le)

theorem properTerminal_900 : gWith (fun G => solvableRadical G = ⊥) 900 ≤ properTerminalCap 900 :=
  (properTerminal_le_all 900).trans (g_nine_hundred_le)

theorem properTerminal_960 : gWith (fun G => solvableRadical G = ⊥) 960 ≤ properTerminalCap 960 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 960)).trans (gWith_order960_nonsolvable_le)

theorem properTerminal_1008 : gWith (fun G => solvableRadical G = ⊥) 1008 ≤ properTerminalCap 1008 :=
  (properTerminal_le_all 1008).trans (g_one_thousand_eight_le)

end Erdos1160.SeedThirteen
