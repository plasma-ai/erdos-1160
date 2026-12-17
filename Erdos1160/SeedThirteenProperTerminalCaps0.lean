module

public import Erdos1160.SeedThirteenProperRadicalLifts
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.Order3960NonsolvableReduction
import all Erdos1160.OrderFiveHundredForty
import all Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import all Erdos1160.OrderFourHundredEightyNonsolvableCount
import all Erdos1160.OrderFourHundredTwenty
import all Erdos1160.OrderOneHundredEighty
import all Erdos1160.OrderOneHundredSixtyEight
import all Erdos1160.OrderThreeHundredSharp
import all Erdos1160.OrderThreeHundredThirtySix

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

theorem properTerminal_60 : gWith (fun G => solvableRadical G = ⊥) 60 ≤ properTerminalCap 60 :=
  gWith_order_sixty_radical_free_le_one

theorem properTerminal_120 : gWith (fun G => solvableRadical G = ⊥) 120 ≤ properTerminalCap 120 :=
  gWith_order_one_hundred_twenty_radical_free_le_one

theorem properTerminal_168 : gWith (fun G => solvableRadical G = ⊥) 168 ≤ properTerminalCap 168 :=
  (properTerminal_le_all 168).trans (g_one_hundred_sixty_eight_le_1400)

theorem properTerminal_180 : gWith (fun G => solvableRadical G = ⊥) 180 ≤ properTerminalCap 180 :=
  (properTerminal_le_all 180).trans (g_one_hundred_eighty_le)

theorem properTerminal_240 : gWith (fun G => solvableRadical G = ⊥) 240 ≤ properTerminalCap 240 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 240)).trans (gWith_order_two_hundred_forty_nonsolvable_le)

theorem properTerminal_300 : gWith (fun G => solvableRadical G = ⊥) 300 ≤ properTerminalCap 300 :=
  (properTerminal_le_all 300).trans (g_three_hundred_le_of_cube_one_actions)

theorem properTerminal_336 : gWith (fun G => solvableRadical G = ⊥) 336 ≤ properTerminalCap 336 :=
  (properTerminal_le_all 336).trans (g_three_hundred_thirty_six_le_93864)

theorem properTerminal_360 : gWith (fun G => solvableRadical G = ⊥) 360 ≤ properTerminalCap 360 :=
  gWith_radical_free_360_le

theorem properTerminal_420 : gWith (fun G => solvableRadical G = ⊥) 420 ≤ properTerminalCap 420 :=
  (properTerminal_le_all 420).trans (g_four_hundred_twenty_le)

theorem properTerminal_480 : gWith (fun G => solvableRadical G = ⊥) 480 ≤ properTerminalCap 480 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 480)).trans (gWith_order_four_hundred_eighty_nonsolvable_le)

theorem properTerminal_504 : gWith (fun G => solvableRadical G = ⊥) 504 ≤ properTerminalCap 504 :=
  (properTerminal_le_all 504).trans (g_five_hundred_four_le_873880)

theorem properTerminal_540 : gWith (fun G => solvableRadical G = ⊥) 540 ≤ properTerminalCap 540 :=
  (properTerminal_le_all 540).trans (g_five_hundred_forty_le)

end Erdos1160.SeedThirteen
