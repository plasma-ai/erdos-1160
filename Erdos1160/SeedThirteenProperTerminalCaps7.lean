module

public import Erdos1160.SeedThirteenProperRadicalLifts
import all Erdos1160.CumulativeTwelveFullIndexCounts
import all Erdos1160.Order3600Count
import all Erdos1160.Order3648Solvable
import all Erdos1160.Order3744Solvable
import all Erdos1160.Order3780NonsolvableCount
import all Erdos1160.Order3960NonsolvableCount
import all Erdos1160.Order4032NonsolvableCount
import all Erdos1160.Order4080Count

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

theorem properTerminal_3600 : gWith (fun G => solvableRadical G = ⊥) 3600 ≤ properTerminalCap 3600 :=
  gWith_order3600_radical_free_le_one

theorem properTerminal_3648 : gWith (fun G => solvableRadical G = ⊥) 3648 ≤ properTerminalCap 3648 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3648)).trans (gWith_order3648_nonsolvable_eq_zero.le)

theorem properTerminal_3744 : gWith (fun G => solvableRadical G = ⊥) 3744 ≤ properTerminalCap 3744 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3744)).trans (gWith_order3744_nonsolvable_eq_zero.le)

theorem properTerminal_3780 : gWith (fun G => solvableRadical G = ⊥) 3780 ≤ properTerminalCap 3780 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3780)).trans (gWith_order3780_nonsolvable_le)

theorem properTerminal_3900 : gWith (fun G => solvableRadical G = ⊥) 3900 ≤ properTerminalCap 3900 :=
  (properTerminal_le_all 3900).trans ((Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (by decide +kernel : 3900 ∈ cumulativeTwelveFullIndexOrders)).trans cumulative_twelve_full_index_subtotal_le)

theorem properTerminal_3960 : gWith (fun G => solvableRadical G = ⊥) 3960 ≤ properTerminalCap 3960 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 3960)).trans (gWith_order3960_nonsolvable_le)

theorem properTerminal_4032 : gWith (fun G => solvableRadical G = ⊥) 4032 ≤ properTerminalCap 4032 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 4032)).trans (gWith_order4032_nonsolvable_le)

theorem properTerminal_4080 : gWith (fun G => solvableRadical G = ⊥) 4080 ≤ properTerminalCap 4080 :=
  (properTerminal_le_all 4080).trans (g_order4080_le)

end Erdos1160.SeedThirteen
