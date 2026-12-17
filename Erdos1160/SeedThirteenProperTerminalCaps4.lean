module

public import Erdos1160.SeedThirteenProperRadicalLifts
import all Erdos1160.CumulativeElevenFullIndexCounts
import all Erdos1160.CumulativeTwelveExpandedPrime
import all Erdos1160.CumulativeTwelveTwiceSixtyPrime
import all Erdos1160.Order1920Nonsolvable
import all Erdos1160.Order1980Count
import all Erdos1160.Order2016Nonsolvable
import all Erdos1160.Order2080Solvable
import all Erdos1160.Order2100NonsolvableCount
import all Erdos1160.Order2160DegreeTenCount
import all Erdos1160.Order2200Solvable
import all Erdos1160.Order2268ModelBudget
import all Erdos1160.Order2352And3000Count

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

theorem properTerminal_1920 : gWith (fun G => solvableRadical G = ⊥) 1920 ≤ properTerminalCap 1920 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 1920)).trans (gWith_order1920_nonsolvable_le)

theorem properTerminal_1980 : gWith (fun G => solvableRadical G = ⊥) 1980 ≤ properTerminalCap 1980 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 1980)).trans (gWith_order1980_nonsolvable_le)

theorem properTerminal_2016 : gWith (fun G => solvableRadical G = ⊥) 2016 ≤ properTerminalCap 2016 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2016)).trans (gWith_order2016_nonsolvable_le)

theorem properTerminal_2040 : gWith (fun G => solvableRadical G = ⊥) 2040 ≤ properTerminalCap 2040 :=
  (properTerminal_le_all 2040).trans ((Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (by decide +kernel : 2040 ∈ cumulativeElevenFullIndexOrders)).trans cumulative_eleven_full_index_subtotal_le)

theorem properTerminal_2080 : gWith (fun G => solvableRadical G = ⊥) 2080 ≤ properTerminalCap 2080 :=
  (properTerminal_le_all 2080).trans (g_order2080_le)

theorem properTerminal_2100 : gWith (fun G => solvableRadical G = ⊥) 2100 ≤ properTerminalCap 2100 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2100)).trans (gWith_order2100_nonsolvable_le)

theorem properTerminal_2160 : gWith (fun G => solvableRadical G = ⊥) 2160 ≤ properTerminalCap 2160 :=
  gWith_order2160_radical_free_le

theorem properTerminal_2200 : gWith (fun G => solvableRadical G = ⊥) 2200 ≤ properTerminalCap 2200 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2200)).trans (gWith_order2200_nonsolvable_eq_zero.le)

theorem properTerminal_2268 : gWith (fun G => solvableRadical G = ⊥) 2268 ≤ properTerminalCap 2268 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2268)).trans (gWith_order2268_nonsolvable_le)

theorem properTerminal_2280 : gWith (fun G => solvableRadical G = ⊥) 2280 ≤ properTerminalCap 2280 :=
  (properTerminal_le_all 2280).trans (g_order2280_le)

theorem properTerminal_2340 : gWith (fun G => solvableRadical G = ⊥) 2340 ≤ properTerminalCap 2340 :=
  (properTerminal_le_all 2340).trans ((Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (by decide +kernel : 2340 ∈ finiteSeedTwelveExpandedPrimeOrders)).trans sum_g_finiteSeedTwelveExpandedPrimeOrders_le)

theorem properTerminal_2352 : gWith (fun G => solvableRadical G = ⊥) 2352 ≤ properTerminalCap 2352 :=
  (properTerminal_le_nonsolvable (by decide : 1 < 2352)).trans (gWith_order2352_nonsolvable_le)

end Erdos1160.SeedThirteen
