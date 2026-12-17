module

public import Erdos1160.ProperSocleLargeCounts
public import Erdos1160.ProperSimplePrimeGeneratorCaps
public import Erdos1160.SeedThirteenProperTerminalCap
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SingleSimpleSocleClassBudget

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properSimpleFactorOrders : Finset ℕ := [60, 120, 168, 336, 360, 420, 480, 504, 660, 720, 756, 840, 960, 1008, 1040, 1080, 1092, 1232, 1260, 1320, 1344, 1404, 1440, 1512, 1560, 1575, 1620, 1680, 1716, 1920, 1980, 2016, 2080, 2100, 2160, 2200, 2268, 2464, 2520, 2688, 2808, 2880, 3024, 3120, 3168, 3240, 3360, 3432, 3744, 3780, 3960, 4032, 4080].toFinset

def properSimpleAutCap : ℕ → ℕ
  | 60 => 120
  | 120 => 576
  | 168 => 336
  | 336 => 336
  | 360 => 4320
  | 420 => 8100
  | 480 => 262144
  | 504 => 362880
  | 660 => 1320
  | 720 => 2985984
  | 756 => 10077696
  | 840 => 592704
  | 960 => 56623104
  | 1008 => 10077696
  | 1040 => 230400
  | 1080 => 2985984
  | 1092 => 2184
  | 1232 => 313600
  | 1260 => 729000
  | 1320 => 1320
  | 1344 => 56623104
  | 1404 => 104976
  | 1440 => 429981696
  | 1512 => 10077696
  | 1560 => 230400
  | 1575 => 729000
  | 1620 => 11019960576
  | 1680 => 373248000
  | 1716 => 627264
  | 1920 => 21743271936
  | 1980 => 91125000
  | 2016 => 10077696
  | 2080 => 230400
  | 2100 => 27000000
  | 2160 => 557256278016
  | 2200 => 1000000
  | 2268 => 918330048
  | 2464 => 175616000
  | 2520 => 373248000
  | 2688 => 56623104
  | 2808 => 104976
  | 2880 => 21743271936
  | 3024 => 10077696
  | 3120 => 110592000
  | 3168 => 2985984000
  | 3240 => 11019960576
  | 3360 => 268738560000
  | 3432 => 627264
  | 3744 => 5159780352
  | 3780 => 2176782336
  | 3960 => 91125000
  | 4032 => 65548320768
  | 4080 => 3686400
  | _ => 0

def properSimpleFactorCap (s : ℕ) : ℕ := if s = 2160 then 247269335040 else properTerminalCap s

theorem properSimpleFactorCap_sound {s : ℕ} (hs : s ∈ properSimpleFactorOrders) :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ properSimpleFactorCap s := by
  by_cases he : s = 2160
  · subst s
    have hh : gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) 2160 ≤ gWith (fun H => IsSimpleGroup H) 2160 :=
      Higman.gWith_le_of_order_cover (fun _ _ h => h.1)
    exact hh.trans gWith_order2160_simple_le
  · have hterm : properSimpleFactorOrders ⊆ properTerminalOrders := by decide +kernel
    simpa only [properSimpleFactorCap, ite_eq_right he] using
      (simple_nonabelian_le_radical_free s).trans (properTerminalCap_sound (hterm hs))

end Erdos1160.SeedThirteen
