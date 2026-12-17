module

public import Erdos1160.SeedThirteenProperTerminalCaps0
public import Erdos1160.SeedThirteenProperTerminalCaps1
public import Erdos1160.SeedThirteenProperTerminalCaps2
public import Erdos1160.SeedThirteenProperTerminalCaps3
public import Erdos1160.SeedThirteenProperTerminalCaps4
public import Erdos1160.SeedThirteenProperTerminalCaps5
public import Erdos1160.SeedThirteenProperTerminalCaps6
public import Erdos1160.SeedThirteenProperTerminalCaps7

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properTerminalOrders : Finset ℕ := [60, 120, 168, 180, 240, 300, 336, 360, 420, 480, 504, 540, 600, 612, 660, 672, 720, 756, 760, 780, 840, 900, 960, 1008, 1020, 1040, 1080, 1092, 1140, 1176, 1200, 1224, 1232, 1260, 1320, 1344, 1400, 1404, 1440, 1500, 1512, 1560, 1575, 1620, 1680, 1716, 1764, 1800, 1920, 1980, 2016, 2040, 2080, 2100, 2160, 2200, 2268, 2280, 2340, 2352, 2400, 2448, 2464, 2520, 2640, 2688, 2700, 2800, 2808, 2880, 2940, 2976, 3000, 3024, 3120, 3150, 3168, 3240, 3300, 3360, 3420, 3432, 3444, 3528, 3600, 3648, 3744, 3780, 3900, 3960, 4032, 4080].toFinset

set_option maxRecDepth 8192 in
theorem properTerminalCap_sound {d : ℕ} (hd : d ∈ properTerminalOrders) :
    gWith (fun G => solvableRadical G = ⊥) d ≤ properTerminalCap d := by
  simp only [properTerminalOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact properTerminal_60
  · exact properTerminal_120
  · exact properTerminal_168
  · exact properTerminal_180
  · exact properTerminal_240
  · exact properTerminal_300
  · exact properTerminal_336
  · exact properTerminal_360
  · exact properTerminal_420
  · exact properTerminal_480
  · exact properTerminal_504
  · exact properTerminal_540
  · exact properTerminal_600
  · exact properTerminal_612
  · exact properTerminal_660
  · exact properTerminal_672
  · exact properTerminal_720
  · exact properTerminal_756
  · exact properTerminal_760
  · exact properTerminal_780
  · exact properTerminal_840
  · exact properTerminal_900
  · exact properTerminal_960
  · exact properTerminal_1008
  · exact properTerminal_1020
  · exact properTerminal_1040
  · exact properTerminal_1080
  · exact properTerminal_1092
  · exact properTerminal_1140
  · exact properTerminal_1176
  · exact properTerminal_1200
  · exact properTerminal_1224
  · exact properTerminal_1232
  · exact properTerminal_1260
  · exact properTerminal_1320
  · exact properTerminal_1344
  · exact properTerminal_1400
  · exact properTerminal_1404
  · exact properTerminal_1440
  · exact properTerminal_1500
  · exact properTerminal_1512
  · exact properTerminal_1560
  · exact properTerminal_1575
  · exact properTerminal_1620
  · exact properTerminal_1680
  · exact properTerminal_1716
  · exact properTerminal_1764
  · exact properTerminal_1800
  · exact properTerminal_1920
  · exact properTerminal_1980
  · exact properTerminal_2016
  · exact properTerminal_2040
  · exact properTerminal_2080
  · exact properTerminal_2100
  · exact properTerminal_2160
  · exact properTerminal_2200
  · exact properTerminal_2268
  · exact properTerminal_2280
  · exact properTerminal_2340
  · exact properTerminal_2352
  · exact properTerminal_2400
  · exact properTerminal_2448
  · exact properTerminal_2464
  · exact properTerminal_2520
  · exact properTerminal_2640
  · exact properTerminal_2688
  · exact properTerminal_2700
  · exact properTerminal_2800
  · exact properTerminal_2808
  · exact properTerminal_2880
  · exact properTerminal_2940
  · exact properTerminal_2976
  · exact properTerminal_3000
  · exact properTerminal_3024
  · exact properTerminal_3120
  · exact properTerminal_3150
  · exact properTerminal_3168
  · exact properTerminal_3240
  · exact properTerminal_3300
  · exact properTerminal_3360
  · exact properTerminal_3420
  · exact properTerminal_3432
  · exact properTerminal_3444
  · exact properTerminal_3528
  · exact properTerminal_3600
  · exact properTerminal_3648
  · exact properTerminal_3744
  · exact properTerminal_3780
  · exact properTerminal_3900
  · exact properTerminal_3960
  · exact properTerminal_4032
  · exact properTerminal_4080

end Erdos1160.SeedThirteen
