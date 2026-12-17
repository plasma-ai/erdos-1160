module

public import Erdos1160.SeedThirteenPrimeSocleDivisors
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Interval

public section

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem order9828_edge_arithmetic : ∀ c ∈ SeedThirteen.socleFactoredDivisors 9828, c ≤ 99 → ∀ d ∈ SeedThirteen.socleFactoredDivisors 9828, 2 ≤ d → d+1 ∣ 9828 →
      ∀ j ∈ Finset.Icc (-10 : ℤ) 10, (d : ℤ) ≡ j [ZMOD 4] → j^2 ≤ c →
      (9828 : ℤ) * (d-j)^2 = 13 * (c : ℤ)^2 * d * (d+1) → c = 28 := by decide +kernel

end Erdos1160.SeedFourteen
