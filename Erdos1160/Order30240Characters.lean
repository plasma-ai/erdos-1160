module

public import Erdos1160.Order30240Five
public import Erdos1160.SevenNormalizers

/-! # Exclusion of simple groups of order 30240 -/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows Erdos1160.SeedThirteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem odd_options : ∀ r ∈ socleFactoredDivisors 4320,
    primeSylowIncidenceConditions 10 30240 7 r → ∀ t ∈ (6 : ℕ).divisors, 1 < t →
    7 * t ∣ 30240 / r → ¬ 2 ∣ 30240 / r / (7 * t) →
    30240 / r / (7 * t) = 5 ∧ 30240 / r = 105 := by decide +kernel

theorem simple_30240_eq_zero : gWith (fun G => IsSimpleGroup G) 30240 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 G := default
  obtain ⟨hP, r, hr, hcond, t, ht, hgt, hd, ho, hC, hN⟩ :=
    seven_normalizer_odd_complement (a := 4320) hG hns (by decide) rfl (by decide) P
  obtain ⟨hc, hn⟩ := odd_options r hr hcond t ht hgt hd ho
  rw [hc] at hC
  exact Order30240.five_centralizer hG hns P hP hC (hN.trans hn)

end Erdos1160.SeedFifteen
