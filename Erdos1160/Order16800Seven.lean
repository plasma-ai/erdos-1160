module

public import Erdos1160.Order16800Three
public import Erdos1160.SevenNormalizers

/-! # The Sylow seven-subgroup is self-centralizing at order 16800 -/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows Erdos1160.SeedThirteen

namespace Erdos1160.Order16800

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem odd_options : ∀ r ∈ socleFactoredDivisors 2400,
    primeSylowIncidenceConditions 10 16800 7 r → ∀ t ∈ (6 : ℕ).divisors, 1 < t →
    7 * t ∣ 16800 / r → ¬ 2 ∣ 16800 / r / (7 * t) → ¬ 3 ∣ 7 * (16800 / r / (7 * t)) →
    16800 / r / (7 * t) = 1 ∧ 16800 / r = 42 := by decide +kernel

theorem seven_normalizer {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 16800) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 7 G) : Nat.card P = 7 ∧ Nat.card (centralizer (P : Set G)) = 7 ∧
      Nat.card (normalizer (P : Set G)) = 7 * 6 := by
  obtain ⟨hP, r, hr, hcond, t, ht, hgt, hd, ho, hC, hN⟩ :=
    seven_normalizer_odd_complement (a := 2400) hG hns (by decide) rfl (by decide) P
  have hnc := three_not_dvd_centralizer hG hns P hP
  rw [hC] at hnc
  obtain ⟨hc, hn⟩ := odd_options r hr hcond t ht hgt hd ho hnc
  exact ⟨hP, by rw [hC, hc], hN.trans hn⟩

end Erdos1160.Order16800
