module

public import Erdos1160.SeedFourteenExcludedSylowRows
public import Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedThirteenInverseFusionRows
import Erdos1160.SeedThirteenRepeatedCycleRows
import Erdos1160.Order1260SimpleDivisors
import Erdos1160.Order2700SimpleDivisors
import Erdos1160.Order2880RadicalQuotients

public section

open Finset
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private abbrev squareFailure (m : ℕ) := ∃ p ∈ m.primeFactors, m.primeFactorsList.count p = 2 ∧
  ∀ r ∈ socleFactoredDivisors (m / p ^ 2), 1 < r → r ≡ 1 [MOD p] →
    (m / p ^ 2 / r).Coprime ((p ^ 2 - 1) * (p ^ 2 - p))

private abbrev repeatTest (n p q : ℕ) := ∀ r ∈ socleFactoredDivisors q, 1 < r → r ≡ 1 [MOD p] →
  ¬ (n / r).Coprime (p - 1) → (r = p + 1 → n / r ∣ p * (p - 1)) →
  let k := (r - 1) / p
  1 < k ∧ r = k * p + 1 ∧ ¬ (n / r) * 2 ∣ p ^ k * k.factorial * (p - 1)

private theorem repeated_not_simple {n p q : ℕ} (hp : p.Prime) (hn : 2 < n)
    (he : n = p * q) (hpq : ¬ p ∣ q) (hr : repeatTest n p q) (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (hc : Nat.card H = n) (hns : ¬ Group.IsSolvable H) : False :=
  false_of_repeated_sylow_normalizer_test hp hn he hpq (socleFactoredDivisors_eq q ▸ hr) H hc hns

private def furtherExclusions : Finset ℕ := {420, 840, 4760, 7140, 7812, 14280, 15624, 15912}

private theorem furtherExclusions_false (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (hns : ¬ Group.IsSolvable H) (hm : Nat.card H ∈ furtherExclusions) : False := by
  simp only [furtherExclusions, mem_insert, mem_singleton] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · have hc := card_eq_sixty_of_simple_dvd_1260 hns (by rw [h]; decide)
    omega
  · exact repeated_not_simple (p := 7) (q := 120) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) H h hns
  · exact false_of_no_nonsolvable inverseFusion_zero_4760.le H h hns
  · exact repeated_not_simple (p := 17) (q := 420) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) H h hns
  · exact false_of_no_nonsolvable repeatedCycle_nonsolvable_7812 H h hns
  · exact repeated_not_simple (p := 17) (q := 840) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) H h hns
  · exact repeated_not_simple (p := 31) (q := 504) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) H h hns
  · exact repeated_not_simple (p := 17) (q := 936) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) H h hns

private abbrev excludedSocleOrder (m : ℕ) := excludedProper m ∨
  (admissible m ∧ m ∉ simpleSocleOrders) ∨ m = 900 ∨ m = 960 ∨ m ∈ furtherExclusions ∨ squareFailure m

private theorem excludedSocleOrder_false (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (hns : ¬ Group.IsSolvable H) (hm : excludedSocleOrder (Nat.card H)) : False := by
  rcases hm with h | ⟨h, hn⟩ | h | h | h | ⟨p, hp, he, hf⟩
  · exact excludedProper_false H hns h
  · exact hn (admissible_sound H hns h)
  · have hc := card_eq_sixty_of_simple_dvd_2700 H hns (by rw [h]; decide)
    omega
  · have hc := card_cases_of_simple_dvd_2880 H hns (by rw [h]; decide)
    rw [h] at hc
    exact (by decide : 960 ∉ ({60, 360, 720} : Finset ℕ)) hc
  · exact furtherExclusions_false H hns h
  · rw [Nat.primeFactorsList_count_eq] at he
    obtain ⟨r, hr, hgt, hmod, hn⟩ := exists_square_sylow_nontrivial_action H hns hp he
    exact hn (hf r (socleFactoredDivisors_eq _ ▸ hr) hgt hmod)

private theorem nonsolvable_socle_row {n B : ℕ} (hn : 0 < n) (S D : Finset ℕ)
    (hdiv : ∀ m ∈ socleFactoredDivisors n, m ∈ S ∨ excludedSocleOrder m)
    (hS : S ⊆ simpleSocleOrders) (hpair : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ n)
    (ht : ∀ s ∈ S, ∀ d ∈ socleFactoredDivisors (n.gcd (simpleAutMultiple s)), s ∣ d → d ∈ D)
    (hD : D ⊆ primeSocleTerminals) (fuel : ℕ) (hu : ∀ d ∈ D, n ≤ 2 ^ fuel * d)
    (hc : ∑ d ∈ D, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d fuel n = B) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ B := by
  refine (nonsolvable_le_sum_of_radical_quotient_cost hn D primeSocleTerminalCap ?_
    (fun d hd => terminal_le (hD hd)) hu).trans_eq hc
  intro G hG hns
  have hclass (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hs : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    exact (hdiv _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)).resolve_right
      (excludedSocleOrder_false H hs)
  obtain ⟨s, hs, hd, ha⟩ := exists_single_simple_radical_quotient_bounds
    (A := simpleAutMultiple) hclass (fun H hi h => @simpleAutMultiple_dvd_bound H hi (hS h)) hpair G hG hns
  have hq : Nat.card (G ⧸ solvableRadical G) ∣ n := hG ▸ (solvableRadical G).card_quotient_dvd_card
  exact ht _ hs _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨Nat.dvd_gcd hq ha, (Nat.gcd_pos_of_pos_left _ hn).ne'⟩) hd

theorem nonsolvable_socle_8232 : gWith (fun G => ¬ Group.IsSolvable G) 8232 ≤ 664116600000 :=
  nonsolvable_socle_row (by decide) {168} {168}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_8568 : gWith (fun G => ¬ Group.IsSolvable G) 8568 ≤ 102381225408 :=
  nonsolvable_socle_row (by decide) {168, 504, 1224} {168, 504, 1224}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_8700 : gWith (fun G => ¬ Group.IsSolvable G) 8700 ≤ 612000 :=
  nonsolvable_socle_row (by decide) {60} {60}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_8736 : gWith (fun G => ¬ Group.IsSolvable G) 8736 ≤ 363037704560640 :=
  nonsolvable_socle_row (by decide) {168, 336, 1092, 2184} {168, 336, 1092, 2184}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_9120 : gWith (fun G => ¬ Group.IsSolvable G) 9120 ≤ 67918061568 :=
  nonsolvable_socle_row (by decide) {60, 2280} {60, 120, 2280}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_9180 : gWith (fun G => ¬ Group.IsSolvable G) 9180 ≤ 1853280 :=
  nonsolvable_socle_row (by decide) {60} {60}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_10140 : gWith (fun G => ¬ Group.IsSolvable G) 10140 ≤ 608460 :=
  nonsolvable_socle_row (by decide) {60} {60}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_10440 : gWith (fun G => ¬ Group.IsSolvable G) 10440 ≤ 102879504 :=
  nonsolvable_socle_row (by decide) {60, 360, 3480} {60, 120, 360, 3480}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_10560 : gWith (fun G => ¬ Group.IsSolvable G) 10560 ≤ 186474544552979202048 :=
  nonsolvable_socle_row (by decide) {60, 660, 1320} {60, 120, 660, 1320}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_11040 : gWith (fun G => ¬ Group.IsSolvable G) 11040 ≤ 28600688640 :=
  nonsolvable_socle_row (by decide) {60} {60, 120}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_11400 : gWith (fun G => ¬ Group.IsSolvable G) 11400 ≤ 78451200 :=
  nonsolvable_socle_row (by decide) {60, 2280} {60, 120, 2280}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_12540 : gWith (fun G => ¬ Group.IsSolvable G) 12540 ≤ 543600 :=
  nonsolvable_socle_row (by decide) {60, 660} {60, 660}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_12936 : gWith (fun G => ¬ Group.IsSolvable G) 12936 ≤ 4978713600 :=
  nonsolvable_socle_row (by decide) {168} {168}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_13464 : gWith (fun G => ¬ Group.IsSolvable G) 13464 ≤ 101918210688 :=
  nonsolvable_socle_row (by decide) {1224} {1224}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_13920 : gWith (fun G => ¬ Group.IsSolvable G) 13920 ≤ 56622882816 :=
  nonsolvable_socle_row (by decide) {60, 3480} {60, 120, 3480}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_14196 : gWith (fun G => ¬ Group.IsSolvable G) 14196 ≤ 5280912 :=
  nonsolvable_socle_row (by decide) {1092} {1092}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_14280 : gWith (fun G => ¬ Group.IsSolvable G) 14280 ≤ 874483200 :=
  nonsolvable_socle_row (by decide) {60, 168} {60, 120, 168}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_14520 : gWith (fun G => ¬ Group.IsSolvable G) 14520 ≤ 7584384584280 :=
  nonsolvable_socle_row (by decide) {60, 660, 1320} {60, 120, 660, 1320}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_14580 : gWith (fun G => ¬ Group.IsSolvable G) 14580 ≤ 163336900216329279828 :=
  nonsolvable_socle_row (by decide) {60} {60}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_15000 : gWith (fun G => ¬ Group.IsSolvable G) 15000 ≤ 33752193750195000 :=
  nonsolvable_socle_row (by decide) {60} {60, 120}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_15300 : gWith (fun G => ¬ Group.IsSolvable G) 15300 ≤ 61776000 :=
  nonsolvable_socle_row (by decide) {60} {60}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_15456 : gWith (fun G => ¬ Group.IsSolvable G) 15456 ≤ 4574672191488 :=
  nonsolvable_socle_row (by decide) {168, 336} {168, 336}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_15624 : gWith (fun G => ¬ Group.IsSolvable G) 15624 ≤ 463014720 :=
  nonsolvable_socle_row (by decide) {168, 504} {168, 504}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_15660 : gWith (fun G => ¬ Group.IsSolvable G) 15660 ≤ 2242080 :=
  nonsolvable_socle_row (by decide) {60} {60}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 9 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_socle_15912 : gWith (fun G => ¬ Group.IsSolvable G) 15912 ≤ 101918210688 :=
  nonsolvable_socle_row (by decide) {1224} {1224}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedFourteen
