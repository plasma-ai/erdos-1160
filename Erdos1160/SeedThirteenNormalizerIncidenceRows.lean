module

public import Erdos1160.PrimeSylowNormalizerIncidence
public import Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.Order3696Count
import Erdos1160.Order2464And3432Solvable
import Erdos1160.Order1260SimpleDivisors
import Erdos1160.Order2400SimpleDivisors

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def incidenceOrders : Finset ℕ := [4480, 7080, 7392, 7980].toFinset

private abbrev properIncidenceSieve (m : ℕ) :=
  m ∈ simpleSocleOrders ∨ m ∣ 1260 ∨ m ∣ 2400 ∨ m ∣ 2464 ∨ m = 3696 ∨ impossibleProper m

private theorem properIncidenceSieve_sound (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hm : properIncidenceSieve (Nat.card G)) : Nat.card G ∈ simpleSocleOrders := by
  rcases hm with h | h | h | h | h | h
  · exact h
  · rw [card_eq_sixty_of_simple_dvd_1260 hns h]
    decide
  · rw [card_eq_sixty_of_simple_dvd_2400 G hns h]
    decide
  · exact (hns (isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder (n := 2464) (by decide) G h)).elim
  · exact (false_of_proper_normal_size (order3696_has_normal_eleven G h) (by decide) (by rw [h]; decide)).elim
  · exact (impossibleProper_sound h (sylowNecessary_of_simple G hns)).elim

private abbrev incidenceCertificate (n p q a b : ℕ) :=
  ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 5 n p r →
    ∀ s ∈ socleFactoredDivisors b, primeSylowIncidenceConditions 5 n q s →
    p ∣ n / s ∧ ∀ c ∈ socleFactoredDivisors (n / s / p), c ≡ 1 [MOD p] →
      ∀ d ∈ socleFactoredDivisors (n / r / q), d ≡ 1 [MOD q] → n / s * d ≠ n / r * c

private theorem incidence_row {n p q a b M : ℕ} (hn : 2 < n)
    (hp : p.Prime) (hq : q.Prime) (hep : n = p * a) (heq : n = q * b)
    (hap : ¬ p ∣ a) (hbq : ¬ q ∣ b) (hcop : p.Coprime (q - 1))
    (ht : incidenceCertificate n p q a b)
    (hproper : ∀ m ∈ socleFactoredDivisors n, m ≠ n → properIncidenceSieve m)
    (D : Finset ℕ) (hterm : primeSocleTerminalCertificate n D)
    (fuel : ℕ) (hu : ∀ d ∈ D, n ≤ 2 ^ fuel * d)
    (hc : ∑ d ∈ D, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d fuel n = M) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ M := by
  have hclass (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (h : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H ∈ simpleSocleOrders := by
    let : IsSimpleGroup H := hi
    by_cases hH : Nat.card H = n
    · exact (false_of_prime_sylow_incidence_test 5 hn hp hq hep heq hap hbq hcop
        (by simpa only [incidenceCertificate, socleFactoredDivisors_eq] using ht) H hH h).elim
    · exact properIncidenceSieve_sound H h (hproper _ (socleFactoredDivisors_eq _ ▸
        Nat.mem_divisors.mpr ⟨hd, by omega⟩) hH)
  apply (nonsolvable_le_sum_of_radical_quotient_cost (by omega : 0 < n) D primeSocleTerminalCap ?_
    (fun d hd => terminal_le (hterm.2.2 hd)) hu).trans_eq hc
  intro G hG hns
  obtain ⟨s, hs, hd, ha⟩ := exists_single_simple_radical_quotient_bounds hclass
    (fun H hi => @simpleAutMultiple_dvd_bound H hi) hterm.1 G hG hns
  have hdiv : Nat.card (G ⧸ solvableRadical G) ∣ n := hG ▸ (solvableRadical G).card_quotient_dvd_card
  exact hterm.2.1 s hs (hd.trans hdiv) _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨Nat.dvd_gcd hdiv ha, (Nat.gcd_pos_of_pos_left _ (by omega : 0 < n)).ne'⟩) hd

private def terminals4480 : Finset ℕ := ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem incidence_nonsolvable_4480 : gWith (fun G => ¬ Group.IsSolvable G) 4480 ≤ 0 :=
  incidence_row (p := 5) (q := 7) (a := 896) (b := 640) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) terminals4480 (by decide +kernel) 8 (by decide +kernel)
    (by decide +kernel)

private def terminals7080 : Finset ℕ := [60, 120].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem incidence_nonsolvable_7080 : gWith (fun G => ¬ Group.IsSolvable G) 7080 ≤ 1560 :=
  incidence_row (p := 3) (q := 5) (a := 2360) (b := 1416) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) terminals7080 (by decide +kernel) 8 (by decide +kernel)
    (by decide +kernel)

private def terminals7392 : Finset ℕ := [168, 336].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem incidence_nonsolvable_7392 : gWith (fun G => ¬ Group.IsSolvable G) 7392 ≤ 2632499724288 :=
  incidence_row (p := 3) (q := 11) (a := 2464) (b := 672) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) terminals7392 (by decide +kernel) 8 (by decide +kernel)
    (by decide +kernel)

private def terminals7980 : Finset ℕ := [60].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem incidence_nonsolvable_7980 : gWith (fun G => ¬ Group.IsSolvable G) 7980 ≤ 93600 :=
  incidence_row (p := 3) (q := 5) (a := 2660) (b := 1596) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) terminals7980 (by decide +kernel) 8 (by decide +kernel)
    (by decide +kernel)

def incidenceCharge : ℕ → ℕ
  | 7080 => 1560
  | 7392 => 2632499724288
  | 7980 => 93600
  | _ => 0

theorem nonsolvable_le_incidenceCharge {n : ℕ} (hn : n ∈ incidenceOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ incidenceCharge n := by
  simp only [incidenceOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact incidence_nonsolvable_4480
  · exact incidence_nonsolvable_7080
  · exact incidence_nonsolvable_7392
  · exact incidence_nonsolvable_7980

theorem sum_nonsolvable_incidenceOrders :
    ∑ n ∈ incidenceOrders, gWith (fun G => ¬ Group.IsSolvable G) n ≤ 2632499819448 :=
  (Finset.sum_le_sum fun _ hn => nonsolvable_le_incidenceCharge hn).trans_eq (by decide +kernel)

end Erdos1160.SeedThirteen
