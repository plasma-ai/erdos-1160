module

public import Erdos1160.RepeatedPrimeCycleNormalizer
public import Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import all Erdos1160.Order1680NonsolvableCount
import Erdos1160.Order1040Solvable
import Erdos1160.Order2080Solvable
import Erdos1160.Order3080NormalPrimes
import Erdos1160.Order2808Solvable
import Erdos1160.Order1232Count
import Erdos1160.Order1260SimpleDivisors

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def repeatedCycleOrders : Finset ℕ := [4160, 5200, 6160, 6440, 7020, 7140, 7280, 7812].toFinset

private abbrev properSieve (m : ℕ) :=
  m ∣ 1260 ∨ m = 1040 ∨ m = 2080 ∨ m = 1232 ∨ m = 3080 ∨ m ∣ 2808 ∨ impossibleProper m

private theorem properSieve_sixty (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : properSieve (Nat.card H)) : Nat.card H = 60 := by
  rcases hm with h | h | h | h | h | h | h
  · exact card_eq_sixty_of_simple_dvd_1260 hns h
  · exact (hns (order1040_isSolvable h)).elim
  · exact (hns (order2080_isSolvable H h)).elim
  · exact (false_of_proper_normal_size (order1232_has_normal_eleven H h) (by decide) (by rw [h]; decide)).elim
  · rcases order3080_normal_seven_or_eleven_or_five H h with hp | hp | hp
    all_goals exact (false_of_proper_normal_size hp (by decide) (by rw [h]; decide)).elim
  · exact (hns (isSolvable_of_card_dvd_order2808 H h)).elim
  · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim

private theorem repeatedCycle_row {n p q M : ℕ} (hn : 2 < n) (hp : p.Prime)
    (he : n = p * q) (hpq : ¬ p ∣ q)
    (ht : ∀ r ∈ socleFactoredDivisors q, 1 < r → r ≡ 1 [MOD p] →
      ¬ (n / r).Coprime (p - 1) → (r = p + 1 → n / r ∣ p * (p - 1)) →
      let k := (r - 1) / p
      1 < k ∧ r = k * p + 1 ∧ ¬ (n / r) * 2 ∣ p ^ k * k.factorial * (p - 1))
    (hproper : ∀ m ∈ socleFactoredDivisors n, m ≠ n → properSieve m)
    (hsq : ¬ 60 * 60 ∣ n) (D : Finset ℕ)
    (hterm : ∀ d ∈ socleFactoredDivisors (n.gcd 120), 60 ∣ d → d ∈ D)
    (hsixty : ∀ d ∈ D, d = 60) (fuel : ℕ) (hu : ∀ d ∈ D, n ≤ 2 ^ fuel * d)
    (hc : ∑ d ∈ D, 1 * refinedRadicalChiefLiftMultiplier d fuel n = M) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ M := by
  have hclass (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (h : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H ∈ ({60} : Finset ℕ) := by
    let : IsSimpleGroup H := hi
    by_cases hH : Nat.card H = n
    · exact (false_of_repeated_sylow_normalizer_test hp hn he hpq
        (socleFactoredDivisors_eq q ▸ ht) H hH h).elim
    · apply mem_singleton.mpr
      exact properSieve_sixty H h (hproper _ (socleFactoredDivisors_eq n ▸
        Nat.mem_divisors.mpr ⟨hd, by omega⟩) hH)
  apply (nonsolvable_le_sum_of_radical_quotient_cost (by omega : 0 < n) D (fun _ => 1) ?_ ?_ hu).trans_eq hc
  · intro G hG hns
    have haut (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hs : Nat.card H ∈ ({60} : Finset ℕ)) :
        Nat.card (MulAut H) ∣ 120 := by
      let : IsSimpleGroup H := hi
      have h60 := Finset.mem_singleton.mp hs
      have hh := simpleAutMultiple_dvd_bound H (show Nat.card H ∈ simpleSocleOrders by rw [h60]; decide)
      rwa [h60] at hh
    have hpair : ∀ a ∈ ({60} : Finset ℕ), ∀ b ∈ ({60} : Finset ℕ), ¬ a * b ∣ n := by simpa using hsq
    obtain ⟨s, hs, hd, ha⟩ := exists_single_simple_radical_quotient_bounds (A := fun _ => 120)
      hclass haut hpair G hG hns
    obtain rfl := Finset.mem_singleton.mp hs
    have hdiv : Nat.card (G ⧸ solvableRadical G) ∣ n := hG ▸ (solvableRadical G).card_quotient_dvd_card
    exact hterm _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd hdiv ha, (Nat.gcd_pos_of_pos_right n (by decide : 0 < 120)).ne'⟩) hd
  · intro d hd
    rw [hsixty d hd]
    exact gWith_order_sixty_radical_free_le_one

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem repeatedCycle_nonsolvable_4160 : gWith (fun G => ¬ Group.IsSolvable G) 4160 ≤ 0 :=
  repeatedCycle_row (p := 13) (q := 320) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) ∅
    (by decide +kernel) (by decide) 7 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem repeatedCycle_nonsolvable_5200 : gWith (fun G => ¬ Group.IsSolvable G) 5200 ≤ 0 :=
  repeatedCycle_row (p := 13) (q := 400) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) ∅
    (by decide +kernel) (by decide) 7 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem repeatedCycle_nonsolvable_6160 : gWith (fun G => ¬ Group.IsSolvable G) 6160 ≤ 0 :=
  repeatedCycle_row (p := 7) (q := 880) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) ∅
    (by decide +kernel) (by decide) 7 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem repeatedCycle_nonsolvable_6440 : gWith (fun G => ¬ Group.IsSolvable G) 6440 ≤ 0 :=
  repeatedCycle_row (p := 23) (q := 280) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) ∅
    (by decide +kernel) (by decide) 7 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem repeatedCycle_nonsolvable_7020 : gWith (fun G => ¬ Group.IsSolvable G) 7020 ≤ 1723680 :=
  repeatedCycle_row (p := 13) (q := 540) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) {60}
    (by decide +kernel) (by decide) 7 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem repeatedCycle_nonsolvable_7140 : gWith (fun G => ¬ Group.IsSolvable G) 7140 ≤ 86400 :=
  repeatedCycle_row (p := 17) (q := 420) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) {60}
    (by decide +kernel) (by decide) 7 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem repeatedCycle_nonsolvable_7280 : gWith (fun G => ¬ Group.IsSolvable G) 7280 ≤ 0 :=
  repeatedCycle_row (p := 13) (q := 560) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) ∅
    (by decide +kernel) (by decide) 7 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem repeatedCycle_nonsolvable_7812 : gWith (fun G => ¬ Group.IsSolvable G) 7812 ≤ 0 :=
  repeatedCycle_row (p := 31) (q := 252) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) ∅
    (by decide +kernel) (by decide) 7 (by decide) (by decide +kernel)

def repeatedCycleCharge : ℕ → ℕ
  | 7020 => 1723680
  | 7140 => 86400
  | _ => 0

theorem nonsolvable_le_repeatedCycleCharge {n : ℕ} (hn : n ∈ repeatedCycleOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ repeatedCycleCharge n := by
  simp only [repeatedCycleOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact repeatedCycle_nonsolvable_4160
  · exact repeatedCycle_nonsolvable_5200
  · exact repeatedCycle_nonsolvable_6160
  · exact repeatedCycle_nonsolvable_6440
  · exact repeatedCycle_nonsolvable_7020
  · exact repeatedCycle_nonsolvable_7140
  · exact repeatedCycle_nonsolvable_7280
  · exact repeatedCycle_nonsolvable_7812

theorem sum_nonsolvable_repeatedCycleOrders :
    ∑ n ∈ repeatedCycleOrders, gWith (fun G => ¬ Group.IsSolvable G) n ≤ 1810080 :=
  (Finset.sum_le_sum fun _ hn => nonsolvable_le_repeatedCycleCharge hn).trans_eq (by decide +kernel)

end Erdos1160.SeedThirteen
