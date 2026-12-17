module

public import Erdos1160.SeedThirteenSimpleAutCatalogue
import Mathlib.Data.Finset.NatDivisors
import Erdos1160.Order1620RadicalFree
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.OrderThreeHundredEightySylow
import Erdos1160.OrderSevenHundredSixtySylow

@[expose] public section

open Finset Subgroup

namespace Erdos1160.SeedThirteen

def primeSocleRows : Finset ℕ := [4284, 4368, 4560, 4704, 4860, 5280, 5508, 5544, 6120, 6552, 6732, 6960, 7260, 7344, 7728, 7956].toFinset

open scoped Pointwise in
def socleFactoredDivisors (n : ℕ) : Finset ℕ :=
  if n = 0 then ∅ else (n.primeFactorsList.map Nat.divisors).prod

theorem socleFactoredDivisors_eq (n : ℕ) : socleFactoredDivisors n = n.divisors := by
  by_cases hn : n = 0
  · simp [socleFactoredDivisors, hn]
  · rw [socleFactoredDivisors, ite_eq_right hn, ← List.nat_divisors_prod, Nat.prod_primeFactorsList hn]

abbrev failedSylowTest (m p v : ℕ) :=
  ∀ r ∈ socleFactoredDivisors (m / p ^ v), ¬ (1 < r ∧ r ≡ 1 [MOD p] ∧
    (32 < r ∨ m ∣ r.factorial) ∧ (v = 1 → ¬ (m / r).Coprime (p - 1) ∧
      (r = p + 1 → m / r ∣ p * (p - 1))))

def obstructionPrime : ℕ → ℕ
  | 42 | 78 | 90 | 102 | 110 | 114 | 126 | 154 | 170 | 174 | 190 | 234 | 238 | 270 | 290 | 294 | 306 | 322 | 330 | 374 | 442 | 462 | 510 | 546 | 570 | 714 | 810 | 870 | 918 | 966 | 1122 | 1210 | 1326 | 1386 | 1530 | 1638 | 2142 | 2430 | 2754 | 3366 | 3630 | 3978 => 2
  | 165 | 231 | 255 | 273 | 285 | 357 | 435 | 483 | 561 | 663 | 693 | 1071 | 1815 | 1989 | 4860 => 3
  | 180 | 340 | 380 | 540 | 580 | 680 | 765 | 1140 | 1740 => 5
  | 84 | 252 | 476 | 588 | 644 | 672 | 819 | 1176 | 1428 | 2352 | 4704 => 7
  | 220 | 308 | 440 | 616 | 880 | 924 | 1683 | 1760 | 1848 | 2420 | 2640 | 2772 | 5280 | 5544 | 7260 => 11
  | 156 | 312 | 468 | 624 | 884 | 936 | 2652 | 3276 | 4368 | 6552 | 7956 => 13
  | 204 | 408 | 748 | 816 | 1020 | 1836 | 2040 | 2244 | 3060 | 3672 | 4284 | 5508 | 6120 | 6732 | 7344 => 17
  | 228 | 456 | 912 | 1520 | 4560 => 19
  | 1288 | 1932 | 2576 | 3864 | 7728 => 23
  | 348 | 696 | 1160 | 1392 | 2320 | 6960 => 29
  | _ => 2

abbrev admissible (m : ℕ) :=
  m ∈ simpleSocleOrders ∨ m ∣ 2400 ∨ m = 760 ∨ m = 1620 ∨ m.primeFactors.card ≤ 2 ∨
    (∃ a ∈ cumulativeTwelveSimpleDivisorOrders, m ∣ a) ∨
    (obstructionPrime m ∈ m.primeFactors ∧
      failedSylowTest m (obstructionPrime m) (m.primeFactorsList.count (obstructionPrime m)))

theorem admissible_sound (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (hn : ¬ Group.IsSolvable H) (hh : admissible (Nat.card H)) :
    Nat.card H ∈ simpleSocleOrders := by
  have hs := sylowNecessary_of_simple H hn
  rcases hh with h | h | h | h | h | ⟨a, ha, h⟩ | ⟨hp, h⟩
  · exact h
  · rw [card_eq_sixty_of_simple_dvd_2400 H hn h]
    decide
  · obtain ⟨K, hK, hc⟩ := order760_has_normal_nineteen order380_has_normal_nineteen h
    let : K.Normal := hK
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht
    · rw [hb, card_bot] at hc
      contradiction
    · rw [ht, card_top, h] at hc
      contradiction
  · apply (not_order1620_radical_free h ?_).elim
    intro N hN hsolv
    let : N.Normal := hN
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right fun ht => ?_
    let : Group.IsSolvable (⊤ : Subgroup H) := ht ▸ hsolv
    exact hn (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := H)).toMonoidHom)
      (Subgroup.topEquiv (G := H)).surjective)
  · exact ((not_lt_of_ge h) hs.1).elim
  · exact (hs.2.1 a ha h).elim
  · obtain ⟨r, hr, hc⟩ := hs.2.2 _ hp
    apply (h r ?_ ?_).elim
    · simpa only [socleFactoredDivisors_eq, Nat.primeFactorsList_count_eq] using hr
    · simpa only [Nat.primeFactorsList_count_eq] using hc

abbrev primeSocleDivisorCertificate (n : ℕ) := ∀ m ∈ socleFactoredDivisors n, admissible m

theorem simple_card_mem_of_primeSocleDivisorCertificate {n : ℕ} (hnz : n ≠ 0)
    (hcert : primeSocleDivisorCertificate n) (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (hns : ¬ Group.IsSolvable H) (hd : Nat.card H ∣ n) : Nat.card H ∈ simpleSocleOrders := by
  apply admissible_sound H hns (hcert _ ?_)
  rw [socleFactoredDivisors_eq]
  exact Nat.mem_divisors.mpr ⟨hd, hnz⟩

end Erdos1160.SeedThirteen
