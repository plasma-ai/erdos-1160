module

public import Erdos1160.FiniteOddNonsolvableCounts
public import Erdos1160.PrimeCofactor

import all Erdos1160.CumulativeTenPrimeTransfer
import Erdos1160.FifteenThirtySolvable
import Mathlib.NumberTheory.Divisors

/-!
# Proper divisors of order 1560

A proper divisor without a factor sixty gives a solvable group. The only
nontrivial Sylow thirteen action in this range occurs at order 520 and
has a self-normalizing Sylow subgroup.
-/

@[expose] public section

namespace Erdos1160

private theorem solvable_of_dvd_120_of_not_sixty_dvd {G : Type} [Group G] [Finite G]
    (hG : Nat.card G ∣ 120) (h60 : ¬ 60 ∣ Nat.card G) : Group.IsSolvable G := by
  have hcases : ∀ n ∈ (120 : ℕ).divisors, ¬ 60 ∣ n →
      n.primeFactors.card ≤ 2 ∨ n = 15 ∨ n = 30 := by decide +kernel
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hG, by decide⟩) h60 with h | h
  · exact isSolvable_of_primeFactors_card_le_two (FiniteGrp.of G) h
  · exact isSolvable_of_card_fifteen_or_thirty h

private theorem solvable_of_proper_dvd_1560_of_not_sixty_dvd {G : Type} [Group G] [Finite G]
    (hG : Nat.card G ∣ 1560) (hlt : Nat.card G < 1560)
    (h60 : ¬ 60 ∣ Nat.card G) : Group.IsSolvable G := by
  by_cases h13 : 13 ∣ Nat.card G
  · obtain ⟨m, horder⟩ := h13
    have hm : m ∣ 120 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 13)
      rw [← horder]
      exact hG
    have hmpos : 0 < m := by
      have hpos : 0 < Nat.card G := Nat.card_pos
      rw [horder] at hpos
      omega
    have hmlt : m < 120 := by rw [horder] at hlt; omega
    have h60m : ¬ 60 ∣ m := fun h => h60 (horder.symm ▸ dvd_mul_of_dvd_right h 13)
    have hcases : ∀ d ∈ (120 : ℕ).divisors, d ≡ 1 [MOD 13] → d = 1 ∨ d = 40 := by
      decide +kernel
    have hmcase : ∀ n ∈ (120 : ℕ).divisors, 40 ∣ n → n < 120 → n = 40 := by
      decide +kernel
    have hctrl (d : Fin (m + 1)) (hd : d.val ∣ m) (hcong : d.val ≡ 1 [MOD 13]) :
        d.val = 1 ∨ (13 * (m / d.val)).Coprime (13 - 1) := by
      rcases hcases _ (Nat.mem_divisors.mpr ⟨hd.trans hm, by decide⟩) hcong with h | h
      · exact Or.inl h
      · have h40 : m = 40 := hmcase _ (Nat.mem_divisors.mpr ⟨hm, by decide⟩) (h ▸ hd) hmlt
        exact Or.inr (by rw [h, h40]; decide)
    have hcop : Nat.Coprime 13 m := (by decide : Nat.Coprime 13 120).coprime_dvd_right hm
    rcases normal_prime_or_normal_complement_of_sylow_count (by decide : Nat.Prime 13)
        hmpos hcop hctrl horder with ⟨N, hN, hcard⟩ | ⟨N, hN, hcard⟩
    · let : N.Normal := hN
      have hidx : N.index = m := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13)
        (by simpa only [horder, hcard] using N.card_mul_index)
      have hqcard : Nat.card (G ⧸ N) = m := N.index_eq_card.symm.trans hidx
      let : Group.IsSolvable N := isSolvable_of_primeFactors_card_le_two (FiniteGrp.of N)
        (hcard.symm ▸ (by decide +kernel : (13 : ℕ).primeFactors.card ≤ 2))
      let : Group.IsSolvable (G ⧸ N) := solvable_of_dvd_120_of_not_sixty_dvd
        (hqcard.symm ▸ hm) (hqcard.symm ▸ h60m)
      exact Group.isSolvable_of_subgroup_quotient N
    · let : N.Normal := hN
      have hidx : N.index = 13 := Nat.eq_of_mul_eq_mul_left hmpos
        (by simpa only [horder, hcard, Nat.mul_comm 13 m] using N.card_mul_index)
      have hqcard : Nat.card (G ⧸ N) = 13 := N.index_eq_card.symm.trans hidx
      let : Group.IsSolvable N := solvable_of_dvd_120_of_not_sixty_dvd
        (hcard.symm ▸ hm) (hcard.symm ▸ h60m)
      let : Group.IsSolvable (G ⧸ N) := isSolvable_of_primeFactors_card_le_two
        (FiniteGrp.of (G ⧸ N)) (hqcard.symm ▸ (by decide +kernel : (13 : ℕ).primeFactors.card ≤ 2))
      exact Group.isSolvable_of_subgroup_quotient N
  · have h120 : Nat.card G ∣ 120 := by
      obtain ⟨a, b, ha, hb, h⟩ := exists_dvd_and_dvd_of_dvd_mul (show Nat.card G ∣ 120 * 13 from hG)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hb with hb | hb
      · rwa [h, hb, mul_one]
      · exact (h13 (by rw [h, hb]; exact dvd_mul_left _ _)).elim
    exact solvable_of_dvd_120_of_not_sixty_dvd h120 h60

/-- A nonsolvable group of order a proper divisor of 1560 has order
60, 120 or 780. -/
theorem card_eq_sixty_or_one_twenty_or_seven_eighty_of_nonsolvable_proper_dvd_1560
    {G : Type} [Group G] [Finite G] (hG : Nat.card G ∣ 1560) (hlt : Nat.card G < 1560)
    (hn : ¬ Group.IsSolvable G) : Nat.card G = 60 ∨ Nat.card G = 120 ∨ Nat.card G = 780 := by
  have h60 : 60 ∣ Nat.card G := by
    by_contra h
    exact hn (solvable_of_proper_dvd_1560_of_not_sixty_dvd hG hlt h)
  have hcases : ∀ n ∈ (1560 : ℕ).divisors, n < 1560 → 60 ∣ n →
      n = 60 ∨ n = 120 ∨ n = 780 := by decide +kernel
  exact hcases _ (Nat.mem_divisors.mpr ⟨hG, by decide⟩) hlt h60

/-- The Sylow thirteen subgroup at order 780 is normal. -/
theorem exists_normal_thirteen_of_card_order780 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 780) : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 13 := by
  apply exists_normal_prime_of_unique_sylow_count (m := 60)
    (by decide : Nat.Prime 13) (by decide) _ hG
  intro n hn hm
  have hcases : ∀ d ∈ (60 : ℕ).divisors, d ≡ 1 [MOD 13] → d = 1 := by decide +kernel
  exact hcases _ (Nat.mem_divisors.mpr ⟨hn, by decide⟩) hm

end Erdos1160

/--
info: 'Erdos1160.card_eq_sixty_or_one_twenty_or_seven_eighty_of_nonsolvable_proper_dvd_1560' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_eq_sixty_or_one_twenty_or_seven_eighty_of_nonsolvable_proper_dvd_1560

/-- info: 'Erdos1160.exists_normal_thirteen_of_card_order780' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_thirteen_of_card_order780
