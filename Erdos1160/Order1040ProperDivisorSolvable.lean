module

public import Erdos1160.FiniteOddNonsolvableCounts

import all Erdos1160.CumulativeTenPrimeTransfer
import Mathlib.NumberTheory.Divisors

/-!
# Solvability at proper divisors of 1040
-/

@[expose] public section

namespace Erdos1160

/-- Groups with order a proper divisor of 1040 are solvable. -/
theorem isSolvable_of_card_proper_dvd_order1040 {G : Type} [Group G] [Finite G]
    (hG : Nat.card G ∣ 1040) (hlt : Nat.card G < 1040) : Group.IsSolvable G := by
  have hcases : ∀ n ∈ (1040 : ℕ).divisors, n < 1040 →
      n.primeFactors.card ≤ 2 ∨ ∃ m ∈ ({10, 20, 40} : Finset ℕ), n = 13 * m := by
    decide +kernel
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hG, by decide⟩) hlt with hsmall | ⟨m, hm, horder⟩
  · exact isSolvable_of_primeFactors_card_le_two (FiniteGrp.of G) hsmall
  have hcert : ∀ m ∈ ({10, 20, 40} : Finset ℕ),
      0 < m ∧ Nat.Coprime 13 m ∧ m.primeFactors.card ≤ 2 ∧
      ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD 13] →
        d.val = 1 ∨ (13 * (m / d.val)).Coprime (13 - 1) := by
    decide +kernel
  obtain ⟨hmpos, hcop, hmp, hctrl⟩ := hcert m hm
  rcases normal_prime_or_normal_complement_of_sylow_count (by decide : Nat.Prime 13)
    hmpos hcop hctrl horder with ⟨N, hN, hcard⟩ | ⟨N, hN, hcard⟩
  · let : N.Normal := hN
    have hindex : N.index = m := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13)
      (by simpa only [horder, hcard] using N.card_mul_index)
    let : Group.IsSolvable N := isSolvable_of_primeFactors_card_le_two (FiniteGrp.of N)
      (hcard.symm ▸ (by decide +kernel : (13 : ℕ).primeFactors.card ≤ 2))
    let : Group.IsSolvable (G ⧸ N) :=
      isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (G ⧸ N))
        ((N.index_eq_card.symm.trans hindex).symm ▸ hmp)
    exact Group.isSolvable_of_subgroup_quotient N
  · let : N.Normal := hN
    have hindex : N.index = 13 := Nat.eq_of_mul_eq_mul_left hmpos
      (by simpa only [horder, hcard, Nat.mul_comm 13 m] using N.card_mul_index)
    let : Group.IsSolvable N :=
      isSolvable_of_primeFactors_card_le_two (FiniteGrp.of N) (hcard.symm ▸ hmp)
    let : Group.IsSolvable (G ⧸ N) :=
      isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (G ⧸ N))
        ((N.index_eq_card.symm.trans hindex).symm ▸
          (by decide +kernel : (13 : ℕ).primeFactors.card ≤ 2))
    exact Group.isSolvable_of_subgroup_quotient N

/-- At order 1040, a proper nontrivial normal subgroup implies solvability. -/
theorem isSolvable_of_card_order1040_of_not_simple {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 1040) (hns : ¬ IsSimpleGroup G) : Group.IsSolvable G := by
  classical
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  have hexists : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    by_contra hn
    exact hns ⟨fun H hH => by
      by_contra hproper
      push Not at hproper
      exact hn ⟨H, hH, hproper.1, hproper.2⟩⟩
  obtain ⟨N, hnormal, hbot, htop⟩ := hexists
  let : N.Normal := hnormal
  have hNlt : Nat.card N < Nat.card G := by
    rw [← N.card_mul_index]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (Subgroup.one_lt_index_of_ne_top htop)
  have hQlt : Nat.card (G ⧸ N) < Nat.card G := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (N.one_lt_card_iff_ne_bot.mpr hbot)
  have hQdvd : Nat.card (G ⧸ N) ∣ Nat.card G :=
    ⟨Nat.card N, Subgroup.card_eq_card_quotient_mul_card_subgroup N⟩
  let : Group.IsSolvable N :=
    isSolvable_of_card_proper_dvd_order1040 (hG ▸ N.card_subgroup_dvd_card) (hG ▸ hNlt)
  let : Group.IsSolvable (G ⧸ N) :=
    isSolvable_of_card_proper_dvd_order1040 (hG ▸ hQdvd) (hG ▸ hQlt)
  exact Group.isSolvable_of_subgroup_quotient N

end Erdos1160

/-- info: 'Erdos1160.isSolvable_of_card_proper_dvd_order1040' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_card_proper_dvd_order1040

/-- info: 'Erdos1160.isSolvable_of_card_order1040_of_not_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_card_order1040_of_not_simple
