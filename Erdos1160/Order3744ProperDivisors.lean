module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import all Erdos1160.Order1260SimpleDivisors

/-!
# Proper divisor orders of 3744

The prime thirteen excludes nonsolvable simple groups at every proper
divisor with three distinct prime factors. A nonsolvable group of order
3744 is therefore simple.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Every group of proper divisor order of 3744 is solvable. -/
theorem isSolvable_of_proper_dvd_order3744 (G : FiniteGrp.{0})
    (hd : Nat.card G ∣ 3744) (hlt : Nat.card G < 3744) : Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := Nat.card G) ?_ G rfl
  intro H hH hsimple
  let : IsSimpleGroup H := hsimple
  have hcert : ∀ m ∈ (3744 : ℕ).divisors, m < 3744 → m.primeFactors.card ≤ 2 ∨
      13 ∈ m.primeFactors ∧ m.factorization 13 = 1 ∧
        ∀ d ∈ (m / 13 ^ m.factorization 13).divisors, d ≡ 1 [MOD 13] →
          d = 1 ∨ (m / d).Coprime 12 := by decide +kernel
  rcases hcert _ (Nat.mem_divisors.mpr ⟨hH.trans hd, by decide⟩)
      ((Nat.le_of_dvd Nat.card_pos hH).trans_lt hlt) with htwo | ⟨hp, he, hc⟩
  · exact isSolvable_of_primeFactors_card_le_two H htwo
  by_contra hn
  obtain ⟨d, hdm, hmod, hgt, _, hs⟩ := exists_simple_sylow_count hn rfl hp
  rcases hc d hdm hmod with h | h
  · omega
  · exact (hs he).1 h

/-- A nonsolvable group of order 3744 has no proper nontrivial normal subgroup. -/
theorem isSimpleGroup_of_order3744_nonsolvable (G : FiniteGrp.{0}) (hG : Nat.card G = 3744)
    (hn : ¬ Group.IsSolvable G) : IsSimpleGroup G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  refine ⟨fun N hnormal => ?_⟩
  by_contra! he
  let : N.Normal := hnormal
  have hlt : Nat.card N < Nat.card G := by
    rw [← N.card_mul_index]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (one_lt_index_of_ne_top he.2)
  have hq : Nat.card (G ⧸ N) < Nat.card G := by
    rw [card_eq_card_quotient_mul_card_subgroup N]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (N.one_lt_card_iff_ne_bot.mpr he.1)
  have hdq : Nat.card (G ⧸ N) ∣ Nat.card G := ⟨Nat.card N, card_eq_card_quotient_mul_card_subgroup N⟩
  let : Group.IsSolvable N := isSolvable_of_proper_dvd_order3744 (FiniteGrp.of N)
    (hG ▸ N.card_subgroup_dvd_card) (hG ▸ hlt)
  let : Group.IsSolvable (G ⧸ N) := isSolvable_of_proper_dvd_order3744 (FiniteGrp.of (G ⧸ N))
    (hG ▸ hdq) (hG ▸ hq)
  exact hn (Group.isSolvable_of_subgroup_quotient N)

/-- The normalizer of any Sylow thirteen subgroup of a nonsolvable group of order 3744 has order 26. -/
theorem order3744_sylow_thirteen (G : FiniteGrp.{0}) (hG : Nat.card G = 3744)
    (hn : ¬ Group.IsSolvable G) [Fact (Nat.Prime 13)] (P : Sylow 13 G) :
    Nat.card P = 13 ∧ Nat.card (Sylow 13 G) = 144 ∧ Nat.card (normalizer (P : Set G)) = 26 := by
  let : IsSimpleGroup G := isSimpleGroup_of_order3744_nonsolvable G hG hn
  have hP : Nat.card P = 13 ∧ P.index = 288 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 288) hG (by decide)
  have hdiv : Nat.card (Sylow 13 G) ∣ 288 := hP.2 ▸ P.card_dvd_index
  have hcases : ∀ k ∈ (288 : ℕ).divisors, k ≡ 1 [MOD 13] → k = 1 ∨ k = 144 := by decide +kernel
  have hd := (hcases _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩)
    (card_sylow_modEq_one 13 G)).resolve_left (false_of_unique_prime_sylow hn P hP.1)
  have h := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hd, hG] at h
  exact ⟨hP.1, hd, by omega⟩

end Erdos1160
