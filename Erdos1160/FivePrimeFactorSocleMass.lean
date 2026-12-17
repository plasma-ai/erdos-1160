module

public import Erdos1160.FivePrimeFactorSimpleCensus
public import Erdos1160.CollectiveSocleBalance
import all Erdos1160.CollectiveSocleBalance
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.Order3600Simple
import Erdos1160.Order3960SimpleDivisors
import Erdos1160.Order1260SimpleDivisors
import Erdos1160.OrderSevenHundredSixtySylow
import Erdos1160.OrderThreeHundredEightySylow
import Erdos1160.Order1716Count
import Erdos1160.Order3444Solvable
import Erdos1160.SimpleSylowAutomorphismOrder
import all Erdos1160.SimpleSylowDivisorSolvability

/-! # The automorphism groups of nonabelian simple factors of length at most five -/

@[expose] public section

open Finset

namespace Erdos1160

private theorem simple_order_sylow_contradiction {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hn : ¬ Group.IsSolvable G) {n p : ℕ} (hG : Nat.card G = n) (hp : p ∈ n.primeFactors)
    (h : ∀ d ∈ (n / p ^ n.factorization p).divisors, d ≡ 1 [MOD p] →
      d = 1 ∨ (d ≤ 20 ∧ ¬ n ∣ d.factorial) ∨ (n.factorization p = 1 ∧
        ((n / d).Coprime (p - 1) ∨ (d = p + 1 ∧ ¬ n / d ∣ p * (p - 1))))) : False := by
  obtain ⟨d, hd, hm, hgt, hfac, hprime⟩ := exists_simple_sylow_count hn hG hp
  rcases h d hd hm with h | ⟨_, h⟩ | ⟨he, h | ⟨hs, h⟩⟩
  · omega
  · exact h hfac
  · exact (hprime he).1 h
  · exact h ((hprime he).2 hs)

/-- The four surviving five-factor orders and the alternating group of order sixty. -/
theorem simple_orders_of_factor_length_le_five (S : FiniteGrp.{0}) [IsSimpleGroup S]
    (hn : ¬ Group.IsSolvable S) (hw : (Nat.card S).primeFactorsList.length ≤ 5) :
    Nat.card S ∈ ({60, 168, 612, 660, 1092} : Finset ℕ) := by
  by_cases h4 : (Nat.card S).primeFactorsList.length ≤ 4
  · rw [card_eq_sixty_of_nonsolvable_of_factor_length_le_four S hn h4]
    decide
  have hmem := mem_fiveFactorSimpleCandidates_of_simple S hn (by omega)
  simp only [fiveFactorSimpleCandidates, mem_insert, mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have he := card_cases_of_simple_dvd_3600 S hn (by rw [h]; decide)
    omega
  · rw [h]; decide
  · exact (simple_order_sylow_contradiction hn h (p := 5) (by decide +kernel) (by decide +kernel)).elim
  · have he := card_cases_of_simple_dvd_3960 S hn (by rw [h]; decide)
    rw [h] at he
    exact (by decide : 264 ∉ ({60, 360, 660, 1320, 3960} : Finset ℕ)) he |>.elim
  · exact (simple_order_sylow_contradiction hn h (p := 5) (by decide +kernel) (by decide +kernel)).elim
  · have he := card_eq_sixty_of_simple_dvd_1260 hn (by rw [h]; decide)
    omega
  · exact (simple_order_sylow_contradiction hn h (p := 7) (by decide +kernel) (by decide +kernel)).elim
  · rw [h]; decide
  · rw [h]; decide
  · exact (false_of_proper_normal_size (order760_has_normal_nineteen order380_has_normal_nineteen h)
      (by decide) (by rw [h]; decide)).elim
  · rw [h]; decide
  · exact (simple_order_sylow_contradiction hn h (p := 5) (by decide +kernel) (by decide +kernel)).elim
  · exact (simple_order_sylow_contradiction hn h (p := 11) (by decide +kernel) (by decide +kernel)).elim
  · exact (false_of_proper_normal_size (order1716_normal_thirteen S h) (by decide) (by rw [h]; decide)).elim
  · exact (simple_order_sylow_contradiction hn h (p := 5) (by decide +kernel) (by decide +kernel)).elim
  · exact (hn (isSolvable_of_card_dvd_order3444 S (h ▸ dvd_rfl))).elim

private theorem small_factor_aut_bound (S : FiniteGrp.{0}) [IsSimpleGroup S] {n A : ℕ}
    (hn : ¬ IsMulCommutative S) (hs : Nat.card S = n) (hA : Nat.card (MulAut S) ∣ A) (hval : 0 < A)
    (hc : A ≤ n ^ 2) (hb : 2 * ordProj[2] A ≤ oddPart n ^ 2) :
    Nat.card (OuterAutomorphismGroup S) ≤ (Nat.card S) ^ 2 ∧
      2 * ordProj[2] (Nat.card S) * ordProj[2] (Nat.card (OuterAutomorphismGroup S)) ≤ oddPart (Nat.card S) ^ 2 := by
  have hcenter := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S)).resolve_right
    (fun ht => hn (Subgroup.center_eq_top_iff.mp ht))
  have he := card_mulAut_eq_card_outer_mul_card hcenter
  have h1 : Nat.card (OuterAutomorphismGroup S) ≤ Nat.card (MulAut S) := he ▸ Nat.le_mul_of_pos_right _ Nat.card_pos
  have h2 := Nat.le_of_dvd (Nat.two_pow_pos _) (Nat.ordProj_dvd_ordProj_of_dvd hval.ne' hA 2)
  rw [he, Nat.ordProj_mul 2 Nat.card_pos.ne' Nat.card_pos.ne'] at h2
  refine ⟨h1.trans ((Nat.le_of_dvd hval hA).trans (hs ▸ hc)), ?_⟩
  calc
    _ = 2 * (ordProj[2] (Nat.card (OuterAutomorphismGroup S)) * ordProj[2] (Nat.card S)) := by ring
    _ ≤ 2 * ordProj[2] A := Nat.mul_le_mul_left _ h2
    _ ≤ _ := hs ▸ hb

/-- Both outer-group estimates hold for every nonabelian simple factor of length at most five. -/
theorem simple_factor_bounds_of_factor_length_le_five (S : FiniteGrp.{0}) [IsSimpleGroup S]
    (hn : ¬ IsMulCommutative S) (hw : (Nat.card S).primeFactorsList.length ≤ 5) :
    Nat.card (OuterAutomorphismGroup S) ≤ (Nat.card S) ^ 2 ∧
      2 * ordProj[2] (Nat.card S) * ordProj[2] (Nat.card (OuterAutomorphismGroup S)) ≤ oddPart (Nat.card S) ^ 2 := by
  have hs : ¬ Group.IsSolvable S := fun h => hn ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  have hh := simple_orders_of_factor_length_le_five S hs hw
  simp only [mem_insert, mem_singleton] at hh
  rcases hh with h | h | h | h | h
  · have hA := card_mulAut_dvd_of_prime_successor_test (p := 5) (k := 12) (by decide) h
      (by decide) (by decide) (by decide +kernel)
    exact small_factor_aut_bound S hn h hA (by decide) (by decide) (by decide +kernel)
  · have hA := card_mulAut_dvd_of_prime_successor_test (p := 7) (k := 24) (by decide) h
      (by decide) (by decide) (by decide +kernel)
    exact small_factor_aut_bound S hn h hA (by decide) (by decide) (by decide +kernel)
  · have hA := card_mulAut_dvd_of_prime_successor_test (p := 17) (k := 36) (by decide) h
      (by decide) (by decide) (by decide +kernel)
    exact small_factor_aut_bound S hn h hA (by decide) (by decide) (by decide +kernel)
  · have hA := card_mulAut_dvd_of_prime_successor_test (p := 11) (k := 60) (by decide) h
      (by decide) (by decide) (by decide +kernel)
    exact small_factor_aut_bound S hn h hA (by decide) (by decide) (by decide +kernel)
  · have hA := card_mulAut_dvd_of_prime_successor_test (p := 13) (k := 84) (by decide) h
      (by decide) (by decide) (by decide +kernel)
    exact small_factor_aut_bound S hn h hA (by decide) (by decide) (by decide +kernel)

end Erdos1160
