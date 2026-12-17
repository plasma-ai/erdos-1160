module

public import Erdos1160.ComplementTest
public import Erdos1160.EvenSeven
import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# Remaining Sylow seven-normalizers after the involution tests

The even complements are ruled out by traces when the automizer has
order two or three, and by the class product when it has order six.
-/

@[expose] public section

open Finset Subgroup Erdos1160.SeedThirteen

namespace Erdos1160.CharacterRows

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private theorem test_16800 : complementTest 16800 7 8 = false := by decide +kernel

private theorem test_25200 : complementTest 25200 7 12 = false := by decide +kernel

private theorem test_30240_twenty : complementTest 30240 7 20 = false := by decide +kernel

private theorem test_30240_six : complementTest 30240 7 6 = false := by decide +kernel

private theorem full_seven : ∀ n ∈ ({16800, 25200, 30240} : Finset ℕ),
    ∀ r ∈ socleFactoredDivisors (n / 7), primeSylowIncidenceConditions 10 n 7 r →
      42 ∣ n / r → 2 ∣ n / r / 42 → complementTest n 7 (n / r / 42) = false := by
  have h : ∀ n ∈ ({16800, 25200, 30240} : Finset ℕ),
      ∀ r ∈ socleFactoredDivisors (n / 7), primeSylowIncidenceConditions 10 n 7 r →
        42 ∣ n / r → 2 ∣ n / r / 42 →
        (n = 16800 ∧ r = 50) ∨ (n = 25200 ∧ r = 50) ∨
        (n = 30240 ∧ r = 36) ∨ (n = 30240 ∧ r = 120) := by
    decide +kernel
  intro n hn r hr hi hd he
  rcases h n hn r hr hi hd he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact test_16800
  · exact test_25200
  · exact test_30240_twenty
  · exact test_30240_six

theorem seven_normalizer_odd_complement {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {n a : ℕ} (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G)
    (hn : n ∈ ({16800, 25200, 30240} : Finset ℕ)) (he : n = 7 * a) (ha : ¬ 7 ∣ a)
    (P : Sylow 7 G) :
    Nat.card P = 7 ∧ ∃ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 10 n 7 r ∧
    ∃ t ∈ (6 : ℕ).divisors, 1 < t ∧ 7 * t ∣ n / r ∧ ¬ 2 ∣ n / r / (7 * t) ∧
      Nat.card (centralizer (P : Set G)) = 7 * (n / r / (7 * t)) ∧
      Nat.card (normalizer (P : Set G)) = n / r := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h₂ : 2 ∣ n ∧ 2 < n := by
    simp only [mem_insert, mem_singleton] at hn
    omega
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions 10 h₂.2 hG he ha hns P
  obtain ⟨t, c, ht, hdiv, hsize, hC, _⟩ := prime_character_constraints hns P hP
  let r := Nat.card (Sylow 7 G)
  have hprod : n / r = c * (7 * t) := by rw [← hN, hsize]; ac_rfl
  have hd : 7 * t ∣ n / r := hprod ▸ dvd_mul_left _ _
  have hc : n / r / (7 * t) = c := by
    rw [hprod, Nat.mul_div_cancel _ (Nat.mul_pos (by decide) (by omega))]
  rw [← socleFactoredDivisors_eq] at hr
  refine ⟨hP, r, hr, hcond, t, Nat.mem_divisors.mpr ⟨hdiv, by decide⟩, ht, hd,
    ?_, by rw [hc, hC], hN⟩
  rw [hc]
  intro hev
  by_cases ht' : t = 6
  · subst t
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have heven : 2 ∣ Nat.card G := hG ▸ h₂.1
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 heven
    have htest := test_of_full_normalizer (by decide) heven hns y P hy
      (fun _ h => (h (hC ▸ dvd_mul_of_dvd_right hev 7)).elim) hP hC hsize (by omega)
    have heq : n / 7 = a := by rw [he, Nat.mul_div_cancel_left _ (by decide)]
    have hfalse := full_seven n hn r (heq ▸ hr) hcond hd (hc ▸ hev)
    rw [show n / r / 42 = c from hc] at hfalse
    rw [hG] at htest
    exact Bool.false_ne_true (hfalse.symm.trans htest)
  have ht'' : t ∈ ({2, 3} : Finset ℕ) := by
    have h : ∀ t ∈ (6 : ℕ).divisors, 1 < t → t ≠ 6 → t ∈ ({2, 3} : Finset ℕ) := by decide
    exact h t (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) ht ht'
  exact even_seven_false hG hns hn P hP hC hsize hev ht''

end Erdos1160.CharacterRows
