module

public import Erdos1160.MultipleMoments
public import Erdos1160.Order25200Five
public import Erdos1160.SevenNormalizers
import all Erdos1160.SimpleCharacterTest

/-!
# Exclusion of simple groups of order 25200

The odd complements of orders five and fifteen give a conjugacy class
of prime power size. The degree equations rule out a complement of
order three. In the self-centralizing case the involution moments fail.
-/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows Erdos1160.SeedThirteen

namespace Erdos1160.SeedFifteen

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem odd_options_25200 : ∀ r ∈ socleFactoredDivisors 3600,
    primeSylowIncidenceConditions 10 25200 7 r → ∀ t ∈ (6 : ℕ).divisors, 1 < t →
    7 * t ∣ 25200 / r → ¬ 2 ∣ 25200 / r / (7 * t) →
    let c := 25200 / r / (7 * t)
    (c = 1 ∧ 25200 / r = 14) ∨ ((c = 5 ∨ c = 15) ∧ 25200 / r = 210) ∨ c = 3 := by
  decide +kernel

private theorem not_three : ∀ r ∈ socleFactoredDivisors 3600,
    primeSylowIncidenceConditions 3 25200 7 r → ∀ t ∈ socleFactoredDivisors 6,
    25200 / r / (7 * t) = 3 → ¬ characterChoice 25200 7 r t 1 0 := by decide +kernel

private theorem moments_25200 : multipleMoments 25200 7 2 3 = false := by decide +kernel

private theorem seven_25200 {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 25200) (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G) :
    Nat.card P = 7 ∧ Nat.card (centralizer (P : Set G)) = 7 ∧
      Nat.card (normalizer (P : Set G)) = 7 * 2 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨hP, r, hr, hcond, t, ht, hgt, hd, ho, hC, hN⟩ :=
    seven_normalizer_odd_complement (a := 3600) hG hns (by decide) rfl (by decide) P
  rcases odd_options_25200 r hr hcond t ht hgt hd ho with ⟨hc, hn⟩ | ⟨hc, hn⟩ | hc
  · exact ⟨hP, by rw [hC, hc], hN.trans hn⟩
  · exact (Order25200.five_centralizer hG hns P hP (by omega) (hN.trans hn)).elim
  obtain ⟨_, a, ha, hcond', b, hb, hreal, he⟩ :=
    actual_choice (a := 3600) (by decide) (by decide) rfl (by decide) hG hns P (few_one G)
  have heq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans hC)
  exact (not_three a ha hcond' b hb (heq.trans hc) (realized_choice hreal)).elim

theorem simple_25200_eq_zero : gWith (fun G => IsSimpleGroup G) 25200 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have rows := moment_rows_of_normalizer (p := 7) (t := 2) hG hns (by decide) (by decide)
    (seven_25200 hG hns) (fun _ => true) (by intros; rfl)
  have h := rows.multiple (k := 3) (by decide) rfl (by decide) (degree_sum hG)
    degree_one (degree_mem hG (by decide) hns)
  exact Bool.false_ne_true (moments_25200.symm.trans h)

end Erdos1160.SeedFifteen
