module

public import Erdos1160.Order2100SimpleObstruction
public import Erdos1160.SimpleSylowDivisorSolvability

import all Erdos1160.Order1260SimpleDivisors

/-!
# Nonsolvable simple divisors of 2100
-/

@[expose] public section

namespace Erdos1160

/-- The only order of a nonsolvable simple group dividing 2100 is sixty. -/
theorem order2100_simple_divisor_eq_sixty (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hd : Nat.card G ∣ 2100) (hns : ¬ Group.IsSolvable G) : Nat.card G = 60 := by
  have htest : ∀ n ∈ (2100 : ℕ).divisors, n ∣ 1260 ∨ n = 2100 ∨
      n = 1050 ∨ n = 525 ∨ (5 ∈ n.primeFactors ∧
        ∀ j ∈ (n / 5 ^ n.factorization 5).divisors, j ≡ 1 [MOD 5] → j = 1 ∨ (j ≤ 6 ∧ ¬ n ∣ 720)) := by
    decide +kernel
  rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h | ⟨hp, h⟩
  · exact card_eq_sixty_of_simple_dvd_1260 hns h
  · exact (not_isSimpleGroup_of_card_order2100 h inferInstance).elim
  · exact (false_of_exactly_one_factor_two hns (m := 525) h (by decide)).elim
  · obtain ⟨j, hj, hm, _, _, hnorm⟩ := exists_simple_sylow_count hns h (p := 3) (by decide +kernel)
    have hcop : ∀ d ∈ (525 / 3 ^ (525 : ℕ).factorization 3).divisors,
        d ≡ 1 [MOD 3] → (525 / d).Coprime (3 - 1) := by decide +kernel
    exact ((hnorm (by decide +kernel)).1 (hcop j hj hm)).elim
  · obtain ⟨j, hj, hm, hgt, hfac, _⟩ := exists_simple_sylow_count hns rfl hp
    rcases h _ hj hm with h1 | ⟨hle, hnd⟩
    · omega
    · exact (hnd (hfac.trans (Nat.factorial_dvd_factorial hle))).elim

end Erdos1160

/-- info: 'Erdos1160.order2100_simple_divisor_eq_sixty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2100_simple_divisor_eq_sixty
