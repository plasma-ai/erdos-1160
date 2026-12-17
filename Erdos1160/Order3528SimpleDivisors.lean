module

public import Erdos1160.SmallProperPrimeSquareSylow
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.GroupTheory.Solvable
import Erdos1160.FiniteOddNonsolvableCounts
import all Erdos1160.Order2016RadicalQuotient

/-!
# Nonabelian simple divisor orders of 3528
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 8192 in
private theorem order3528_divisors : ∀ n ∈ (3528 : ℕ).divisors,
    n ∣ 504 ∨ n.primeFactors.card ≤ 2 ∨ ∃ m ∈ (72 : ℕ).divisors, 1 < m ∧ n = 49 * m := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem order3528_square_test : ∀ m ∈ (72 : ℕ).divisors,
    ¬ 7 ∣ m ∧ ¬ 49 * m ∣ Nat.factorial 13 ∧ 49 * m < 392 * 14 ∧
    ∀ d ∈ m.divisors, d ≡ 1 [MOD 49] → d = 1 := by decide +kernel

/-- A nonsolvable simple group of order dividing 3528 has order 168 or 504. -/
theorem card_cases_of_simple_dvd_3528 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 3528) : Nat.card G = 168 ∨ Nat.card G = 504 := by
  rcases order3528_divisors _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | ⟨m, hm, hm1, he⟩
  · have hrad (K : Subgroup G) (hK : K.Normal) (hk : Group.IsSolvable K) : K = ⊥ := by
      let : K.Normal := hK
      refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal K).resolve_right ?_
      intro he
      let : Group.IsSolvable (⊤ : Subgroup G) := he ▸ hk
      exact hns (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := G)).toMonoidHom)
        (Subgroup.topEquiv (G := G)).surjective)
    rcases order2016_terminal_order_of_radical_free (h.trans (by decide : 504 ∣ 2016)) hns hrad
      with h₁ | h₂ | h₃ | h₄
    · exact Or.inl h₁
    · exact ((by decide : ¬ 336 ∣ 504) (h₂ ▸ h)).elim
    · exact Or.inr h₃
    · exact ((by decide : ¬ 1008 ∣ 504) (h₄ ▸ h)).elim
  · exact (hns (isSolvable_of_primeFactors_card_le_two G h)).elim
  · let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    obtain ⟨hp, hf, hb, ht⟩ := order3528_square_test m hm
    exact (not_isSimpleGroup_of_small_proper_prime_square_sylow (p := 7) (k := 13)
      he hp hm1 hf hb ht inferInstance).elim

end Erdos1160
