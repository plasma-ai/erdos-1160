module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.Order1040Solvable
import all Erdos1160.Order1560

/-!
# Proper simple divisors of order 3120
-/

@[expose] public section

open Finset Subgroup Equiv

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisor_cases : ∀ m ∈ (3120 : ℕ).divisors,
    m ∣ 2400 ∨ m = 1040 ∨ m = 1560 ∨ m = 3120 ∨ m.primeFactors.card ≤ 2 ∨
    ∃ p ∈ m.primeFactors, ∀ d ∈ (m / p ^ m.factorization p).divisors, d ≡ 1 [MOD p] →
      d = 1 ∨ (d ≤ 12 ∧ ¬ m ∣ d.factorial) ∨ (m.factorization p = 1 ∧
        ((m / d).Coprime (p - 1) ∨ (d = p + 1 ∧ ¬ m / d ∣ p * (p - 1)))) := by
  decide +kernel

/-- A nonsolvable simple group of order properly dividing 3120 has order sixty. -/
theorem card_sixty_of_simple_proper_dvd_3120 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 3120) (hne : Nat.card G ≠ 3120) : Nat.card G = 60 := by
  rcases divisor_cases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with
    h | h1040 | h1560 | h | htwo | ⟨p, hp, hcert⟩
  · exact card_eq_sixty_of_simple_dvd_2400 G hns h
  · exact (hns (order1040_isSolvable h1040)).elim
  · apply False.elim
    apply false_of_order1560_radical_free G h1560
    intro N hn hs
    let : N.Normal := hn
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right ?_
    intro ht
    let : Group.IsSolvable (⊤ : Subgroup G) := ht ▸ hs
    exact hns (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := G)).toMonoidHom)
      (Subgroup.topEquiv (G := G)).surjective)
  · exact (hne h).elim
  · exact (hns (isSolvable_of_primeFactors_card_le_two G htwo)).elim
  · obtain ⟨d, hd, hm, hgt, hfac, hprime⟩ := exists_simple_sylow_count hns rfl hp
    rcases hcert d hd hm with h | ⟨_, h⟩ | ⟨he, hc | ⟨hs, hdiv⟩⟩
    · omega
    · exact (h hfac).elim
    · exact ((hprime he).1 hc).elim
    · exact (hdiv ((hprime he).2 hs)).elim

end Erdos1160
