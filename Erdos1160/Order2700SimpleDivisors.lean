module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.OrderNineHundredSylow
import Erdos1160.Order1260SimpleDivisors
import Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Finset Subgroup

namespace Erdos1160

theorem not_isSimpleGroup_of_card_order2700 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 2700) : ¬ IsSimpleGroup G :=
  not_isSimpleGroup_of_sylow_five_square (m := 108) (k := 9) hG (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem not_isSimpleGroup_of_card_order900 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 900) : ¬ IsSimpleGroup G := by
  intro hs
  let : IsSimpleGroup G := hs
  have absurd (K : Subgroup G) (hn : K.Normal) {d : ℕ} (hd : Nat.card K = d)
      (h1 : d ≠ 1) (h900 : d ≠ 900) : False := by
    let : K.Normal := hn
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht
    · exact h1 (hd.symm.trans (hb ▸ card_bot))
    · exact h900 (hd.symm.trans ((ht ▸ card_top).trans hG))
  rcases order900_normal_five_or_twenty_five hG with ⟨K, hn, hd⟩ | ⟨K, hn, hd⟩ <;>
    exact absurd K hn hd (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisor_cases : ∀ m ∈ (2700 : ℕ).divisors,
    m ∣ 180 ∨ m.primeFactors.card ≤ 2 ∨ m = 900 ∨ m = 2700 ∨
      (5 ∈ m.primeFactors ∧ ∀ d ∈ (m / 5 ^ m.factorization 5).divisors, d ≡ 1 [MOD 5] →
        (d = 1 ∨ (d ≤ 32 ∧ ¬ m ∣ d.factorial) ∨ (m.factorization 5 = 1 ∧
          ((m / d).Coprime 4 ∨ (d = 6 ∧ ¬ m / d ∣ 20))))) := by
  decide +kernel

/-- A nonsolvable simple divisor of 2700 has order sixty. -/
theorem card_eq_sixty_of_simple_dvd_2700 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 2700) : Nat.card G = 60 := by
  rcases divisor_cases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with
    h180 | htwo | h900 | h2700 | ⟨hp, hcert⟩
  · exact card_eq_sixty_of_simple_dvd_1260 hns (h180.trans (by decide))
  · exact (hns (isSolvable_of_primeFactors_card_le_two G htwo)).elim
  · exact (not_isSimpleGroup_of_card_order900 h900 inferInstance).elim
  · exact (not_isSimpleGroup_of_card_order2700 h2700 inferInstance).elim
  · obtain ⟨d, hd, hm, hgt, hfac, hprime⟩ := exists_simple_sylow_count hns rfl hp
    rcases hcert d hd hm with h | ⟨_, h⟩ | ⟨he, hc | ⟨hs, hdiv⟩⟩
    · omega
    · exact (h hfac).elim
    · exact ((hprime he).1 hc).elim
    · exact (hdiv ((hprime he).2 hs)).elim

end Erdos1160
