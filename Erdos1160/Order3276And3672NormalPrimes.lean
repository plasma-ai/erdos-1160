module

public import Erdos1160.SmallSylowSuccessorImages
import Erdos1160.Order1092SmallQuotient
import all Erdos1160.OrderOneThousandEightHundredThirtySix
import all Erdos1160.OrderTenTwiceOddNormalPrime
import all Erdos1160.SolvableOrderFourHundredEighty

/-!
# Normal prime subgroups at orders 3276 and 3672

The Sylow action kernels have a characteristic subgroup of order three or
give a quotient with a normal subgroup at the acting prime.
-/

public section

namespace Erdos1160

private theorem lift_normal_prime_of_quotient {p k n : ℕ} [Fact p.Prime] {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (K : Subgroup G) [K.Normal] (hK : Nat.card K = k)
    (hc : p.Coprime k) (hd : ∀ d ∈ k.divisors, d ≡ 1 [MOD p] → d = 1)
    (hQ : ∀ Q : FiniteGrp.{0}, Nat.card Q = n / k → HasNormalPrime p Q) : HasNormalPrime p G := by
  obtain ⟨T, hT, hTc⟩ := hQ (FiniteGrp.of (G ⧸ K)) (by
    change Nat.card (G ⧸ K) = _
    rw [← K.index_eq_card, K.index_eq_card_div, hG, hK])
  exact normal_prime_of_quotient_prime K (Fact.out : p.Prime) hK hc
    (fun d h => hd d (Nat.mem_divisors.mpr ⟨h, hK ▸ Nat.card_pos.ne'⟩)) T hT hTc

/-- The possible kernels in the degree-fourteen action have orders 3, 6, 9 or 18. -/
theorem order3276_normal_thirteen_or_three (G : FiniteGrp.{0}) (hG : Nat.card G = 3276) :
    HasNormalPrime 13 G ∨ HasNormalPrime 3 G := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  rcases normal_prime_or_sylow_successor_kernel (p := 13) (m := 252) (a := 234)
      (by decide) (by decide) (by decide +kernel) G hG with h | ⟨K, hn, hd, hp, him⟩
  · exact Or.inl h
  let : K.Normal := hn
  have test : ∀ k ∈ (234 : ℕ).divisors, ¬ 13 ∣ k → 234 / k ∣ 156 →
      k = 3 ∨ k = 6 ∨ k = 9 ∨ k = 18 := by decide +kernel
  rcases test _ hd hp him with h | h | h | h
  · exact Or.inr ⟨K, hn, h⟩
  · exact Or.inl (lift_normal_prime_of_quotient hG K h (by decide) (by decide +kernel) order546_has_normal_thirteen)
  · exact Or.inl (lift_normal_prime_of_quotient hG K h (by decide) (by decide +kernel) order364_has_normal_thirteen)
  · exact Or.inl (lift_normal_prime_of_quotient hG K h (by decide) (by decide +kernel) order182_has_normal_thirteen)

/-- The possible kernels in the degree-eighteen action have orders 3, 6 or 12. -/
theorem order3672_normal_seventeen_or_three (G : FiniteGrp.{0}) (hG : Nat.card G = 3672) :
    HasNormalPrime 17 G ∨ HasNormalPrime 3 G := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  rcases normal_prime_or_sylow_successor_kernel (p := 17) (m := 216) (a := 204)
      (by decide) (by decide) (by decide +kernel) G hG with h | ⟨K, hn, hd, hp, him⟩
  · exact Or.inl h
  let : K.Normal := hn
  have test : ∀ k ∈ (204 : ℕ).divisors, ¬ 17 ∣ k → 204 / k ∣ 272 →
      k = 3 ∨ k = 6 ∨ k = 12 := by decide +kernel
  rcases test _ hd hp him with h | h | h
  · exact Or.inr ⟨K, hn, h⟩
  · exact Or.inr (exists_normal_three_of_normal_card_dvd_six K (h ▸ dvd_refl _) (h ▸ (by decide)))
  · refine Or.inl (lift_normal_prime_of_quotient hG K h (by decide) (by decide +kernel) ?_)
    intro Q hQ
    exact hasNormalPrime_of_twice_odd_complement Q (p := 17) (m := 9)
      (by decide) (by decide) (by decide)
      (fun H hH => exists_normal_prime_of_card_mul_of_lt (by decide : Nat.Prime 17)
        (by decide : 0 < 9) (by decide) hH) hQ

end Erdos1160
