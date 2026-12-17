module

public import Erdos1160.SylowSuccessorSignKernel
import Erdos1160.Order3480EvenNormalizer
import all Erdos1160.OrderSevenHundredSixtySylow
import Erdos1160.OrderThreeHundredEightySylow
import all Erdos1160.OrderTenTwiceOddNormalPrime
import all Erdos1160.SixtyPrimeSylowFive
import all Erdos1160.SolvableOrderFourHundredEighty

/-!
# Normal Sylow subgroups in groups of orders 2280 and 3480

The index-two sign kernel and the quotient by a kernel of order two both
have order `60 * p`. In each case the normal Sylow subgroup at five or at
`p` gives a normal Sylow subgroup of the original group.
-/

public section

open Subgroup

namespace Erdos1160

private theorem lift_from_normal_section {p m : ℕ} [Fact p.Prime] {G : FiniteGrp.{0}}
    (H : Subgroup G) [H.Normal] (hH : Nat.card H = p * m) (hm : ¬ p ∣ m)
    (hP : HasNormalPrime p (FiniteGrp.of H)) : HasNormalPrime p G := by
  obtain ⟨P, hn, hc⟩ : ∃ P : Subgroup H, P.Normal ∧ Nat.card P = p := hP
  have hi : P.index = m := by
    have prod := P.card_mul_index
    rw [hc, hH] at prod
    exact Nat.mul_left_cancel (Fact.out : p.Prime).pos prod
  have hpow : Nat.card P = p ^ 1 := by simpa only [pow_one] using hc
  let S : Sylow p H := (IsPGroup.of_card hpow).toSylow (hi.symm ▸ hm)
  let : P.Characteristic := S.characteristic_of_normal hn
  exact ⟨P.map H.subtype, inferInstance, (card_map_of_injective H.subtype_injective).trans hc⟩

private theorem lift_from_quotient {p k : ℕ} [Fact p.Prime] {G : FiniteGrp.{0}}
    (K : Subgroup G) [K.Normal] (hk : Nat.card K = k) (hc : p.Coprime k)
    (hd : ∀ d ∈ k.divisors, d ≡ 1 [MOD p] → d = 1)
    (hP : HasNormalPrime p (FiniteGrp.of (G ⧸ K))) : HasNormalPrime p G := by
  obtain ⟨P, hn, hcard⟩ := hP
  exact normal_prime_of_quotient_prime K (Fact.out : p.Prime) hk hc
    (fun d h => hd d (Nat.mem_divisors.mpr ⟨h, hk ▸ Nat.card_pos.ne'⟩)) P hn hcard

private theorem cover_at_sixty_mul {p : ℕ} [Fact p.Prime] (hp : 12 < p)
    (hc : Nat.Coprime 5 (12 * p)) (hperm : ¬ p ∣ Nat.factorial 6)
    (hd : ∀ d : Fin (12 * p + 1), d.val ∣ 12 * p → d.val ≡ 1 [MOD 5] →
      d.val = 1 ∨ d.val = 6 ∨ d.val = 4 * p)
    (H : FiniteGrp.{0}) (hH : Nat.card H = 60 * p) : HasNormalPrime 5 H ∨ HasNormalPrime p H :=
  normal_five_or_normal_large_prime_of_sixty_mul (Fact.out : p.Prime) hp hc hperm hd H
    (by simpa only [← Nat.mul_assoc] using hH)

/-- At order 2280, a faithful Sylow nineteen action has a normal subgroup of
order 1140. The nonfaithful kernels have order two, three, or six. -/
theorem order2280_normal_five_or_nineteen (G : FiniteGrp.{0}) (hG : Nat.card G = 2280) :
    HasNormalPrime 5 G ∨ HasNormalPrime 19 G := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hhalf := cover_at_sixty_mul (p := 19) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  rcases sylow_successor_normal_or_half_or_kernel (p := 19) (m := 120) (a := 114) (n := 1140) (b := 171)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      card_even_normalizer_order_nineteen_perm_twenty_dvd G hG with h | ⟨H, hn, hH⟩ | ⟨K, hn, hd, hp, h1⟩
  · exact Or.inr h
  · let : H.Normal := hn
    rcases hhalf (FiniteGrp.of H) hH with h | h
    · exact Or.inl (lift_from_normal_section (m := 228) H hH (by decide) h)
    · exact Or.inr (lift_from_normal_section (m := 60) H hH (by decide) h)
  let : K.Normal := hn
  have cases : ∀ k ∈ (114 : ℕ).divisors, ¬ 19 ∣ k → k ≠ 1 → k = 2 ∨ k = 3 ∨ k = 6 := by decide +kernel
  have hQ : Nat.card (G ⧸ K) = 2280 / Nat.card K := by rw [← K.index_eq_card, K.index_eq_card_div, hG]
  rcases cases _ hd hp h1 with hk | hk | hk <;> rw [hk] at hQ
  · rcases hhalf (FiniteGrp.of (G ⧸ K)) hQ with h | h
    · exact Or.inl (lift_from_quotient K hk (by decide) (by decide +kernel) h)
    · exact Or.inr (lift_from_quotient K hk (by decide) (by decide +kernel) h)
  · exact Or.inr (lift_from_quotient K hk (by decide) (by decide +kernel)
      (order760_has_normal_nineteen order380_has_normal_nineteen hQ))
  · exact Or.inr (lift_from_quotient K hk (by decide) (by decide +kernel) (order380_has_normal_nineteen hQ))

/-- At order 3480, a faithful Sylow twenty-nine action has a normal subgroup
of order 1740. The nonfaithful kernels have order two or four. -/
theorem order3480_normal_five_or_twenty_nine (G : FiniteGrp.{0}) (hG : Nat.card G = 3480) :
    HasNormalPrime 5 G ∨ HasNormalPrime 29 G := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hhalf := cover_at_sixty_mul (p := 29) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  rcases sylow_successor_normal_or_half_or_kernel (p := 29) (m := 120) (a := 116) (n := 1740) (b := 406)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      card_even_normalizer_order_twenty_nine_perm_thirty_dvd G hG with h | ⟨H, hn, hH⟩ | ⟨K, hn, hd, hp, h1⟩
  · exact Or.inr h
  · let : H.Normal := hn
    rcases hhalf (FiniteGrp.of H) hH with h | h
    · exact Or.inl (lift_from_normal_section (m := 348) H hH (by decide) h)
    · exact Or.inr (lift_from_normal_section (m := 60) H hH (by decide) h)
  let : K.Normal := hn
  have cases : ∀ k ∈ (116 : ℕ).divisors, ¬ 29 ∣ k → k ≠ 1 → k = 2 ∨ k = 4 := by decide +kernel
  have hQ : Nat.card (G ⧸ K) = 3480 / Nat.card K := by rw [← K.index_eq_card, K.index_eq_card_div, hG]
  rcases cases _ hd hp h1 with hk | hk <;> rw [hk] at hQ
  · rcases hhalf (FiniteGrp.of (G ⧸ K)) hQ with h | h
    · exact Or.inl (lift_from_quotient K hk (by decide) (by decide +kernel) h)
    · exact Or.inr (lift_from_quotient K hk (by decide) (by decide +kernel) h)
  · refine Or.inr (lift_from_quotient K hk (by decide) (by decide +kernel) ?_)
    exact hasNormalPrime_of_twice_odd_complement (FiniteGrp.of (G ⧸ K)) (p := 29) (m := 15)
      (by decide) (by decide) (by decide)
      (hasNormalPrime_of_unique_count_fin (by decide) (by decide) (by decide) (by decide +kernel)) hQ

end Erdos1160
