module

public import Erdos1160.SmallSylowImagePrimeCounts
import Erdos1160.Order1320Count
import Erdos1160.Order264SharpFor792
import Erdos1160.Order660Count
import Erdos1160.OrderTwoHundredFortyRestricted
import Erdos1160.OrderTwoHundredSixtyFourCore
import Erdos1160.SolvableChiefFactor
import Erdos1160.SolvableChiefFactorRecurrence
import all Erdos1160.OddExtensionFibers
import all Erdos1160.Order3276And3672NormalPrimes
import Mathlib.Data.Fin.VecNotation

/-!
# Counting groups of order 2640 by the Sylow eleven action

In degree twelve the kernel has order 2, 4, 10 or 20. In the last two
cases the quotient has a normal Sylow eleven subgroup which lifts.
A kernel of order four contains a chief factor of order two or four.
-/

public section

namespace Erdos1160

private abbrev ChiefFour (G : FiniteGrp.{0}) :=
  HasElementaryChiefFactorWithQuotient (fun _ => True) 2 2 660 G

private theorem two_or_chief_four {G : FiniteGrp.{0}} (hG : Nat.card G = 2640)
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 4) : HasNormalPrime 2 G ∨ ChiefFour G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent K := (IsPGroup.of_card (p := 2) (n := 2) hK).isNilpotent
  have hn : K ≠ ⊥ := fun h => (by decide : (4 : ℕ) ≠ 1) (hK.symm.trans (h ▸ Subgroup.card_bot))
  obtain ⟨N, p, r, hN, hNK, _, hmin, hp, hr, hc, he⟩ := exists_minimal_normal_elementary_abelian K hn
  let : N.Normal := hN
  have hd : p ^ r ∣ 4 := by
    rw [← hc, ← hK]
    exact Subgroup.card_dvd_of_le hNK
  change p ^ r ∣ 2 ^ 2 at hd
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow ((dvd_pow_self p hr.ne').trans hd))
  subst p
  have hle := Nat.le_of_dvd (by decide : 0 < 2 ^ 2) hd
  have hrle : r ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hr12 : r = 1 ∨ r = 2 := by omega
  rcases hr12 with rfl | rfl
  · exact Or.inl ⟨N, hN, hc⟩
  · refine Or.inr ⟨N, hN, ?_, trivial, he, hmin⟩
    rw [← N.index_eq_card, N.index_eq_card_div, hG, hc]
    decide

private theorem order2640_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 2640) :
    HasNormalPrime 11 G ∨ HasNormalPrime 2 G ∨ ChiefFour G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rcases normal_prime_or_sylow_successor_kernel (p := 11) (m := 240) (a := 220)
      (by decide) (by decide) (by decide +kernel) G hG with h | ⟨K, hn, hd, hp, him⟩
  · exact Or.inl h
  let : K.Normal := hn
  have test : ∀ k ∈ (220 : ℕ).divisors, ¬ 11 ∣ k → 220 / k ∣ 110 →
      k = 2 ∨ k = 4 ∨ k = 10 ∨ k = 20 := by decide +kernel
  rcases test _ hd hp him with h | h | h | h
  · exact Or.inr (Or.inl ⟨K, hn, h⟩)
  · exact Or.inr (two_or_chief_four hG K h)
  · exact Or.inl (lift_normal_prime_of_quotient hG K h (by decide) (by decide +kernel)
      order_two_hundred_sixty_four_has_normal_eleven)
  · exact Or.inl (lift_normal_prime_of_quotient hG K h (by decide) (by decide +kernel)
      exists_normal_eleven_of_card_one_hundred_thirty_two)

/-- The three possible kernels contribute at most 33,457,107,664 classes. -/
theorem g_order2640_le : g 2640 ≤ 33457107664 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P (i : Fin 3) : FiniteGrp.{0} → Prop := ![HasNormalPrime 11, HasNormalPrime 2, ChiefFour] i
  have h := gWith_le_sum_of_cover (fun _ => True) P 2640 (fun G hG _ => by
    rcases order2640_cover G hG with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩)
  rw [Fin.sum_univ_three] at h
  have h₁ : gWith (HasNormalPrime 11) 2640 ≤ 57040 :=
    (normal_prime_classes_le_of_actions_le 11 240 80 (by decide)
      (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans
      (Nat.mul_le_mul_left _ g_two_hundred_forty_le_713)
  have h₂ : gWith (HasNormalPrime 2) 2640 ≤ 33429172224 :=
    (normal_prime_classes_le_of_sylow_and_divisor_bound (p := 2) (a := 3) (m := 165) (b := 1)
      (by decide) (by decide +kernel)).trans (Nat.mul_le_mul_left _ order1320_le)
  have h₄ : gWith ChiefFour 2640 ≤ 27878400 := by
    have hfour := gWith_elementary_chief_factor_with_quotient_le (fun _ => True) 2 2 660 (by decide)
    have hg : gWith (fun _ => True) 660 = g 660 := by simp [gWith, g]
    rw [hg, show (660 : ℕ).factorization 2 = 2 by decide +kernel] at hfour
    exact hfour.trans (Nat.mul_le_mul_right _ order660_le)
  calc
    _ = gWith (fun _ => True) 2640 := by simp [gWith, g]
    _ ≤ _ := h.trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₄)

end Erdos1160
