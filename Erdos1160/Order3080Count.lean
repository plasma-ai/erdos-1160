module

public import Erdos1160.NormalPrimeActionDivisors
import Erdos1160.Order3080NormalPrimes
import Erdos1160.OrderEight
import Erdos1160.OrderFiftySix
import Erdos1160.OrderTwoHundredEighty
import Erdos1160.PrimeCofactor
import all Erdos1160.Order1232Count

/-!
# Groups of order 3080

The three normal prime kernels leave complement orders 440, 280, and 616.
At order 616 a normal subgroup of order eleven gives a sharper count.
-/

public section

namespace Erdos1160

private theorem quotient440_le : g 440 ≤ 1600 := by
  have hunique : ∀ d ∈ (40 : ℕ).divisors, d ≡ 1 [MOD 11] → d = 1 := by decide +kernel
  have h40 : g 40 ≤ 40 := g_forty_le.trans (Nat.mul_le_mul_left _ g_eight_le_five)
  exact (g_prime_mul_le_of_unique_sylow_count (by decide : Nat.Prime 11) (by decide : Nat.Coprime 11 40)
    (fun d hd => hunique d (Nat.mem_divisors.mpr ⟨hd, by decide⟩))).trans (Nat.mul_le_mul_left _ h40)

private theorem quotient616_le : g 616 ≤ 400 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h : g 616 ≤ gWith (HasNormalPrime 11) 616 := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, ⟨hG, normal_eleven_at_order616 hG⟩, rfl⟩
  exact (h.trans (normal_prime_classes_le_of_actions_le 11 56 8 (by decide)
    (card_actions_on_prime_le_of_divisor_bound (by decide +kernel)))).trans
    (Nat.mul_le_mul_left _ g_fifty_six_le_fifty)

/-- Groups of order 3080 contribute at most 130,000 isomorphism classes. -/
theorem g_order3080_le : g 3080 ≤ 130000 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := classesWith (HasNormalPrime 7) 3080
  let B := classesWith (HasNormalPrime 11) 3080
  let C := classesWith (HasNormalPrime 5) 3080
  have habc : cls '' {G : FiniteGrp.{0} | Nat.card G = 3080} ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order3080_normal_seven_or_eleven_or_five G hG with h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
  have hA : A.ncard ≤ 12800 := (normal_prime_classes_le_of_actions_le 7 440 8 (by decide)
    (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans (Nat.mul_le_mul_left _ quotient440_le)
  have hB : B.ncard ≤ 114000 := (normal_prime_classes_le_of_actions_le 11 280 40 (by decide)
    (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans (Nat.mul_le_mul_left _ g_two_hundred_eighty_le)
  have hC : C.ncard ≤ 3200 := (normal_prime_classes_le_of_actions_le 5 616 8 (by decide)
    (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans (Nat.mul_le_mul_left _ quotient616_le)
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard habc
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _)))
    _ ≤ A.ncard + (B.ncard + C.ncard) := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add hA (Nat.add_le_add hB hC)

end Erdos1160

/-- info: 'Erdos1160.g_order3080_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order3080_le
