module

public import Erdos1160.NormalPrimeActionDivisors
public import Erdos1160.SylowPrimeSuccessorKernel
import Erdos1160.LargePrimeFullIndexCaps
import Erdos1160.OrderOneHundredEighty
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderOneTwentySharp
import Erdos1160.OrderSixHundredTwelve

/-!
# Orders 2760, 3060, and 3864

Two normal prime subgroups cover the possibilities at each order. Counting
the actions on each cyclic kernel uses only the appropriate prime divisors
of its complement order.
-/

public section

namespace Erdos1160

private theorem g_le_of_two_normal_primes {p q m t a b c : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hc : ¬ q ∣ 2) (hp : p.Coprime m) (hq : q.Coprime t)
    (heq : p * m = q * t) (ha : a * (p + 1) = p * m)
    (hcounts : ∀ d ∈ m.divisors, d ≡ 1 [MOD p] → d = 1 ∨ d = p + 1)
    (hk : ∀ k ∈ a.divisors, ¬ p ∣ k → a / k ∣ p * (p - 1) → k = q ∨ k = q * 2)
    (hb : ∀ d ∈ m.divisors, (∀ r ∈ d.primeFactors, r ∣ p - 1) → d ≤ b)
    (hd : ∀ d ∈ t.divisors, (∀ r ∈ d.primeFactors, r ∣ q - 1) → d ≤ c) :
    g (p * m) ≤ b * g m + c * g t := by
  let A := classesWith (HasNormalPrime p) (p * m)
  let B := classesWith (HasNormalPrime q) (p * m)
  have hab : cls '' {G : FiniteGrp.{0} | Nat.card G = p * m} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases normal_prime_or_normal_prime_of_sylow_successor hc
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hp) ha hcounts hk G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ b * g m :=
    normal_prime_classes_le_of_actions_le p m b hp (card_actions_on_prime_le_of_divisor_bound hb)
  have hB : B.ncard ≤ c * g t := by
    change gWith (HasNormalPrime q) (p * m) ≤ _
    rw [heq]
    exact normal_prime_classes_le_of_actions_le q t c hq (card_actions_on_prime_le_of_divisor_bound hd)
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hab ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hA hB

/-- Groups of order 2760 have a normal subgroup of order 23 or 5. -/
theorem g_order2760_le : g 2760 ≤ 12792 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (g_le_of_two_normal_primes (p := 23) (q := 5) (m := 120) (t := 552) (a := 115) (b := 8) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ g_one_hundred_twenty_le_forty_eight)
      (Nat.mul_le_mul_left _ g_five_hundred_fifty_two_le))

/-- Groups of order 3060 have a normal subgroup of order 17 or 5. -/
theorem g_order3060_le : g 3060 ≤ 41289796 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (g_le_of_two_normal_primes (p := 17) (q := 5) (m := 180) (t := 612) (a := 170) (b := 4) (c := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ g_one_hundred_eighty_le)
      (Nat.mul_le_mul_left _ g_six_hundred_twelve_le))

/-- Groups of order 3864 have a normal subgroup of order 23 or 7. -/
theorem g_order3864_le : g 3864 ≤ 48424 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact (g_le_of_two_normal_primes (p := 23) (q := 7) (m := 168) (t := 552) (a := 161) (b := 8) (c := 24)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ g_one_hundred_sixty_eight_le_1400)
      (Nat.mul_le_mul_left _ g_five_hundred_fifty_two_le))

end Erdos1160

/-- info: 'Erdos1160.g_order2760_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2760_le

/-- info: 'Erdos1160.g_order3060_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order3060_le

/-- info: 'Erdos1160.g_order3864_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order3864_le
