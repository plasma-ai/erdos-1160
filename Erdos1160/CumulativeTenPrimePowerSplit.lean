module

public import Erdos1160.PrimePowerSylowSplitCount
import Erdos1160.FrattiniCoprimeSylow
import Erdos1160.OrderEight
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderTwentySeven
import Erdos1160.PrimeCubeCount
import Erdos1160.PrimeSquareAndFifteen
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Prime-power split counts below order 1024

The Sylow congruence forces the indicated kernel to be normal. Its
Frattini quotient bounds the coprime part of the automorphism group.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1160

private theorem g_prime_power_product_le_of_gl_caps
    {p q a b B A C : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hcop : p.Coprime (q ^ b)) (hB : 0 < B)
    (hcount : ∀ d : Fin (q ^ b + 1), d.val ∣ q ^ b → d.val ≡ 1 [MOD p] → d.val = 1)
    (hGL : ∀ d : Fin (a + 1),
      q ^ (∏ i : Fin d.val, (p ^ d.val - p ^ i.val)).factorization q ≤ B)
    (hA : g (p ^ a) ≤ A) (hC : g (q ^ b) ≤ C) :
    g (p ^ a * q ^ b) ≤ A * (C * B ^ b) := by
  have hpos : 0 < q ^ b := Nat.pow_pos (Fact.out : q.Prime).pos
  have hcount' (d : ℕ) (hd : d ∣ q ^ b) (hm : d ≡ 1 [MOD p]) : d = 1 :=
    hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hpos hd)⟩ hd hm
  have h := g_prime_pow_mul_prime_pow_le_of_sylow_aut (a := a) hcop hB hcount' (by
    intro N hN S
    apply card_sylow_mulAut_le_of_prime_power hpq hN S
    intro d hd
    rw [Matrix.card_GL_field (𝔽 := ZMod p), ZMod.card]
    exact hGL ⟨d, Nat.lt_succ_of_le hd⟩)
  exact h.trans (Nat.mul_le_mul hA (Nat.mul_le_mul_right _ hC))

/-- At most 50 isomorphism classes have order 605. -/
theorem g_six_hundred_five_le : g 605 ≤ 50 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact g_prime_power_product_le_of_gl_caps
    (p := 11) (q := 5) (a := 2) (b := 1) (B := 25) (A := 2) (C := 1)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (g_prime_sq (by decide : Nat.Prime 11)).le (g_prime Nat.prime_five).le

/-- At most 270 isomorphism classes have order 675. -/
theorem g_six_hundred_seventy_five_le : g 675 ≤ 270 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact g_prime_power_product_le_of_gl_caps
    (p := 5) (q := 3) (a := 2) (b := 3) (B := 3) (A := 2) (C := 5)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (g_prime_sq Nat.prime_five).le g_twenty_seven.le

/-- At most 4096 isomorphism classes have order 676. -/
theorem g_six_hundred_seventy_six_le : g 676 ≤ 4096 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact g_prime_power_product_le_of_gl_caps
    (p := 13) (q := 2) (a := 2) (b := 2) (B := 32) (A := 2) (C := 2)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (g_prime_sq (by decide : Nat.Prime 13)).le g_four.le

/-- At most 22400 isomorphism classes have order 686. -/
theorem g_six_hundred_eighty_six_le : g 686 ≤ 22400 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact g_prime_power_product_le_of_gl_caps
    (p := 7) (q := 2) (a := 3) (b := 1) (B := 64) (A := 350) (C := 1)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (g_prime_cube_le Nat.prime_seven) (g_prime Nat.prime_two).le

/-- At most 40960 isomorphism classes have order 968. -/
theorem g_nine_hundred_sixty_eight_le : g 968 ≤ 40960 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact g_prime_power_product_le_of_gl_caps
    (p := 11) (q := 2) (a := 2) (b := 3) (B := 16) (A := 2) (C := 5)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (g_prime_sq (by decide : Nat.Prime 11)).le g_eight_le_five

/-- info: 'Erdos1160.g_six_hundred_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_six_hundred_five_le

/-- info: 'Erdos1160.g_six_hundred_seventy_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_six_hundred_seventy_five_le

/-- info: 'Erdos1160.g_six_hundred_seventy_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_six_hundred_seventy_six_le

/-- info: 'Erdos1160.g_six_hundred_eighty_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_six_hundred_eighty_six_le

/-- info: 'Erdos1160.g_nine_hundred_sixty_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_nine_hundred_sixty_eight_le

end Erdos1160
