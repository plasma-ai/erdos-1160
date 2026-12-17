module

public import Erdos1160.Classes
import Erdos1160.FrattiniCoprimeSylow
import Erdos1160.OrderEightyOne
import Erdos1160.OrderFourAndSix
import Erdos1160.PrimeCubeCount
import Erdos1160.PrimePowerSylowSplitCount
import Erdos1160.QuinaryFrattini
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Three counts with a normal odd prime-power Sylow subgroup

At orders 375, 405 and 500, the Sylow congruence and index force the
larger prime-power Sylow subgroup to be normal. The coprime action
bounds come from its Frattini quotient.
-/

@[expose] public section

namespace Erdos1160

private theorem card_sylow_three_mulAut_order_one_hundred_twenty_five_le
    {P : Type*} [Group P] [Finite P] [Fact (Nat.Prime 3)]
    (hP : Nat.card P = 125) (S : Sylow 3 (MulAut P)) : Nat.card S ≤ 3 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply card_sylow_mulAut_le_of_prime_power (p := 5) (a := 3) (by decide) hP S
  intro d hd
  rw [Matrix.card_GL_field (𝔽 := ZMod 5), ZMod.card]
  interval_cases d <;> decide +kernel

private theorem card_sylow_five_mulAut_order_eighty_one_le
    {P : Type*} [Group P] [Finite P] [Fact (Nat.Prime 5)]
    (hP : Nat.card P = 81) (S : Sylow 5 (MulAut P)) : Nat.card S ≤ 5 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply card_sylow_mulAut_le_of_prime_power (p := 3) (a := 4) (by decide) hP S
  intro d hd
  rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
  interval_cases d <;> decide +kernel

/-- At most 390 isomorphism classes have order 375. -/
theorem g_three_hundred_seventy_five_le : g 375 ≤ 390 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcount (d : ℕ) (hd : d ∣ 3 ^ 1) (hm : d ≡ 1 [MOD 5]) : d = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 3 ^ 1) hd
    change d % 5 = 1 % 5 at hm
    omega
  have h := g_prime_pow_mul_prime_pow_le_of_sylow_aut (p := 5) (q := 3) (a := 3) (b := 1) (B := 3)
    (by decide) (by decide) hcount (fun _ hP S => card_sylow_three_mulAut_order_one_hundred_twenty_five_le hP S)
  change g 375 ≤ g 125 * (g 3 * 3) at h
  rw [g_prime Nat.prime_three, one_mul] at h
  exact h.trans (Nat.mul_le_mul_right 3 g_one_hundred_twenty_five_le)

/-- At most 2310 isomorphism classes have order 405. -/
theorem g_four_hundred_five_le : g 405 ≤ 2310 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hcount (d : ℕ) (hd : d ∣ 5 ^ 1) (hm : d ≡ 1 [MOD 3]) : d = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 5 ^ 1) hd
    change d % 3 = 1 % 3 at hm
    have hc : d = 1 ∨ d = 4 := by omega
    rcases hc with rfl | rfl
    · rfl
    · exact ((by decide : ¬ 4 ∣ 5 ^ 1) hd).elim
  have h := g_prime_pow_mul_prime_pow_le_of_sylow_aut (p := 3) (q := 5) (a := 4) (b := 1) (B := 5)
    (by decide) (by decide) hcount (fun _ hP S => card_sylow_five_mulAut_order_eighty_one_le hP S)
  change g 405 ≤ g 81 * (g 5 * 5) at h
  rw [g_prime Nat.prime_five, one_mul] at h
  exact h.trans (Nat.mul_le_mul_right 5 g_eighty_one_le)

/-- At most 4259840 isomorphism classes have order 500. -/
theorem g_five_hundred_le : g 500 ≤ 4259840 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcount (d : ℕ) (hd : d ∣ 2 ^ 2) (hm : d ≡ 1 [MOD 5]) : d = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 2 ^ 2) hd
    change d % 5 = 1 % 5 at hm
    omega
  have h := g_prime_pow_mul_prime_pow_le_of_sylow_aut (p := 5) (q := 2) (a := 3) (b := 2) (B := 128)
    (by decide) (by decide) hcount (fun _ hP S => card_sylow_two_mulAut_order_one_hundred_twenty_five_le hP S)
  change g 500 ≤ g 125 * (g 4 * 128 ^ 2) at h
  rw [g_four] at h
  exact h.trans (Nat.mul_le_mul_right (2 * 128 ^ 2) g_one_hundred_twenty_five_le)

/-- info: 'Erdos1160.g_three_hundred_seventy_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_seventy_five_le

/-- info: 'Erdos1160.g_four_hundred_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_four_hundred_five_le

/-- info: 'Erdos1160.g_five_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_five_hundred_le

end Erdos1160
