module

public import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Tactic.Ring

/-!
# Collecting powers with a central third-level commutator

Moving two powers past one another introduces the power of their commutator
and two central corrections.
-/

@[expose] public section

namespace Erdos1160

/-- The sum of the natural numbers strictly below an exponent. -/
def triangular : ℕ → ℕ
  | 0 => 0
  | n + 1 => triangular n + n

private theorem moveCentralPower {G : Type*} [Group G] {w : G}
    (hw : ∀ t : G, Commute w t) (a b : G) (n : ℕ) :
    a * w ^ n * b = a * b * w ^ n :=
  ((hw b).pow_left n).right_comm a

/-- Collect two powers whose commutator is a central power of `w`. -/
theorem centralSwapPowers {G : Type*} [Group G] {x y w : G}
    (hw : ∀ t : G, Commute w t) {p : ℕ} (hyx : y * x = x * y * w ^ p)
    (i j : ℕ) : y ^ j * x ^ i = x ^ i * y ^ j * w ^ (p * i * j) := by
  have hsem : SemiconjBy y x (x * w ^ p) := by
    change y * x = x * w ^ p * y
    rw [moveCentralPower hw, hyx]
  have hstep : y * x ^ i = x ^ i * y * w ^ (p * i) := by
    calc
      y * x ^ i = (x * w ^ p) ^ i * y := (hsem.pow_right i).eq
      _ = (x ^ i * w ^ (p * i)) * y := by
        rw [((hw x).pow_left p).symm.mul_pow, pow_mul]
      _ = x ^ i * y * w ^ (p * i) := moveCentralPower hw _ _ _
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      y ^ (j + 1) * x ^ i = y ^ j * (y * x ^ i) := by rw [pow_succ, mul_assoc]
      _ = y ^ j * (x ^ i * y * w ^ (p * i)) := by rw [hstep]
      _ = (y ^ j * x ^ i) * y * w ^ (p * i) := by simp only [mul_assoc]
      _ = x ^ i * y ^ j * w ^ (p * i * j) * y * w ^ (p * i) := by rw [ih]
      _ = x ^ i * y ^ j * y * w ^ (p * i * j) * w ^ (p * i) := by
        rw [moveCentralPower hw (x ^ i * y ^ j) y]
      _ = x ^ i * y ^ (j + 1) * w ^ (p * i * (j + 1)) := by
        rw [Nat.mul_succ, pow_succ y, pow_add w (p * i * j) (p * i)]
        simp only [mul_assoc]

private theorem swapSingle {G : Type*} [Group G] {x y z w : G}
    (hw : ∀ t : G, Commute w t) {p : ℕ}
    (hyx : y * x = x * y * z) (hzx : z * x = x * z * w ^ p) (i : ℕ) :
    y * x ^ i = x ^ i * y * z ^ i * w ^ (p * triangular i) := by
  induction i with
  | zero => simp [triangular]
  | succ i ih =>
    have hzxi : z ^ i * x = x * z ^ i * w ^ (p * i) := by
      simpa only [pow_one, Nat.mul_one] using centralSwapPowers hw hzx 1 i
    calc
      y * x ^ (i + 1) = (y * x ^ i) * x := by rw [pow_succ, mul_assoc]
      _ = x ^ i * y * z ^ i * w ^ (p * triangular i) * x := by rw [ih]
      _ = (x ^ i * y) * (z ^ i * x) * w ^ (p * triangular i) := by
        rw [moveCentralPower hw (x ^ i * y * z ^ i) x]
        simp only [mul_assoc]
      _ = x ^ i * (y * x) * z ^ i * w ^ (p * i) * w ^ (p * triangular i) := by
        rw [hzxi]
        simp only [mul_assoc]
      _ = x ^ (i + 1) * y * z ^ (i + 1) * w ^ (p * triangular (i + 1)) := by
        rw [hyx, triangular, Nat.mul_add, Nat.add_comm (p * triangular i), pow_add w,
          pow_succ x, pow_succ' z]
        simp only [mul_assoc]

/-- Collect two powers when their commutator has central commutators with both factors. -/
theorem classThreeSwapPowers {G : Type*} [Group G] {x y z w : G}
    (hw : ∀ t : G, Commute w t) {p q : ℕ}
    (hyx : y * x = x * y * z) (hzx : z * x = x * z * w ^ p)
    (hzy : z * y = y * z * w ^ q) (i j : ℕ) :
    y ^ j * x ^ i =
      x ^ i * y ^ j * z ^ (i * j) * w ^ (p * j * triangular i + q * i * triangular j) := by
  induction j with
  | zero => simp [triangular]
  | succ j ih =>
    let n := p * j * triangular i + q * i * triangular j
    have haz : z ^ (i * j) * y = y * z ^ (i * j) * w ^ (q * (i * j)) := by
      simpa only [pow_one, Nat.mul_one] using centralSwapPowers hw hzy 1 (i * j)
    have he :
        q * (i * j) + (n + p * triangular i) =
          p * (j + 1) * triangular i + q * i * triangular (j + 1) := by
      rw [triangular]
      dsimp [n]
      ring
    calc
      y ^ (j + 1) * x ^ i = y ^ j * (y * x ^ i) := by rw [pow_succ, mul_assoc]
      _ = (y ^ j * x ^ i) * (y * z ^ i) * w ^ (p * triangular i) := by
        rw [swapSingle hw hyx hzx]
        simp only [mul_assoc]
      _ = x ^ i * y ^ j * z ^ (i * j) * w ^ n * (y * z ^ i) * w ^ (p * triangular i) := by
        rw [ih]
      _ = (x ^ i * y ^ j) * (z ^ (i * j) * y) * z ^ i * w ^ (n + p * triangular i) := by
        rw [moveCentralPower hw (x ^ i * y ^ j * z ^ (i * j)) (y * z ^ i),
          pow_add w n (p * triangular i)]
        simp only [mul_assoc]
      _ = x ^ i * y ^ (j + 1) * (z ^ (i * j) * w ^ (q * (i * j))) * z ^ i *
          w ^ (n + p * triangular i) := by
        rw [haz, pow_succ y]
        simp only [mul_assoc]
      _ = x ^ i * y ^ (j + 1) * z ^ (i * (j + 1)) *
          w ^ (p * (j + 1) * triangular i + q * i * triangular (j + 1)) := by
        rw [← mul_assoc (x ^ i * y ^ (j + 1)), moveCentralPower hw, ← he, Nat.mul_succ,
          pow_add z, pow_add w (q * (i * j)) (n + p * triangular i)]
        simp only [mul_assoc]

/-- A central cube of the second generator forces the commutator cube to be trivial. -/
theorem classThreeCommutatorCube {G : Type*} [Group G] {x y z w : G}
    (hw : ∀ t : G, Commute w t) {p q : ℕ}
    (hyx : y * x = x * y * z) (hzx : z * x = x * z * w ^ p)
    (hzy : z * y = y * z * w ^ q) (hw3 : w ^ 3 = 1) (hy3 : Commute (y ^ 3) x) :
    z ^ 3 = 1 := by
  have h : y ^ 3 * x = x * y ^ 3 * z ^ 3 * w ^ (q * 3) := by
    simpa only [pow_one, Nat.one_mul, Nat.mul_one, Nat.mul_zero, Nat.zero_add,
      show triangular 1 = 0 by rfl, show triangular 3 = 3 by rfl] using
      classThreeSwapPowers hw hyx hzx hzy 1 3
  rw [Nat.mul_comm q 3, pow_mul w 3 q, hw3, one_pow, mul_one, hy3.eq] at h
  exact (mul_left_cancel (show x * y ^ 3 * 1 = x * y ^ 3 * z ^ 3 by simpa using h)).symm

end Erdos1160

#print axioms Erdos1160.classThreeSwapPowers
#print axioms Erdos1160.classThreeCommutatorCube
