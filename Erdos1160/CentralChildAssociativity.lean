module

public import Erdos1160.CentralChildParentCoordinates
import all Erdos1160.CentralChildParentCoordinates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The parent associativity equation of each child factor set
-/

@[expose] public section

namespace Erdos1160.CentralChild

variable {Q : Type} [Group Q] [Finite Q] {c : Q → Q → ZMod 2} (hc : IsCentralTwoCocycle c)

private theorem bit_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by revert u; decide +kernel

private theorem kernel_base_prod (a : Q) : kernel hc * base hc a = point hc a 1 := by
  simpa only [base, add_zero] using kernel_mul_point hc a 0

private theorem base_kernel_prod (a : Q) : base hc a * kernel hc = point hc a 1 := by
  simpa only [base, add_zero] using point_mul_kernel hc a 0

private theorem base_point_prod (a b : Q) (j : ZMod 2) :
    base hc a * point hc b j = point hc (a * b) (j + c a b) := by
  change (a * b, 0 + j + c a b) = (a * b, j + c a b)
  rw [zero_add]

private theorem base_prod (a b : Q) :
    base hc a * base hc b = point hc (a * b) (c a b) := by
  simpa only [base, zero_add] using base_point_prod hc a b 0

variable (f : Model hc → Model hc → ZMod 2) (hf : IsCentralTwoCocycle f)
  (hz : ∀ a, f (kernel hc) (base hc a) = 0)

include hf hz

private theorem kernel_entry (a : Q) (i : ZMod 2) :
    f (kernel hc) (point hc a i) = i * f (kernel hc) (kernel hc) := by
  rcases bit_cases i with rfl | rfl
  · simpa only [base, zero_mul] using hz a
  · have h := hf.1 (kernel hc) (kernel hc) (base hc a)
    rw [kernel_square, hf.2.1, hz, kernel_base_prod, zero_add, add_zero] at h
    rw [one_mul]
    exact h.symm

private theorem first_shift (a b : Q) (j : ZMod 2) :
    f (point hc a 1) (point hc b j) = f (base hc a) (point hc b j) +
      (j + c a b) * f (kernel hc) (kernel hc) := by
  have h := hf.1 (kernel hc) (base hc a) (point hc b j)
  rw [hz, zero_add, kernel_base_prod, base_point_prod, kernel_entry hc f hf hz] at h
  exact h

private theorem second_shift (a b : Q) :
    f (base hc a) (point hc b 1) = f (base hc a) (base hc b) + f (base hc a) (kernel hc) +
      c a b * f (kernel hc) (kernel hc) := by
  have h := hf.1 (base hc a) (kernel hc) (base hc b)
  rw [base_kernel_prod, hz, zero_add, kernel_base_prod] at h
  have h' := first_shift hc f hf hz a b 0
  change f (point hc a 1) (base hc b) = f (base hc a) (base hc b) + (0 + c a b) * _ at h'
  rw [zero_add] at h'
  rw [← h, h']
  abel

/-- The two kernel coordinates, the action character, and the base entries recover the child cocycle. -/
theorem factor_reconstruction (a b : Q) (i j : ZMod 2) :
    f (point hc a i) (point hc b j) = f (base hc a) (base hc b) +
      j * f (base hc a) (kernel hc) + (i * j + (i + j) * c a b) * f (kernel hc) (kernel hc) := by
  rcases bit_cases i with rfl | rfl <;> rcases bit_cases j with rfl | rfl
  · simp only [zero_mul, add_zero, mul_zero]
    rfl
  · simpa only [base, zero_mul, one_mul, zero_add, add_zero] using second_shift hc f hf hz a b
  · simpa only [base, zero_mul, mul_zero, one_mul, zero_add, add_zero] using first_shift hc f hf hz a b 0
  · rw [first_shift hc f hf hz, second_shift hc f hf hz]
    ring

/-- Associativity restricts the parent factor by the action character and the kernel square. -/
theorem parent_obstruction (a b d : Q) :
    f (base hc a) (base hc b) + f (base hc (a*b)) (base hc d) +
      c a b * c (a*b) d * f (kernel hc) (kernel hc) =
    f (base hc b) (base hc d) + f (base hc a) (base hc (b*d)) +
      c b d * f (base hc a) (kernel hc) + c b d * c a (b*d) * f (kernel hc) (kernel hc) := by
  have h := hf.1 (base hc a) (base hc b) (base hc d)
  rw [base_prod, base_prod] at h
  change _ + f (point hc (a * b) (c a b)) (point hc d 0) =
    _ + f (point hc a 0) (point hc (b * d) (c b d)) at h
  rw [factor_reconstruction hc f hf hz, factor_reconstruction hc f hf hz] at h
  simp only [mul_zero, zero_mul, zero_add, add_zero] at h
  linear_combination h

/-- Conjugation of the marked kernel lift is a character of the parent group. -/
theorem parent_action_add (a b : Q) :
    f (base hc (a*b)) (kernel hc) = f (base hc a) (kernel hc) + f (base hc b) (kernel hc) := by
  have h := hf.1 (base hc a) (base hc b) (kernel hc)
  rw [base_prod, base_kernel_prod, second_shift hc f hf hz] at h
  have hp : f (point hc (a*b) (c a b)) (kernel hc) =
      f (base hc (a*b)) (kernel hc) + c a b * f (kernel hc) (kernel hc) := by
    have h' := factor_reconstruction hc f hf hz (a*b) 1 (c a b) 1
    change f (point hc (a*b) (c a b)) (kernel hc) = _ at h'
    rw [base_one, hf.2.2, hc.2.2, mul_zero, add_zero, zero_add, one_mul, mul_one] at h'
    exact h'
  rw [hp] at h
  linear_combination h

end Erdos1160.CentralChild
