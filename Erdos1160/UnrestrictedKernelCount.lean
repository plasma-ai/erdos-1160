module

public import Erdos1160.RestrictedKernelCount

/-!
# Counts with an unrestricted kernel

Remove the trivial rank restriction before evaluating the kernel and quotient bounds.
-/

@[expose] public section

namespace Erdos1160

/-- A product bound for a kernel count with the constant true predicate. -/
theorem gWith_unrestricted_kernel_mul_le {P : FiniteGrp.{0} → FiniteGrp.{0} → Prop}
    {k q n kernelBound quotientBound factor bound : ℕ}
    (h : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ True ∧ P N E) n ≤
      gWith (fun _ => True) k * (g q * factor))
    (hK : g k ≤ kernelBound) (hQ : g q ≤ quotientBound)
    (hbound : kernelBound * (quotientBound * factor) = bound) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ P N E) n ≤ bound := by
  have hcount : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ P N E) n ≤
      g k * (g q * factor) := by
    simpa only [gWith, g, true_and, and_true] using h
  exact hcount.trans ((Nat.mul_le_mul hK (Nat.mul_le_mul_right factor hQ)).trans_eq hbound)

end Erdos1160
