module

public import Erdos1160.PrimePowerSemidirectExtensionCount

/-!
# Binary-kernel extensions over prime-cube semidirect quotients
-/

@[expose] public section

namespace Erdos1160

/-- Specialize the prime-power extension count to an odd factor of order `p ^ 3`. -/
theorem gWith_extensionOfKernelOrder_primeCubeSemidirect_le
    {H B : Type} [Group H] [Finite H] [Group B] [Finite B]
    {p u d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : B →* MulAut H)
    (hH : Nat.card H = p ^ 3) (hB : Nat.card B = 2 ^ u) (hd : Group.rank B ≤ d) (r : ℕ) :
    gWith (ExtensionOfKernelOrder (2 ^ r) (H ⋊[φ] B)) (2 ^ r * (p ^ 3 * 2 ^ u)) ≤
      g (2 ^ r) * 2 ^ (6 * r + d * r.choose 2 + r * (u + 1).choose 2) := by
  simpa only [show 2 * r * 3 = 6 * r by omega] using
    gWith_extensionOfKernelOrder_primePowerSemidirect_le hp2 φ hH hB hd r

end Erdos1160

/-- info: 'Erdos1160.gWith_extensionOfKernelOrder_primeCubeSemidirect_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extensionOfKernelOrder_primeCubeSemidirect_le
