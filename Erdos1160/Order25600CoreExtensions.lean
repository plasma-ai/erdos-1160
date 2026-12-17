module

public import Erdos1160.PrimeSquareBinaryKernel

/-! # Binary kernel extensions with a normal factor of order twenty-five in the quotient -/

@[expose] public section

namespace Erdos1160.Order25600

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

def cost (r u d : ℕ) := SquareKernel.cost (5 ^ (r / 4)) r u d

variable {H B : Type} [Group H] [Finite H] [Group B] [Finite B] {r u d : ℕ}

theorem fixed_quotient (φ : B →* MulAut H) (hr : r ≤ 10) (hH : Nat.card H = 25)
    (hB : Nat.card B = 2^u) (hd : Group.rank B ≤ d) :
    gWith (ExtensionOfKernelOrder (2^r) (H ⋊[φ] B)) (2^r * (25 * 2^u)) ≤
      g (2^r) * cost r u d := by
  have h := SquareKernel.fixed_quotient (p := 5) (r := r) (L := 5 ^ (r / 4)) φ
    (by decide) (by rw [hH]; decide) (SquareKernel.five_sylow (r := r) (by omega)) hB hd
  rw [show (5 : ℕ) ^ 2 = 25 by decide] at h
  exact h

end Erdos1160.Order25600
