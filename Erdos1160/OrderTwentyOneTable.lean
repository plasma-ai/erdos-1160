module

public import Mathlib.Data.Fin.Basic

/-!
# Multiplication tables at order twenty-one
-/

@[expose] public section

namespace Erdos1160

/-- Label the pair `(a,b)` by `a + 7*b`. The first coordinate is
twisted by the power of the specified multiplier. -/
def orderTwentyOneMul (c : ℕ) (x y : Fin 21) : Fin 21 :=
  ⟨(x.val % 7 + c ^ (x.val / 7) * (y.val % 7)) % 7 +
    7 * ((x.val / 7 + y.val / 7) % 3), by
    have h₇ := Nat.mod_lt (x.val % 7 + c ^ (x.val / 7) * (y.val % 7)) (by decide : 0 < 7)
    have h₃ := Nat.mod_lt (x.val / 7 + y.val / 7) (by decide : 0 < 3)
    omega⟩

end Erdos1160
