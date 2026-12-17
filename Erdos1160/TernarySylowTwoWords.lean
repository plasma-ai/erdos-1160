module

public import Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TernarySylowTwoMatrices

/-!
# Words in the ternary matrix Sylow two subgroup

The two-coordinate codes compute powers and enumerate a cyclic subgroup
and one of its cosets.
-/

@[expose] public section

namespace Erdos1160

local instance ternarySylowTwoWordsPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private def ternaryCodeOne : Code := (0, false)

private def ternaryCodePow (x : Code) : ℕ → Code
  | 0 => ternaryCodeOne
  | n + 1 => codeMul (ternaryCodePow x n) x

private def ternaryCycleCodes (r : Fin 8) : Finset Code :=
  Finset.univ.image (fun i : Fin 8 => ternaryCodePow (r, false) i.val)

private def ternaryWordCodes (r : Fin 8) (b : Code) : Finset Code :=
  ternaryCycleCodes r ∪ (ternaryCycleCodes r).image (fun a => codeMul a b)

private theorem ternaryCodeEquiv_one : codeEquiv ternaryCodeOne = 1 := by
  apply Subtype.ext
  exact Units.ext coe_code_zero

private theorem ternaryCodeEquiv_mul (a b : Code) :
    codeEquiv (codeMul a b) = codeEquiv a * codeEquiv b := by
  apply Subtype.ext
  exact (codeUnit_mul a b).symm

private theorem ternaryCodeEquiv_inv (a : Code) : codeEquiv (codeInv a) = (codeEquiv a)⁻¹ := by
  apply Subtype.ext
  exact (codeUnit_inv a).symm

private theorem ternaryCodeEquiv_pow (a : Code) (n : ℕ) :
    codeEquiv (ternaryCodePow a n) = (codeEquiv a) ^ n := by
  induction n with
  | zero => exact ternaryCodeEquiv_one
  | succ n ih => rw [ternaryCodePow, ternaryCodeEquiv_mul, ih, pow_succ]

end Erdos1160
