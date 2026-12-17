module

public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Fixed points of even involutions
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- An even permutation whose square is one moves a multiple of four points. -/
theorem card_fixedPoints_modEq_four_of_sign_eq_one {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) (hσ : σ ^ 2 = 1) (hsign : Perm.sign σ = 1) :
    Fintype.card (Function.fixedPoints σ) ≡ Fintype.card X [MOD 4] := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : Fintype.card (Function.fixedPoints σ) ≡ Fintype.card X [MOD 2] := by
    rw [Perm.card_fixedPoints, Perm.sum_cycleType, ← Finset.card_compl]
    exact Perm.card_compl_support_modEq (p := 2) (n := 1) hσ
  have hle : Fintype.card (Function.fixedPoints σ) ≤ Fintype.card X := by
    rw [Perm.card_fixedPoints]
    exact Nat.sub_le _ _
  have he : Even ((Fintype.card X - Fintype.card (Function.fixedPoints σ)) / 2) := by
    rcases Nat.even_or_odd ((Fintype.card X - Fintype.card (Function.fixedPoints σ)) / 2) with h | h
    · exact h
    · have hs := Perm.sign_of_pow_two_eq_one hσ
      rw [h.neg_one_pow, hsign] at hs
      exact ((by decide : (1 : ℤˣ) ≠ -1) hs).elim
  obtain ⟨k, hk⟩ := he
  change Fintype.card (Function.fixedPoints σ) % 2 = Fintype.card X % 2 at hm
  change Fintype.card (Function.fixedPoints σ) % 4 = Fintype.card X % 4
  omega

end Erdos1160

/-- info: 'Erdos1160.card_fixedPoints_modEq_four_of_sign_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixedPoints_modEq_four_of_sign_eq_one
