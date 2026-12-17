module

public import Erdos1160.BinaryTernaryMovingDimensions
import all Erdos1160.BinaryTernaryMovingDimensions

/-!
# Moving dimensions of binary rotations in rank six

The moving dimension is positive and even for a nontrivial rotation in
characteristic two.
-/

@[expose] public section

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- A nontrivial binary rotation in dimension at most seven has moving dimension
two, four or six. -/
theorem ternary_moving_finrank_eq_two_or_four_or_six_of_rank_at_most_seven (a : V ≃ₗ[ZMod 2] V)
    (ha : a ^ 3 = 1) (hne : a ≠ 1) (hV : Module.finrank (ZMod 2) V ≤ 7) :
    Module.finrank (ZMod 2) (ternaryMoving a) = 2 ∨
      Module.finrank (ZMod 2) (ternaryMoving a) = 4 ∨
      Module.finrank (ZMod 2) (ternaryMoving a) = 6 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let W := ternaryMoving a
  let m := Module.finrank (ZMod 2) W
  have hmod := binary_card_mod_three_of_fixed_free (ternaryMovingRotation a ha)
    (ternaryMovingRotation_cube a ha) (ternaryMovingRotation_free a ha)
  have hpow : Nat.card W = 2 ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  change Nat.card W % 3 = 1 at hmod
  rw [hpow] at hmod
  have hm₀ : m ≠ 0 := by
    intro hm
    have hW : W = ⊥ := Submodule.finrank_eq_zero.mp hm
    have hF : ternaryFixed a = ⊤ := by
      simpa only [show ternaryMoving a = ⊥ from hW, sup_bot_eq] using
        (ternaryFixed_isCompl_moving a ha).sup_eq_top
    apply hne
    apply LinearEquiv.ext
    intro x
    exact (mem_ternaryFixed_iff a x).mp (hF.symm ▸ Submodule.mem_top)
  have hmle : m ≤ 7 := (Submodule.finrank_le W).trans hV
  have harith : ∀ j : Fin 8, 2 ^ j.val % 3 = 1 →
      j.val = 0 ∨ j.val = 2 ∨ j.val = 4 ∨ j.val = 6 := by decide +kernel
  exact (harith ⟨m, by omega⟩ hmod).resolve_left hm₀

/-- A nontrivial binary rotation in dimension at most six has moving dimension
two, four or six. -/
theorem ternary_moving_finrank_eq_two_or_four_or_six (a : V ≃ₗ[ZMod 2] V)
    (ha : a ^ 3 = 1) (hne : a ≠ 1) (hV : Module.finrank (ZMod 2) V ≤ 6) :
    Module.finrank (ZMod 2) (ternaryMoving a) = 2 ∨
      Module.finrank (ZMod 2) (ternaryMoving a) = 4 ∨
      Module.finrank (ZMod 2) (ternaryMoving a) = 6 :=
  ternary_moving_finrank_eq_two_or_four_or_six_of_rank_at_most_seven a ha hne (hV.trans (by decide))

end Erdos1160

/-- info: 'Erdos1160.ternary_moving_finrank_eq_two_or_four_or_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ternary_moving_finrank_eq_two_or_four_or_six
