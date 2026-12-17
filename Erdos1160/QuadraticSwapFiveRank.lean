module

public import Erdos1160.QuadraticSwapRank
public import Erdos1160.HigmanQuadraticInvolutionLower
public import Erdos1160.HigmanQuadraticConjugacy
import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The rank-one involution representative in dimension five. -/
def binarySwapOneFive : Equiv.Perm (Fin 5) := Equiv.swap 0 1

/-- The rank-two involution representative in dimension five. -/
def binarySwapTwoFive : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3

theorem binarySwapOneFive_involutive : Function.Involutive binarySwapOneFive := by
  unfold Function.Involutive
  decide +kernel

theorem binarySwapTwoFive_involutive : Function.Involutive binarySwapTwoFive := by
  unfold Function.Involutive
  decide +kernel

/-- A single coordinate swap in dimension five has quadratic displacement rank four. -/
theorem quadratic_rank_binarySwapOneFive :
    Module.finrank (ZMod 2)
      ((quadraticCoordinateEquiv (binaryPermAut binarySwapOneFive)).toLinearMap -
        LinearMap.id).range = 4 := by
  rw [quadratic_rank_binaryPermAut_of_involutive _ (by
    unfold Function.Involutive
    decide +kernel)]
  decide +kernel

/-- Two disjoint coordinate swaps in dimension five have quadratic displacement rank six. -/
theorem quadratic_rank_binarySwapTwoFive :
    Module.finrank (ZMod 2)
      ((quadraticCoordinateEquiv (binaryPermAut binarySwapTwoFive)).toLinearMap -
        LinearMap.id).range = 6 := by
  rw [quadratic_rank_binaryPermAut_of_involutive _ (by
    unfold Function.Involutive
    decide +kernel)]
  decide +kernel

/-- Relabeling by an involution gives an additive automorphism whose square is the identity. -/
theorem binaryPermAut_sq_eq_one {d : ℕ} {s : Equiv.Perm (Fin d)} (hs : Function.Involutive s) :
    Multiplicative.ofAdd (binaryPermAut s) ^ 2 = 1 := by
  rw [pow_two]
  change binaryPermAut s + binaryPermAut s = 0
  apply AddEquiv.ext
  intro x
  funext i
  change x (s (s i)) = x i
  rw [hs i]

theorem rankFour_involution_58812611_le_invariantQuadraticKernel
    (A : AddAut (Fin 5 → ZMod 2))
    (hT : let T := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
      T.range ≤ T.ker)
    (hr : Module.finrank (ZMod 2)
      ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range = 4) :
    58812611 ≤ Nat.card (InvariantQuadraticKernel 5 3 A) := by
  have h := card_invariantQuadraticKernel_three_lower_of_squareZero A hT
  dsimp only at h
  rw [hr] at h
  norm_num at h
  rw [gaussCard_three_eq (by decide : 3 ≤ 11), gaussCard_one_eq (by decide : 1 ≤ 4),
    gaussCard_two_eq (by decide : 2 ≤ 11), gaussCard_two_eq (by decide : 2 ≤ 10)] at h
  norm_num at h
  exact h

theorem rankSix_involution_2844355_le_invariantQuadraticKernel
    (A : AddAut (Fin 5 → ZMod 2))
    (hT : let T := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
      T.range ≤ T.ker)
    (hr : Module.finrank (ZMod 2)
      ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range = 6) :
    2844355 ≤ Nat.card (InvariantQuadraticKernel 5 3 A) := by
  have h := card_invariantQuadraticKernel_three_lower_of_squareZero A hT
  dsimp only at h
  rw [hr] at h
  norm_num at h
  rw [gaussCard_three_eq (by decide : 3 ≤ 9), gaussCard_one_eq (by decide : 1 ≤ 6),
    gaussCard_two_eq (by decide : 2 ≤ 9), gaussCard_two_eq (by decide : 2 ≤ 8)] at h
  norm_num at h
  exact h

/-- In dimension five, each conjugate of the single swap fixes at least 58812611 kernels. -/
theorem binarySwapOneFive_conj_invariantQuadraticKernel_lower {A : AddAut (Fin 5 → ZMod 2)}
    (h : IsConj (Multiplicative.ofAdd A)
      (Multiplicative.ofAdd (binaryPermAut binarySwapOneFive))) :
    58812611 ≤ Nat.card (InvariantQuadraticKernel 5 3 A) := by
  have h₂ := h.pow 2
  rw [binaryPermAut_sq_eq_one binarySwapOneFive_involutive] at h₂
  apply rankFour_involution_58812611_le_invariantQuadraticKernel A
    (LinearMap.range_le_ker_iff.mpr
      (quadratic_displacement_comp_self_eq_zero (isConj_one_right.mp h₂.symm)))
  exact (quadratic_displacement_rank_eq_of_isConj h).trans quadratic_rank_binarySwapOneFive

/-- In dimension five, each conjugate of the double swap fixes at least 2844355 kernels. -/
theorem binarySwapTwoFive_conj_invariantQuadraticKernel_lower {A : AddAut (Fin 5 → ZMod 2)}
    (h : IsConj (Multiplicative.ofAdd A)
      (Multiplicative.ofAdd (binaryPermAut binarySwapTwoFive))) :
    2844355 ≤ Nat.card (InvariantQuadraticKernel 5 3 A) := by
  have h₂ := h.pow 2
  rw [binaryPermAut_sq_eq_one binarySwapTwoFive_involutive] at h₂
  apply rankSix_involution_2844355_le_invariantQuadraticKernel A
    (LinearMap.range_le_ker_iff.mpr
      (quadratic_displacement_comp_self_eq_zero (isConj_one_right.mp h₂.symm)))
  exact (quadratic_displacement_rank_eq_of_isConj h).trans quadratic_rank_binarySwapTwoFive

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.binarySwapOneFive_conj_invariantQuadraticKernel_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.binarySwapOneFive_conj_invariantQuadraticKernel_lower

/-- info: 'Erdos1160.Higman.binarySwapTwoFive_conj_invariantQuadraticKernel_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.binarySwapTwoFive_conj_invariantQuadraticKernel_lower
