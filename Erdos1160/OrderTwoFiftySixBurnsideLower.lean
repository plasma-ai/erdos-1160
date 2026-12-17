module

public import Erdos1160.BinarySwapFiveOrbitCounts
public import Erdos1160.HigmanQuadraticConjugacy
public import Erdos1160.HigmanSpanningCount
public import Erdos1160.OrderOneTwentyEightBurnsideLower
import Mathlib.Tactic.NormNum

/-!
# A lower bound for order-256 Higman classes with five generators

The identity and two involution classes give a lower bound on the quadratic
coordinate Burnside sum for groups of order 256.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

private abbrev SourceAut := AddAut (Fin 5 → ZMod 2)

private def conjugateToSwap (s : Equiv.Perm (Fin 5)) (A : SourceAut) : Prop :=
  IsConj (Multiplicative.ofAdd A) (Multiplicative.ofAdd (binaryPermAut s))

private theorem card_conjugateToSwap (s : Equiv.Perm (Fin 5)) :
    Nat.card {A // conjugateToSwap s A} = Nat.card (binaryPermOrbitFive s) := by
  let e : SourceAut ≃ Multiplicative SourceAut :=
    ⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ => rfl, fun _ => rfl⟩
  exact Nat.card_congr (e.subtypeEquiv fun A => (ConjAct.mem_orbit_conjAct).symm)

private theorem displacement_rank_refl :
    Module.finrank (ZMod 2) ((quadraticCoordinateEquiv (AddEquiv.refl (Fin 5 → ZMod 2))).toLinearMap -
      LinearMap.id).range = 0 := by
  rw [(quadraticCoordinateEquiv_eq_one_iff _).mpr rfl]
  change Module.finrank (ZMod 2) ((LinearMap.id : (Idx 5 → ZMod 2) →ₗ[ZMod 2] (Idx 5 → ZMod 2)) -
    LinearMap.id).range = 0
  rw [sub_self, LinearMap.range_zero, finrank_bot]

private theorem identity_card :
    Nat.card (InvariantQuadraticKernel 5 3 (AddEquiv.refl _)) = 209386049731 := by
  classical
  have h := card_identity_invariant_quadratic_kernel_mul 5 3
  have hspan : #(spanning 5 3) = 35176856354808 := by
    rw [card_spanning_eq_prod 5 3 (by decide)]
    decide +kernel
  rw [show glCard 3 = 168 by decide +kernel, hspan] at h
  apply Nat.eq_of_mul_eq_mul_right (m := 168) (by decide)
  exact h.trans (by decide +kernel)

open Classical in
/-- The order-256 Higman family with five generators and three central coordinates
has at least 25,527 isomorphism classes. -/
theorem order256_higman_five_three_classes_lower :
    25527 ≤ ((spanning 5 3).image (hclass 5 3)).card := by
  have hsum : 255250664896 ≤ quadraticInvariantKernelSum 5 3 := by
    change 209386049731 + 465 * 58812611 + 6510 * 2844355 ≤ _
    apply quadraticInvariantKernelSum_lower_of_disjoint
      (conjugateToSwap binarySwapOneFive) (conjugateToSwap binarySwapTwoFive)
    · intro h
      have hr := quadratic_displacement_rank_eq_of_isConj h
      rw [displacement_rank_refl, quadratic_rank_binarySwapOneFive] at hr
      omega
    · intro h
      have hr := quadratic_displacement_rank_eq_of_isConj h
      rw [displacement_rank_refl, quadratic_rank_binarySwapTwoFive] at hr
      omega
    · intro A h h'
      have hr := quadratic_displacement_rank_eq_of_isConj h
      have hr' := quadratic_displacement_rank_eq_of_isConj h'
      rw [quadratic_rank_binarySwapOneFive] at hr
      rw [quadratic_rank_binarySwapTwoFive] at hr'
      omega
    · rw [card_conjugateToSwap]
      exact card_binarySwapOneFive_orbit_ge
    · rw [card_conjugateToSwap]
      exact card_binarySwapTwoFive_orbit_ge
    · exact identity_card.ge
    · intro A hA
      exact binarySwapOneFive_conj_invariantQuadraticKernel_lower hA
    · intro A hA
      exact binarySwapTwoFive_conj_invariantQuadraticKernel_lower hA
  have hclasses := spanning_classes_mul_glCard_eq_invariantKernelSum 5 3
  rw [show glCard 5 = 9999360 by decide +kernel] at hclasses
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.order256_higman_five_three_classes_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.order256_higman_five_three_classes_lower
