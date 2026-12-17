module

public import Erdos1160.BinarySwapOrbitCounts
public import Erdos1160.HigmanQuadraticConjugacy
public import Erdos1160.HigmanQuadraticInvolutionLower
public import Erdos1160.OrderOneTwentyEightBurnsideLower

/-!
# A lower bound for the number of groups of order 128

Two conjugacy classes of binary involutions give positive contributions
to the quadratic coordinate Burnside sum.
-/

@[expose] public section

namespace Erdos1160.Higman

private abbrev SourceAut := AddAut (Fin 4 → ZMod 2)

private def conjugateToSwap (s : Equiv.Perm (Fin 4)) (A : SourceAut) : Prop :=
  IsConj (Multiplicative.ofAdd A) (Multiplicative.ofAdd (binaryPermAut s))

private theorem card_conjugateToSwap (s : Equiv.Perm (Fin 4)) :
    Nat.card {A // conjugateToSwap s A} = Nat.card (binaryPermOrbit s) := by
  let e : SourceAut ≃ Multiplicative SourceAut :=
    ⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ => rfl, fun _ => rfl⟩
  exact Nat.card_congr (e.subtypeEquiv fun A => (ConjAct.mem_orbit_conjAct).symm)

private theorem displacement_range_le_ker_of_conjugateToSwap {A : SourceAut}
    {s : Equiv.Perm (Fin 4)} (hs : Function.Involutive s) (h : conjugateToSwap s A) :
    let D := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
    D.range ≤ D.ker := by
  have hs₂ : Multiplicative.ofAdd (binaryPermAut s) ^ 2 = 1 := by
    rw [pow_two]
    change binaryPermAut s + binaryPermAut s = 0
    apply AddEquiv.ext
    intro x
    funext i
    change x (s (s i)) = x i
    rw [hs i]
  have h₂ := (show IsConj _ _ from h).pow 2
  rw [hs₂] at h₂
  have hA := isConj_one_right.mp h₂.symm
  exact LinearMap.range_le_ker_iff.mpr (quadratic_displacement_comp_self_eq_zero hA)

private theorem displacement_rank_refl :
    Module.finrank (ZMod 2) ((quadraticCoordinateEquiv (AddEquiv.refl (Fin 4 → ZMod 2))).toLinearMap -
      LinearMap.id).range = 0 := by
  rw [(quadraticCoordinateEquiv_eq_one_iff _).mpr rfl]
  change Module.finrank (ZMod 2) ((LinearMap.id : (Idx 4 → ZMod 2) →ₗ[ZMod 2] (Idx 4 → ZMod 2)) -
    LinearMap.id).range = 0
  rw [sub_self, LinearMap.range_zero, finrank_bot]

/-- There are at least 542 isomorphism classes of groups of order 128. -/
theorem five_hundred_forty_two_le_g_one_twenty_eight : 542 ≤ g 128 := by
  apply five_hundred_forty_two_le_g_one_twenty_eight_of_invariant_counts
    (conjugateToSwap binarySwapOne) (conjugateToSwap binarySwapTwo)
  · intro h
    have hr := quadratic_displacement_rank_eq_of_isConj h
    rw [displacement_rank_refl, quadratic_rank_binarySwapOne] at hr
    omega
  · intro h
    have hr := quadratic_displacement_rank_eq_of_isConj h
    rw [displacement_rank_refl, quadratic_rank_binarySwapTwo] at hr
    omega
  · intro A h h'
    have hr := quadratic_displacement_rank_eq_of_isConj h
    have hr' := quadratic_displacement_rank_eq_of_isConj h'
    rw [quadratic_rank_binarySwapOne] at hr
    rw [quadratic_rank_binarySwapTwo] at hr'
    omega
  · rw [card_conjugateToSwap]
    exact card_binarySwapOne_orbit_ge
  · rw [card_conjugateToSwap]
    exact card_binarySwapTwo_orbit_ge
  · intro A h
    apply rankThree_involution_25923_le_invariantQuadraticKernel A
      (displacement_range_le_ker_of_conjugateToSwap (by
        unfold Function.Involutive
        decide +kernel) h)
    exact (quadratic_displacement_rank_eq_of_isConj h).trans quadratic_rank_binarySwapOne
  · intro A h
    apply rankFour_involution_8835_le_invariantQuadraticKernel A
      (displacement_range_le_ker_of_conjugateToSwap (by
        unfold Function.Involutive
        decide +kernel) h)
    exact (quadratic_displacement_rank_eq_of_isConj h).trans quadratic_rank_binarySwapTwo

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.five_hundred_forty_two_le_g_one_twenty_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.five_hundred_forty_two_le_g_one_twenty_eight
