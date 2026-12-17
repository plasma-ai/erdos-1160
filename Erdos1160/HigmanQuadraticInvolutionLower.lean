module

public import Erdos1160.HigmanSquareZeroLower
public import Erdos1160.HigmanGaussianExact
import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The rank and nullity of the quadratic displacement give a lower bound for
the kernel term of an involution in the quadratic count. -/
theorem card_invariantQuadraticKernel_succ_lower_of_squareZero {d : ℕ}
    (A : AddAut (Fin d → ZMod 2)) (m : ℕ)
    (hT : let T := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
      T.range ≤ T.ker) :
    let T := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
    let r := Module.finrank (ZMod 2) T.range
    let f := d * (d + 1) / 2 - r
    gaussCard f (m + 1) + gaussCard r 1 * (gaussCard f m - gaussCard (f - 1) m) ≤
      Nat.card (InvariantQuadraticKernel d (m + 1) A) := by
  let V := Idx d → ZMod 2
  let T := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
  let T' := T.dualMap
  have hT' : T'.range ≤ T'.ker := by
    rintro _ ⟨f, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    change f (T (T x)) = 0
    rw [LinearMap.mem_ker.mp (hT ⟨x, rfl⟩), map_zero]
  let : Finite (Module.Dual (ZMod 2) V) :=
    Finite.of_injective (fun f : Module.Dual (ZMod 2) V => (f : V → ZMod 2))
      DFunLike.coe_injective
  have h := card_squareZero_invariant_succ_lower T' hT' m
  dsimp only at h
  change _ + _ * _ ≤ _ at h
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    Module.finrank_fintype_fun_eq_card, card_idx] at h
  exact h.trans (card_invariantDualSubspace_le_quadraticKernel d (m + 1) A)

/-- The rank and nullity of the quadratic displacement give a lower bound for
the kernel term of an involution in the quadratic count. -/
theorem card_invariantQuadraticKernel_three_lower_of_squareZero {d : ℕ}
    (A : AddAut (Fin d → ZMod 2))
    (hT : let T := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
      T.range ≤ T.ker) :
    let T := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
    let r := Module.finrank (ZMod 2) T.range
    let f := d * (d + 1) / 2 - r
    gaussCard f 3 + gaussCard r 1 * (gaussCard f 2 - gaussCard (f - 1) 2) ≤
      Nat.card (InvariantQuadraticKernel d 3 A) :=
  card_invariantQuadraticKernel_succ_lower_of_squareZero A 2 hT

theorem rankThree_involution_25923_le_invariantQuadraticKernel
    (A : AddAut (Fin 4 → ZMod 2))
    (hT : let T := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
      T.range ≤ T.ker)
    (hr : Module.finrank (ZMod 2)
      ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range = 3) :
    25923 ≤ Nat.card (InvariantQuadraticKernel 4 3 A) := by
  have h := card_invariantQuadraticKernel_three_lower_of_squareZero A hT
  dsimp only at h
  rw [hr] at h
  norm_num at h
  rw [gaussCard_three_eq (by decide : 3 ≤ 7), gaussCard_one_eq (by decide : 1 ≤ 3),
    gaussCard_two_eq (by decide : 2 ≤ 7), gaussCard_two_eq (by decide : 2 ≤ 6)] at h
  norm_num at h
  exact h

theorem rankFour_involution_8835_le_invariantQuadraticKernel
    (A : AddAut (Fin 4 → ZMod 2))
    (hT : let T := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
      T.range ≤ T.ker)
    (hr : Module.finrank (ZMod 2)
      ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range = 4) :
    8835 ≤ Nat.card (InvariantQuadraticKernel 4 3 A) := by
  have h := card_invariantQuadraticKernel_three_lower_of_squareZero A hT
  dsimp only at h
  rw [hr] at h
  norm_num at h
  rw [gaussCard_three_eq (by decide : 3 ≤ 6), gaussCard_one_eq (by decide : 1 ≤ 4),
    gaussCard_two_eq (by decide : 2 ≤ 6), gaussCard_two_eq (by decide : 2 ≤ 5)] at h
  norm_num at h
  exact h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.rankThree_involution_25923_le_invariantQuadraticKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.rankThree_involution_25923_le_invariantQuadraticKernel

/-- info: 'Erdos1160.Higman.rankFour_involution_8835_le_invariantQuadraticKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.rankFour_involution_8835_le_invariantQuadraticKernel
