module

public import Erdos1160.FourTimesFourRankFiveCyclicCharts
import all Erdos1160.FourTimesFourFrattiniAction
import all Erdos1160.FourTimesFourRankFiveCyclicCharts

/-!
# Two cyclic action representatives for the rank-five C4 × C4 kernel

The six rank-one projections are conjugate. A lifted binary coordinate
change sends each projection to the first-coordinate projection.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

local instance fourFourConjugacyFintype : Fintype FourTimesFourKernel :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance fourFourConjugacyDecidableEq : DecidableEq FourTimesFourKernel :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

private def projectionIndex (j : Fin 6) : Fin 16 := ![1, 3, 5, 8, 10, 12] j

private def projectionCoordinateMatrix (j : Fin 6) : Fin 4 → ZMod 4 :=
  ![![1, 0, 0, 1], ![1, 1, 0, 1], ![1, 0, 1, 1],
    ![0, 1, 1, 0], ![0, 1, 1, 1], ![1, 1, 1, 0]] j

private noncomputable def projectionCoordinateMatrixInverse (j : Fin 6) : Fin 4 → ZMod 4 :=
  ![![1, 0, 0, 1], ![1, 3, 0, 1], ![1, 0, 3, 1],
    ![0, 1, 1, 0], ![3, 1, 1, 0], ![0, 1, 1, 3]] j

private def fourFourMatrixMap (m : Fin 4 → ZMod 4) (x : FourTimesFourKernel) :
    FourTimesFourKernel :=
  Multiplicative.ofAdd
    (m 0 * x.toAdd.1 + m 1 * x.toAdd.2, m 2 * x.toAdd.1 + m 3 * x.toAdd.2)

private theorem projectionCoordinateMatrix_left_inverse :
    ∀ (j : Fin 6) (x : FourTimesFourKernel),
      fourFourMatrixMap (projectionCoordinateMatrixInverse j)
        (fourFourMatrixMap (projectionCoordinateMatrix j) x) = x := by
  decide +kernel

private theorem projectionCoordinateMatrix_right_inverse :
    ∀ (j : Fin 6) (x : FourTimesFourKernel),
      fourFourMatrixMap (projectionCoordinateMatrix j)
        (fourFourMatrixMap (projectionCoordinateMatrixInverse j) x) = x := by
  decide +kernel

private noncomputable def projectionCoordinateChange (j : Fin 6) : MulAut FourTimesFourKernel where
  toFun := fourFourMatrixMap (projectionCoordinateMatrix j)
  invFun := fourFourMatrixMap (projectionCoordinateMatrixInverse j)
  left_inv := projectionCoordinateMatrix_left_inverse j
  right_inv := projectionCoordinateMatrix_right_inverse j
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change (fourFourMatrixMap (projectionCoordinateMatrix j)
        (Multiplicative.ofAdd (x.toAdd + y.toAdd))).toAdd =
      (fourFourMatrixMap (projectionCoordinateMatrix j) x).toAdd +
        (fourFourMatrixMap (projectionCoordinateMatrix j) y).toAdd
    apply Prod.ext <;> dsimp [fourFourMatrixMap] <;> ring

private theorem projectionCoordinateChange_conj (j : Fin 6) :
    MulAut.conj (projectionCoordinateChange j) (fourTimesFourAut (projectionIndex j)) =
      fourTimesFourAut 1 := by
  apply MulEquiv.ext
  intro z
  simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply]
  exact (by decide +kernel : ∀ (k : Fin 6) (x : FourTimesFourKernel),
    fourFourMatrixMap (projectionCoordinateMatrix k)
      (fourTimesFourActionMap (projectionIndex k)
        (fourFourMatrixMap (projectionCoordinateMatrixInverse k) x)) =
      fourTimesFourActionMap 1 x) j z

private theorem fourFourCyclicIndex_conjugate_or_inversion {i : Fin 16}
    (hi : fourFourCyclicIndex i) :
    i = 9 ∨ ∃ u : MulAut FourTimesFourKernel,
      MulAut.conj u (fourTimesFourAut i) = fourTimesFourAut 1 := by
  have htable : ∀ k : Fin 16, fourFourCyclicIndex k → k = 9 ∨
      ∃ j : Fin 6, projectionIndex j = k := by decide +kernel
  rcases htable i hi with h | ⟨j, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨projectionCoordinateChange j, projectionCoordinateChange_conj j⟩

/-- Re-coordinate the kernel of a marked rank-five chart and conjugate its actions. -/
theorem rank_five_action_chart_change_kernel {N P Q : Type} [Group N] [Group P] [Group Q]
    (S : GroupExtension N P Q) (x : Fin 5 → P)
    (hword : Function.Bijective (elementaryExtensionWord S x)) (u : MulAut N) :
    ∃ T : GroupExtension N P Q, T.rightHom = S.rightHom ∧
      Function.Bijective (elementaryExtensionWord T x) ∧
      ∀ p : P, T.conjAct p = MulAut.conj u (S.conjAct p) := by
  let T := changeKernel u.symm S
  let w : N × OrderedExtensionWords (Fin 5) ≃ N × OrderedExtensionWords (Fin 5) :=
    Equiv.prodCongr u.symm.toEquiv (Equiv.refl _)
  refine ⟨T, rfl, ?_, fun p => ?_⟩
  · exact show Function.Bijective ((elementaryExtensionWord S x) ∘ w) from
      hword.comp w.bijective
  · apply MulEquiv.ext
    intro a
    apply T.inl_injective
    rw [T.inl_conjAct_comm]
    change p * S.inl (u.symm a) * p⁻¹ =
      S.inl (u.symm ((MulAut.conj u) (S.conjAct p) a))
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, u.symm_apply_apply]
    exact (S.inl_conjAct_comm (e := p) (n := u.symm a)).symm

private theorem rank_five_four_four_two_cyclic_charts (P : FiniteGrp.{0})
    (hP : Nat.card P = 512) (hr : RankFiveFourFourFrattiniIndexTwo P) :
    ∃ (i : Fin 16) (S : GroupExtension FourTimesFourKernel P FourFourRankFiveQuotient) (x : Fin 5 → P),
      (i = 1 ∨ i = 9) ∧ Function.Bijective (elementaryExtensionWord S x) ∧
      S.conjAct (x 0) = fourTimesFourAut i ∧ ∀ j ≠ 0, S.conjAct (x j) = 1 := by
  obtain ⟨i, S, x, hi, hword, ha, hp⟩ := rank_five_four_four_cyclic_chart_cover P hP hr
  rcases fourFourCyclicIndex_conjugate_or_inversion hi with rfl | ⟨u, hu⟩
  · exact ⟨9, S, x, Or.inr rfl, hword, ha, hp⟩
  · obtain ⟨T, _, hTw, hact⟩ := rank_five_action_chart_change_kernel S x hword u
    refine ⟨1, T, x, Or.inl rfl, hTw, ?_, fun j hj => ?_⟩
    · rw [hact, ha, hu]
    · rw [hact, hp j hj, map_one]

end Erdos1160

/-- info: '_private.Erdos1160.FourTimesFourCyclicConjugacy.0.Erdos1160.rank_five_four_four_two_cyclic_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_five_four_four_two_cyclic_charts
