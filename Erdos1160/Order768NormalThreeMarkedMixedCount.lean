module

public import Erdos1160.Order768NormalThreeMarkedMixedCover
import Erdos1160.MarkedElementarySplitChartCount
import all Erdos1160.RankFiveMixedAbelianCharts
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.CoupledNormalizedActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.Order1536RankSixMixedAbelianActionRange
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Counting the marked mixed Frattini complements at order 768

The square and swap codes retain the normalized character as one
additional label. Equal codes yield isomorphic semidirect products.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

/-- The normal-three branch with a rank-five complement whose noncentral
Frattini subgroup is cyclic of order four times cyclic of order two. -/
def HasNormalThreeWithRankFiveMixedComplement (G : FiniteGrp.{0}) : Prop :=
  ∃ N P : Subgroup G, N.Normal ∧ Nat.card N = 3 ∧ N.IsComplement' P ∧
    Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
    ¬ frattini P ≤ center P

private def HasMarkedMixedNormalThreeChart (k : Fin 5) (action : Fin 5 → MulAut MixedAbelianKernelEight)
    (G : FiniteGrp.{0}) : Prop :=
  ∃ (P : FiniteGrp.{0}) (φ : P →* MulAut (CyclicPrime 3)),
    Nonempty (G ≃* CyclicPrime 3 ⋊[φ] P) ∧
    RankFiveMarkedMixedAbelianChart P (cyclicThreeMulAutBinaryEquiv.toMonoidHom.comp φ) k action

private noncomputable def markedThreeAction (k : Fin 5)
    (m : (Fin k.val → ZMod 2) ⊕ Unit) (i : Fin 5) : MulAut (CyclicPrime 3) :=
  cyclicThreeMulAutBinaryEquiv.symm (Multiplicative.ofAdd (markedBinaryCharacterValues k m i))

private theorem order768_marked_mixed_one_active_classes_le (i : Fin 3) :
    gWith (HasMarkedMixedNormalThreeChart 1
      (rankFiveMixedOneActiveAction (mixedAbelianEightInvolutionRep i))) 768 ≤
      3 * (![2 ^ 26, 2 ^ 26, 2 ^ 30] : Fin 3 → ℕ) i := by
  classical
  let α := mixedAbelianEightInvolutionRep i
  let R := activeSwapRepresentatives α (mixedAbelianEightInvolutionRep_sq i)
  let D := ((Fin 1 → ZMod 2) ⊕ Unit) × RestrictedActiveFiveData α R
  have hcount := gWith_marked_elementary_split_codes_le (N := MixedAbelianKernelEight)
    (Q := RankFiveMixedBinaryQuotient) (K := CyclicPrime 3) (ι := Fin 5) (D := D)
    (HasMarkedMixedNormalThreeChart 1 (rankFiveMixedOneActiveAction α)) 768
    (fun _ => rankFiveMixedOneActiveAction α)
    (fun d => restrictedActiveFiveSquare d.2) (fun d => restrictedActiveFiveSwap d.2)
    (fun d => markedThreeAction 1 d.1) (by
      rintro G _ ⟨P, φ, hG, S, x, m, hbij, hker, hact, hmark⟩
      have hα : S.conjAct (x 0) = α := hact 0
      have hpassive (j : Fin 5) (hj : j ≠ 0) : S.conjAct (x j) = 1 := by
        simpa only [rankFiveMixedOneActiveAction, ite_eq_right hj] using hact j
      obtain ⟨y, hbij', hy0, hypassive, hsw, hquot⟩ :=
        exists_rank_five_normalized_elementary_lifts S x α (mixedAbelianEightInvolutionRep_sq i)
          rankFiveMixedBinaryQuotient_square hbij hα hpassive
      have hnew : S.conjAct (y 0) = α := hy0 ▸ hα
      obtain ⟨d, hsq, hswap⟩ := exists_restricted_active_five_data S y α R
        rankFiveMixedBinaryQuotient_square hnew hypassive hsw
      have hφ (z : MixedAbelianKernelEight) : φ (S.inl z) = 1 := by
        apply cyclicThreeMulAutBinaryEquiv.injective
        rw [cyclicThreeMulAutBinaryEquiv.map_one]
        exact hker z
      refine ⟨P, φ, S, y, (m, d), hG, hbij', fun j => ?_, hsq, hswap, hφ, fun j => ?_⟩
      · by_cases hj : j = 0
        · subst j
          exact hnew
        · simpa only [rankFiveMixedOneActiveAction, ite_eq_right hj] using hypassive j hj
      · rw [elementary_chart_action_eq_of_rightHom_eq S φ hφ (hquot j)]
        apply cyclicThreeMulAutBinaryEquiv.injective
        rw [markedThreeAction, cyclicThreeMulAutBinaryEquiv.apply_symm_apply]
        exact hmark j)
  have hN : Nat.card MixedAbelianKernelEight = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  let r := (![2, 2, 4] : Fin 3 → ℕ) i
  have hnorm : Nat.card (activeNorm α).ker = (![4, 4, 8] : Fin 3 → ℕ) i :=
    mixedAbelianEightInvolutionRep_norm_card i
  have hker : Nat.card (activeNorm α).ker ≤ 2 * r := by
    rw [hnorm]
    fin_cases i <;> decide +kernel
  have hf := card_fixed_automorphism_order_eight_le hN α (mixedAbelianEightInvolutionRep_ne_one i)
  have hr := card_activeSwapRepresentatives_of_norm_ker_le α (mixedAbelianEightInvolutionRep_ne_one i)
    (mixedAbelianEightInvolutionRep_sq i) r hker
  have hp := (card_restrictedActivePair_le α R).trans
    ((Nat.mul_le_mul hr hf).trans_eq (mul_comm r 4))
  have hdata := card_restrictedActiveFiveData_le α R 4 (4 * r) hf hp
  have hsize : Nat.card D ≤ 3 * (![2 ^ 26, 2 ^ 26, 2 ^ 30] : Fin 3 → ℕ) i := by
    rw [show Nat.card D = Nat.card ((Fin 1 → ZMod 2) ⊕ Unit) * Nat.card (RestrictedActiveFiveData α R)
      from Nat.card_prod _ _, card_rank_five_marked_mixed_abelian_labels.1]
    apply Nat.mul_le_mul_left
    refine hdata.trans ?_
    fin_cases i <;> decide +kernel
  exact hcount.trans hsize

private theorem order768_marked_mixed_two_active_classes_le :
    gWith (HasMarkedMixedNormalThreeChart 2 rankFiveMixedTwoActiveAction) 768 ≤ 5 * 2 ^ 28 := by
  classical
  let W := ((i : Fin 5) → rankFiveMixedTwoActiveSquare i) ×
    ((p : ElementarySwapPosition (Fin 5)) → rankFiveMixedTwoActiveSwap p)
  let D := ((Fin 2 → ZMod 2) ⊕ Unit) × W
  have hcount := gWith_marked_elementary_split_codes_le (N := MixedAbelianKernelEight)
    (Q := RankFiveMixedBinaryQuotient) (K := CyclicPrime 3) (ι := Fin 5) (D := D)
    (HasMarkedMixedNormalThreeChart 2 rankFiveMixedTwoActiveAction) 768
    (fun _ => rankFiveMixedTwoActiveDataAction) (fun d i => (d.2.1 i).val)
    (fun d p => (d.2.2 p).val) (fun d => markedThreeAction 2 d.1) (by
      rintro G _ ⟨P, φ, hG, S, x, m, hbij, hker, hact, hmark⟩
      have hα : S.conjAct (x 0) = mixedAbelianEightAut 4 := hact 0
      have hβ : S.conjAct (x 1) = mixedAbelianEightAut 2 := hact 1
      have hpassive (i : Fin 5) (hi₀ : i ≠ 0) (hi₁ : i ≠ 1) : S.conjAct (x i) = 1 := by
        simpa only [rankFiveMixedTwoActiveAction, ite_eq_right hi₀, ite_eq_right hi₁] using hact i
      obtain ⟨y, hbij', hquot, hact', hsq, hswap⟩ :=
        exists_rank_five_mixed_two_active_chart_data S x hbij hα hβ hpassive
      choose a ha using hsq
      choose b hb using hswap
      have hφ (z : MixedAbelianKernelEight) : φ (S.inl z) = 1 := by
        apply cyclicThreeMulAutBinaryEquiv.injective
        rw [cyclicThreeMulAutBinaryEquiv.map_one]
        exact hker z
      refine ⟨P, φ, S, y, (m, a, b), hG, hbij', hact', ha, hb, hφ, fun j => ?_⟩
      rw [elementary_chart_action_eq_of_rightHom_eq S φ hφ (hquot j)]
      apply cyclicThreeMulAutBinaryEquiv.injective
      rw [markedThreeAction, cyclicThreeMulAutBinaryEquiv.apply_symm_apply]
      exact hmark j)
  have hsize : Nat.card D ≤ 5 * 2 ^ 28 := by
    change Nat.card (((Fin 2 → ZMod 2) ⊕ Unit) × W) ≤ _
    rw [Nat.card_prod, card_rank_five_marked_mixed_abelian_labels.2]
    apply Nat.mul_le_mul_left
    unfold W
    rw [Nat.card_prod, Nat.card_pi, Nat.card_pi]
    exact rankFiveMixedTwoActive_data_bound
  exact hcount.trans hsize

/-- The rank-five mixed Frattini branch of the normal-three family has at
most 4,764,729,344 isomorphism classes at order 768. -/
theorem order768_normal_three_rank_five_mixed_complement_classes_le :
    gWith HasNormalThreeWithRankFiveMixedComplement 768 ≤ 4764729344 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasMarkedMixedNormalThreeChart 1 (rankFiveMixedOneActiveAction (mixedAbelianEightInvolutionRep 1)),
      HasMarkedMixedNormalThreeChart 1 (rankFiveMixedOneActiveAction (mixedAbelianEightInvolutionRep 2)),
      HasMarkedMixedNormalThreeChart 2 rankFiveMixedTwoActiveAction]
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 768)
    (P := HasNormalThreeWithRankFiveMixedComplement) (by
      rintro G hG ⟨N, P, hNor, hN, hP, hr, hK, hn⟩
      let : N.Normal := hNor
      obtain ⟨φ, hsplit, hchart | hchart⟩ :=
        order768_normal_three_marked_mixed_frattini_cover hG N hN P hP hr hK hn
      · obtain ⟨i, hi⟩ := hchart
        fin_cases i
        · exact ⟨0, FiniteGrp.of P, φ, hsplit, hi⟩
        · exact ⟨1, FiniteGrp.of P, φ, hsplit, hi⟩
      · exact ⟨2, FiniteGrp.of P, φ, hsplit, hchart⟩)
  rw [Fin.sum_univ_succ, Fin.sum_univ_two] at hcover
  exact hcover.trans ((Nat.add_le_add (order768_marked_mixed_one_active_classes_le 1)
    (Nat.add_le_add (order768_marked_mixed_one_active_classes_le 2)
      order768_marked_mixed_two_active_classes_le)).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.order768_normal_three_rank_five_mixed_complement_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order768_normal_three_rank_five_mixed_complement_classes_le
