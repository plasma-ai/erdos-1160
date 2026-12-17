module

public import Erdos1160.SparseSquareBasisCatalogue
public import Erdos1160.FrattiniThirdLayerParentLift
import all Erdos1160.RankClassTwoQuotient
import all Erdos1160.RankClassTwoPositiveQuotient
import all Erdos1160.RankKernelCount
import all Erdos1160.RankWeightedRootAggregation
import Erdos1160.FrattiniIndexTwoExtensionCount
import Erdos1160.OrderSixtyFourFrattiniInverters

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Rank-five groups whose third-layer quotient has order 1024 can use
the sparse square catalogue whenever no maximal subgroup preserves the Frattini subgroup. -/
theorem rank_five_sparse_descendants_le (s : ℕ) :
    gWith (fun G => Group.rank G = 5 ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s ∧
      NoSameFrattiniParent G) (2 ^ (10 + s)) ≤ 2 ^ (20 + (s * 35 + 5 * s.choose 2)) := by
  let R (Q : FiniteGrp.{0}) := Higman.HasCentralElementarySquares Q ∧ Group.rank Q = 5 ∧
    NoSameFrattiniParent Q
  let P (Q G : FiniteGrp.{0}) := ∃ π : G →* Q, Function.Surjective π ∧ π.ker ≤ frattini G
  have hc := gWith_by_restricted_kernel_le R P 1024 (2 ^ (10 + s)) (2 ^ (s * 35 + 5 * s.choose 2)) (by
    rintro Q Q' E e ⟨π, hπ, hker⟩
    exact ⟨e.symm.toMonoidHom.comp π, e.symm.surjective.comp hπ, by
      rwa [MonoidHom.ker_comp_of_injective _ _ e.symm.injective]⟩) (by
    rintro Q hQ ⟨_, hr, _⟩
    obtain ⟨q, hq, hR, hrel⟩ := exists_rank_presentation 5 (4 + 1) Q hQ hr
    have hi : q.ker.index = 2 ^ (5 + (4 + 1)) :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv).trans hQ
    let _ := finite_exponentTwoNormalKernels q.ker hi s
    apply (fixed_quotient_rank_classes_le_relation_kernels (a := 10) (t := s) Q hQ q hq).trans
    exact (card_exponentTwoNormalKernels_singleStep_le FreeGroup.of
      (FreeGroup.closure_range_of (Fin 5)) q.ker hR hi _
      (rank_relation_layer_finrank_le_of_positive_drop 5 4 hR hrel) s).trans_eq (by
        rw [Nat.card_fin]; rfl))
  have hQ : gWith R 1024 ≤ 2 ^ 20 := sparse_square_quotient_classes_le
  apply le_trans ?_ ((hc.trans (Nat.mul_le_mul_right _ hQ)).trans_eq (by rw [← pow_add]))
  apply Higman.gWith_le_of_order_cover
  rintro G hG ⟨hr, hs, hn⟩
  let hp := IsPGroup.of_card (p := 2) (n := 10 + s) hG
  let U := exponentTwoLayer (⊤ : Subgroup G)
  let T := exponentTwoLayer U
  have ht : Nat.card T = 2 ^ s := hs
  have hquot : Nat.card (G ⧸ T) = 1024 := by
    have hi := T.index_mul_card
    rw [index_eq_card, ht, hG, pow_add] at hi
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) hi
  have hle := (exponentTwoLayer_le U).trans (exponentTwoLayer_top_le_frattini hp)
  have hT : T = exponentTwoLayer (frattini G) := congrArg exponentTwoLayer (exponentTwoLayer_top_eq_frattini hp)
  have hnp : NoSameFrattiniParent (G ⧸ T) := by
    intro J hj he
    obtain ⟨H,hi,hm⟩ := exists_frattini_parent_of_third_layer_quotient hp T hT J hj he
    exact hn H hi hm
  exact ⟨FiniteGrp.of (G ⧸ T), hquot, ⟨centralElementarySquares_thirdLayer_quotient G,
    (rank_eq_rank_quotient_of_le_frattini T hle).symm.trans hr, hnp⟩, QuotientGroup.mk' T,
    QuotientGroup.mk'_surjective T, (QuotientGroup.ker_mk' T).le.trans hle⟩

end Erdos1160
