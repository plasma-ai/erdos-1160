module

public import Erdos1160.RankClassTwoQuotient
public import Erdos1160.PositiveRelationDrop
public import Erdos1160.RestrictedKernelCount
import all Erdos1160.RankClassTwoQuotient
import all Erdos1160.RankWeightedRootAggregation
import all Erdos1160.RankKernelCount

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Count descendants of the central elementary-square quotient using the
positive drop in its relation rank and one binary choice per relation. -/
theorem rank_profile_le_class_two_positive_quotient_of_bound (d k s B₀ : ℕ)
    (hQ : gWith (fun Q => Higman.HasCentralElementarySquares Q ∧ Group.rank Q = d)
      (2 ^ (d + (k + 1))) ≤ B₀) :
    gWith (fun G => Group.rank G = d ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s)
      (2 ^ (d + (k + 1) + s)) ≤ B₀ *
        2 ^ (s * ((d + 1).choose 2 + k * d) + d * s.choose 2) := by
  let R (Q : FiniteGrp.{0}) := Higman.HasCentralElementarySquares Q ∧ Group.rank Q = d
  let P (Q G : FiniteGrp.{0}) := ∃ π : G →* Q, Function.Surjective π ∧ π.ker ≤ frattini G
  let B := 2 ^ (s * ((d + 1).choose 2 + k * d) + d * s.choose 2)
  have hc := gWith_by_restricted_kernel_le R P (2 ^ (d + (k + 1))) (2 ^ (d + (k + 1) + s)) B (by
    rintro Q Q' E e ⟨π, hπ, hker⟩
    exact ⟨e.symm.toMonoidHom.comp π, e.symm.surjective.comp hπ, by
      rwa [MonoidHom.ker_comp_of_injective _ _ e.symm.injective]⟩) (by
    rintro Q hQ ⟨_, hr⟩
    obtain ⟨q, hq, hR, hrel⟩ := exists_rank_presentation d (k + 1) Q hQ hr
    have hi : q.ker.index = 2 ^ (d + (k + 1)) :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv).trans hQ
    let _ := finite_exponentTwoNormalKernels q.ker hi s
    apply (fixed_quotient_rank_classes_le_relation_kernels Q hQ q hq).trans
    simpa only [B, Nat.card_fin] using card_exponentTwoNormalKernels_singleStep_le FreeGroup.of
      (FreeGroup.closure_range_of (Fin d)) q.ker hR hi _
      (rank_relation_layer_finrank_le_of_positive_drop d k hR hrel) s)
  apply le_trans ?_ (hc.trans (Nat.mul_le_mul_right _ hQ))
  apply Higman.gWith_le_of_order_cover
  rintro G hG ⟨hr, hs⟩
  let U := exponentTwoLayer (⊤ : Subgroup G)
  let T := exponentTwoLayer U
  have hT : Nat.card T = 2 ^ s := hs
  have hquot : Nat.card (G ⧸ T) = 2 ^ (d + (k + 1)) := by
    have hi := T.index_mul_card
    rw [index_eq_card, hT, hG, pow_add] at hi
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) hi
  have hle := (exponentTwoLayer_le U).trans (exponentTwoLayer_top_le_frattini (IsPGroup.of_card hG))
  exact ⟨FiniteGrp.of (G ⧸ T), hquot, ⟨centralElementarySquares_thirdLayer_quotient G,
    (rank_eq_rank_quotient_of_le_frattini T hle).symm.trans hr⟩, QuotientGroup.mk' T,
    QuotientGroup.mk'_surjective T, (QuotientGroup.ker_mk' T).le.trans hle⟩

/-- Use the spectral bound for the central elementary-square quotient. -/
theorem rank_profile_le_class_two_positive_quotient (d k s : ℕ) :
    gWith (fun G => Group.rank G = d ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s)
      (2 ^ (d + (k + 1) + s)) ≤ Higman.classTwoKernelRankBound d (k + 1) *
        2 ^ (s * ((d + 1).choose 2 + k * d) + d * s.choose 2) :=
  rank_profile_le_class_two_positive_quotient_of_bound d k s _ (Higman.central_elementary_square_count_rank_le d (k + 1))

end Erdos1160
