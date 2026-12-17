module

public import Erdos1160.HigmanClassTwoEffectiveContribution
public import Erdos1160.RankTwoGroup

@[expose] public section

open Finset Subgroup

namespace Erdos1160.Higman

private theorem rank_HG_of_spans {d k : ℕ} {b : Idx d → Fin k → ZMod 2} (hb : Spans b) :
    Group.rank (HG b) = d := by
  let F := HG b
  let P := Multiplicative (Fin d → ZMod 2)
  let q : F →* P := {
    toFun := fun x => Multiplicative.ofAdd x.v
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hq : Function.Surjective q := fun x => ⟨⟨Multiplicative.toAdd x, 0⟩, rfl⟩
  let R := exponentTwoLayer (⊤ : Subgroup F)
  have hR : R = q.ker := by
    apply le_antisymm
    · exact exponentTwoLayer_top_le_ker q
        (fun _ _ => mul_comm _ _)
        (fun x => by
          apply Multiplicative.toAdd.injective
          funext i
          change ((2 : ℕ) • Multiplicative.toAdd (q x)) i = 0
          rw [two_nsmul]
          exact CharTwo.add_self_eq_zero _)
    · have hsq : closure (Set.range fun g : F => g ^ 2) ≤ R := by
        apply (closure_le R).mpr
        rintro _ ⟨x, rfl⟩
        exact square_mem_exponentTwoLayer (mem_top x)
      intro x hx
      exact hsq ((mem_square_closure_HG_iff hb x).2
        (Multiplicative.ofAdd.injective (show Multiplicative.ofAdd x.v = 1 from hx)))
  have hp : IsPGroup 2 F := IsPGroup.of_card (card_HG b)
  have hindex := index_exponentTwoLayer_top_of_isPGroup hp
  rw [show exponentTwoLayer (⊤ : Subgroup F) = R from rfl, hR, index_ker,
    MonoidHom.range_eq_top.mpr hq, Nat.card_congr (Subgroup.topEquiv.toEquiv)] at hindex
  have hc : Nat.card P = 2 ^ d := by simp [P]
  rw [hc] at hindex
  exact (Nat.pow_right_injective (by decide : 1 < 2) hindex).symm

/-- Restrict the central elementary square count to a single generator rank. -/
theorem central_elementary_square_count_rank_le_split_bound (d k : ℕ) :
    gWith (fun G => HasCentralElementarySquares G ∧ Group.rank G = d) (2 ^ (d + k)) ≤
      quadraticKernelSumBound d k / glCard d := by
  classical
  have hcover :
      classesWith (fun G => HasCentralElementarySquares G ∧ Group.rank G = d) (2 ^ (d + k)) ⊆
        ↑((spanning d k).image (hclass d k)) := by
    rintro _ ⟨G, ⟨hG, ⟨hc, hs⟩, hr⟩, rfl⟩
    obtain ⟨d', k', b, hb, ⟨e⟩⟩ := exists_spanning_higman_of_central_squares hc hs
    have hd : d' = d := (rank_HG_of_spans hb).symm.trans ((Group.rank_congr e).trans hr)
    subst d'
    have hcard : 2 ^ (d + k') = 2 ^ (d + k) := (card_HG b).symm.trans
      ((Nat.card_congr e.toEquiv).trans hG)
    have hk : k' = k := by
      have h := Nat.pow_right_injective (by decide : 1 < 2) hcard
      omega
    subst k'
    exact mem_coe.mpr (mem_image.mpr ⟨b, by simpa [spanning] using hb, (cls_eq_iff _ _).2 ⟨e⟩⟩)
  have hcount : #((spanning d k).image (hclass d k)) =
      quadraticInvariantKernelSum d k / glCard d := by
    rw [← spanning_classes_mul_glCard_eq_invariantKernelSum]
    let : Finite (AddAut (Fin d → ZMod 2)) := finite_addAut d
    have hpos : 0 < glCard d := (card_addAut_eq_glCard d) ▸ Nat.card_pos
    exact (Nat.mul_div_cancel _ hpos).symm
  calc
    _ ≤ (↑((spanning d k).image (hclass d k)) : Set _).ncard :=
      Set.ncard_le_ncard hcover (Finset.finite_toSet _)
    _ = quadraticInvariantKernelSum d k / glCard d := by rw [Set.ncard_coe_finset, hcount]
    _ ≤ _ := Nat.div_le_div_right (quadraticInvariantKernelSum_le_split_bound d k)

/-- The computable bound on the rank stratum with square subgroup of order `2^k`. -/
def classTwoKernelRankBound (d k : ℕ) : ℕ :=
      ((gaussProduct (d * (d + 1) / 2) k) + ∑ f : Fin d,
        let s := max f.val ((d - f.val) / 2)
        let strata := min (glCard d) (gaussProduct d f * (2 ^ (f * (d - f)) * glCard (d - f)))
        let kernels := min (gaussProduct (d * (d + 1) / 2) k) (2 ^ (k * (d * (s + 1) / 2)))
        strata * kernels) / glCard d

/-- Bound each rank stratum using the evaluable form of the Burnside sum. -/
theorem central_elementary_square_count_rank_le (d k : ℕ) :
    gWith (fun G => HasCentralElementarySquares G ∧ Group.rank G = d) (2 ^ (d + k)) ≤
      classTwoKernelRankBound d k := by
  apply (central_elementary_square_count_rank_le_split_bound d k).trans
  unfold classTwoKernelRankBound
  unfold quadraticKernelSumBound quadraticNonidentityKernelBound
  simp only [gaussProduct_eq_gaussCard]
  apply Nat.div_le_div_right
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro f _
  apply Nat.mul_le_mul_left
  exact min_le_min_left _ (min_le_right _ _)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.central_elementary_square_count_rank_le_split_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_elementary_square_count_rank_le_split_bound
