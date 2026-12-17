module

public import Erdos1160.RankFourFirstChildWeighted
public import Erdos1160.Order512RankFourCount
import all Erdos1160.Order512RankFourMixedCertificateCount
import all Erdos1160.ExponentTwoLayerChainCoverage
import all Erdos1160.ExponentTwoLayerChains
import all Erdos1160.RankWeightedRootAggregation

/-!
# Rank-four descendant weights above order 128

The first index-two children of an order-64 relation subgroup can have
different relation-layer dimensions. The weight for each child uses its
own dimension for the remaining central steps. At order 1024 there are three such steps.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The allowance for the remaining index-two steps at a marked rank-four child. -/
def rankFourDepthWeight (t μ : ℕ) : ℕ := 2 ^ (t * μ + 4 * t.choose 2)

/-- Sum the descendant charges across actual first children of the marked root. -/
noncomputable def rankFourFirstChildDepthBudget (t : ℕ) {G : Type*} [Group G] (R : Subgroup G)
    [R.Normal] [R.FiniteIndex] [Group.FG G] : ℕ :=
  let : Finite (ExponentTwoLayerChild R 1) := finite_rankFourFirstChildren R
  let : Fintype (ExponentTwoLayerChild R 1) := Fintype.ofFinite _
  ∑ N : ExponentTwoLayerChild R 1,
    let : N.1.1.Normal := exponentTwoIntermediate_normal R N.1
    rankFourDepthWeight t (Module.finrank (ZMod 2) (ExponentTwoLayerSpace N.1.1))

private theorem card_rank_four_kernels_le_first_child_depth_budget (t : ℕ)
    {G : Type*} [Group G] [Group.FG G] {J : Type*} [Finite J] (hJ : Nat.card J = 4)
    (x : J → G) (hx : closure (Set.range x) = ⊤) (R : Subgroup G) [R.Normal]
    [R.FiniteIndex] (hR : R.index = 2 ^ 6) (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) :
    Nat.card {N : Subgroup G // N.Normal ∧ N ≤ R ∧ N.relIndex R = 2 ^ (t + 1)} ≤
      rankFourFirstChildDepthBudget t R := by
  classical
  let e := exponentTwoNormalKernelsEmbedding R hR (t + 1)
  let : Finite (ExponentTwoLayerChild R 1) := finite_rankFourFirstChildren R
  let : Fintype (ExponentTwoLayerChild R 1) := Fintype.ofFinite _
  let : ∀ N : ExponentTwoLayerChild R 1, Finite (ExponentTwoLayerChains (List.replicate t 1) N.1.1) :=
    fun N => by
      let : N.1.1.Normal := exponentTwoIntermediate_normal R N.1
      let : N.1.1.FiniteIndex := exponentTwoLayerChild_finiteIndex N
      exact finite_exponentTwoLayerChains (List.replicate t 1) N.1.1
  let : Finite (ExponentTwoLayerChains (1 :: List.replicate t 1) R) :=
    finite_exponentTwoLayerChains (1 :: List.replicate t 1) R
  let : Finite (ExponentTwoLayerChains (List.replicate (t + 1) 1) R) :=
    finite_exponentTwoLayerChains _ R
  have htail (N : ExponentTwoLayerChild R 1) :
      let : N.1.1.Normal := exponentTwoIntermediate_normal R N.1
      Nat.card (ExponentTwoLayerChains (List.replicate t 1) N.1.1) ≤
        rankFourDepthWeight t (Module.finrank (ZMod 2) (ExponentTwoLayerSpace N.1.1)) := by
    let : N.1.1.Normal := exponentTwoIntermediate_normal R N.1
    let : N.1.1.FiniteIndex := exponentTwoLayerChild_finiteIndex N
    have h := card_exponentTwoLayerSingleStepChains_le x hx t N.1.1
      (N.1.2.2.trans hPhi) _ le_rfl
    simpa only [rankFourDepthWeight, hJ] using h
  calc
    _ ≤ Nat.card (ExponentTwoLayerChains (1 :: List.replicate t 1) R) :=
      by simpa only [List.replicate_succ] using Nat.card_le_card_of_injective e e.injective
    _ = ∑ N : ExponentTwoLayerChild R 1, Nat.card (ExponentTwoLayerChains (List.replicate t 1) N.1.1) :=
      Nat.card_sigma
    _ ≤ _ := sum_le_sum fun N _ => htail N

/-- It suffices to certify the weighted dimensions on the first central
Frattini extensions of the marked order-64 quotient representatives. -/
theorem rank_four_le_weighted_first_children_at_depth (t : ℕ)
    {I : Type*} [Fintype I]
    (Q : I → FiniteGrp.{0}) (hQ : ∀ i, Nat.card (Q i) = 64)
    (hQr : ∀ i, Group.rank (Q i) = 4) (J : I → Type) [∀ i, Finite (J i)]
    (hJ : ∀ i, Nat.card (J i) = 4)
    (q : ∀ i, FreeGroup (J i) →* Q i) (hq : ∀ i, Function.Surjective (q i))
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 64 → Group.rank G = 4 →
      ∃ i, Nonempty (G ≃* Q i)) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) (2 ^ (6 + (t + 1))) ≤
      ∑ i, rankFourFirstChildDepthBudget t (q i).ker := by
  refine (fixed_rank_groups_le_marked_root_sum (a := 6) (t := t + 1)
    (by decide : 4 ≤ 6) Q hQ J q hq hcover).trans ?_
  apply sum_le_sum
  intro i _
  have hRi : (q i).ker.index = 2 ^ 6 :=
    (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (q i) (hq i)).toEquiv).trans (hQ i)
  have hPhi := free_ker_le_exponentTwoLayer_of_rank (a := 6) (hJ i) (Q i) (hQ i : Nat.card (Q i) = 2 ^ 6) (hQr i) (q i) (hq i)
  exact card_rank_four_kernels_le_first_child_depth_budget t (hJ i) FreeGroup.of
    (FreeGroup.closure_range_of (J i)) (q i).ker hRi hPhi

/-- The remaining three-step allowance for one marked order-64 relation subgroup. -/
noncomputable def order1024RankFourFirstChildBudget {G : Type*} [Group G] (R : Subgroup G)
    [R.Normal] [R.FiniteIndex] [Group.FG G] : ℕ := rankFourFirstChildDepthBudget 3 R

/-- It suffices to certify the weighted dimensions on the first central
Frattini extensions of the marked order-64 quotient representatives. -/
theorem order1024_rank_four_le_weighted_first_children
    {I : Type*} [Fintype I]
    (Q : I → FiniteGrp.{0}) (hQ : ∀ i, Nat.card (Q i) = 64)
    (hQr : ∀ i, Group.rank (Q i) = 4) (J : I → Type) [∀ i, Finite (J i)]
    (hJ : ∀ i, Nat.card (J i) = 4)
    (q : ∀ i, FreeGroup (J i) →* Q i) (hq : ∀ i, Function.Surjective (q i))
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 64 → Group.rank G = 4 →
      ∃ i, Nonempty (G ≃* Q i)) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 1024 ≤
      ∑ i, order1024RankFourFirstChildBudget (q i).ker :=
  rank_four_le_weighted_first_children_at_depth 3 Q hQ hQr J hJ q hq hcover

set_option maxRecDepth 16000 in
/-- Each checked representative has exactly four marked generators. -/
theorem rankFour64Representative_rank (j : Fin 68) : (rankFour64Representative j).rank = 4 := by
  revert j
  decide +kernel

/-- The checked marking on a representative of the order-64 rank-four quotient classes. -/
noncomputable def rankFour64MarkedWords (j : Fin 68)
    (h : IsCentralTwoCocycle (order64DecodedCocycle (rankFour64Representative j).parentIndex
      (rankFour64Representative j).parentRoot)) :
    CentralTwoGeneratorWords ((rankFour64Representative j).RootModel h) (Fin 4) :=
  (rankFour64Representative j).rankFourCheckedWords (rankFour64RepresentativePivots_checked j)
    (rankFour64Representative_rank j) h

/-- The sum of certified first-child weights at the sixty-eight marked
order-64 representatives bounds the entire rank-four count at the specified depth. -/
theorem rank_four_le_of_root_budgets_at_depth (t : ℕ) (B : Fin 68 → ℕ)
    (hB : ∀ (j : Fin 68) (h : IsCentralTwoCocycle (order64DecodedCocycle
        (rankFour64Representative j).parentIndex (rankFour64Representative j).parentRoot)),
      rankFourFirstChildDepthBudget t (FreeGroup.lift (rankFour64MarkedWords j h).generator).ker ≤ B j) :
    gWith (fun G => Group.rank G = 4) (2 ^ (6 + (t + 1))) ≤ ∑ j, B j := by
  classical
  let w (j : ValidRankedRep) : CentralTwoGeneratorWords (RepGroup j) (Fin 4) :=
    rankFour64MarkedWords j.val j.property.choose
  let q (j : ValidRankedRep) : FreeGroup (Fin 4) →* RepGroup j := FreeGroup.lift (w j).generator
  have hq (j : ValidRankedRep) : Function.Surjective (q j) := by
    intro x
    refine ⟨(((w j).word x).map FreeGroup.of).prod, ?_⟩
    have hgen : (q j : FreeGroup (Fin 4) → RepGroup j) ∘ FreeGroup.of = (w j).generator :=
      funext fun _ => FreeGroup.lift_apply_of
    rw [map_list_prod, List.map_map, hgen, (w j).prod_word]
  have hcard (j : ValidRankedRep) : Nat.card (RepGroup j) = 64 := by
    change Nat.card (OrderSixtyFourParent (rankFour64Representative j.val).parentIndex × ZMod 2) = 64
    rw [Nat.card_prod, Nat.card_congr (order64ParentEquiv _), Nat.card_fin, Nat.card_zmod]
  have hr (j : ValidRankedRep) : Group.rank (RepGroup j) = 4 := j.property.choose_spec
  have hcover := rank_four_representatives_cover order64RankFourRootIsochecked_or_same
  have hclasses := rank_four_le_weighted_first_children_at_depth t RepGroup hcard hr
    (fun _ => Fin 4) (fun _ => Nat.card_fin _) q hq hcover
  refine hclasses.trans ?_
  calc
    _ ≤ ∑ j : ValidRankedRep, B j.val := sum_le_sum fun j _ => hB j.val j.property.choose
    _ = ∑ j ∈ (univ : Finset ValidRankedRep).image Subtype.val, B j :=
      (sum_image (s := (univ : Finset ValidRankedRep)) (f := B) Subtype.val_injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

/-- The sum of certified first-child weights at the sixty-eight marked
order-64 representatives bounds the entire rank-four order-1024 count. -/
theorem order1024_rank_four_le_of_root_budgets (B : Fin 68 → ℕ)
    (hB : ∀ (j : Fin 68) (h : IsCentralTwoCocycle (order64DecodedCocycle
        (rankFour64Representative j).parentIndex (rankFour64Representative j).parentRoot)),
      order1024RankFourFirstChildBudget (FreeGroup.lift (rankFour64MarkedWords j h).generator).ker ≤ B j) :
    gWith (fun G => Group.rank G = 4) 1024 ≤ ∑ j, B j :=
  rank_four_le_of_root_budgets_at_depth 3 B hB

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_four_le_weighted_first_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_four_le_weighted_first_children

/-- info: 'Erdos1160.order1024_rank_four_le_of_root_budgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_four_le_of_root_budgets
