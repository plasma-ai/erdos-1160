module

public import Erdos1160.RankWeightedRootAggregation
import all Erdos1160.ExponentTwoLayerChainCoverage
import all Erdos1160.ExponentTwoLayerChains
import all Erdos1160.RankWeightedRootAggregation

/-!
# Weighting the first central Frattini step at rank four

The first index-two children of an order-64 relation subgroup can have
different relations-layer dimensions. Using those dimensions for the two
remaining index-two steps keeps the savings from the first step.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The possible first binary children of a finitely generated relation subgroup are finite. -/
theorem finite_rankFourFirstChildren {G : Type*} [Group G] (R : Subgroup G)
    [R.Normal] [Group.FG R] : Finite (ExponentTwoLayerChild R 1) :=
  finite_exponentTwoLayerChild R 1

/-- The remaining two-step allowance for one marked order-64 relation subgroup. -/
noncomputable def rankFourFirstChildBudget {G : Type*} [Group G] (R : Subgroup G)
    [R.Normal] [R.FiniteIndex] [Group.FG G] : ℕ :=
  let : Finite (ExponentTwoLayerChild R 1) := finite_rankFourFirstChildren R
  let : Fintype (ExponentTwoLayerChild R 1) := Fintype.ofFinite _
  ∑ N : ExponentTwoLayerChild R 1,
    let : N.1.1.Normal := exponentTwoIntermediate_normal R N.1
    2 ^ (2 * Module.finrank (ZMod 2) (ExponentTwoLayerSpace N.1.1) + 4)

private theorem card_rank_four_kernels_le_first_child_budget
    {G : Type*} [Group G] [Group.FG G] {J : Type*} [Finite J] (hJ : Nat.card J = 4)
    (x : J → G) (hx : closure (Set.range x) = ⊤) (R : Subgroup G) [R.Normal]
    [R.FiniteIndex] (hR : R.index = 2 ^ 6) (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) :
    Nat.card {N : Subgroup G // N.Normal ∧ N ≤ R ∧ N.relIndex R = 2 ^ 3} ≤
      rankFourFirstChildBudget R := by
  classical
  let e := exponentTwoNormalKernelsEmbedding R hR 3
  let : Finite (ExponentTwoLayerChild R 1) := finite_rankFourFirstChildren R
  let : Fintype (ExponentTwoLayerChild R 1) := Fintype.ofFinite _
  let : ∀ N : ExponentTwoLayerChild R 1, Finite (ExponentTwoLayerChains [1, 1] N.1.1) :=
    fun N => by
      let : N.1.1.Normal := exponentTwoIntermediate_normal R N.1
      let : N.1.1.FiniteIndex := exponentTwoLayerChild_finiteIndex N
      exact finite_exponentTwoLayerChains [1, 1] N.1.1
  let : Finite (ExponentTwoLayerChains [1, 1, 1] R) := finite_exponentTwoLayerChains [1, 1, 1] R
  have htail (N : ExponentTwoLayerChild R 1) :
      let : N.1.1.Normal := exponentTwoIntermediate_normal R N.1
      Nat.card (ExponentTwoLayerChains [1, 1] N.1.1) ≤
        2 ^ (2 * Module.finrank (ZMod 2) (ExponentTwoLayerSpace N.1.1) + 4) := by
    let : N.1.1.Normal := exponentTwoIntermediate_normal R N.1
    let : N.1.1.FiniteIndex := exponentTwoLayerChild_finiteIndex N
    have h := card_exponentTwoLayerSingleStepChains_le x hx 2 N.1.1
      (N.1.2.2.trans hPhi) _ le_rfl
    simpa only [List.replicate_succ, List.replicate_zero, hJ,
      show (2 : ℕ).choose 2 = 1 by decide, mul_one] using h
  calc
    _ ≤ Nat.card (ExponentTwoLayerChains [1, 1, 1] R) :=
      Nat.card_le_card_of_injective e e.injective
    _ = ∑ N : ExponentTwoLayerChild R 1, Nat.card (ExponentTwoLayerChains [1, 1] N.1.1) :=
      Nat.card_sigma
    _ ≤ _ := sum_le_sum fun N _ => htail N

/-- It suffices to certify the weighted dimensions on the first central
Frattini extensions of the marked order-64 quotient representatives. -/
theorem order512_rank_four_le_weighted_first_children
    {I : Type*} [Fintype I]
    (Q : I → FiniteGrp.{0}) (hQ : ∀ i, Nat.card (Q i) = 64)
    (hQr : ∀ i, Group.rank (Q i) = 4) (J : I → Type) [∀ i, Finite (J i)]
    (hJ : ∀ i, Nat.card (J i) = 4)
    (q : ∀ i, FreeGroup (J i) →* Q i) (hq : ∀ i, Function.Surjective (q i))
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 64 → Group.rank G = 4 →
      ∃ i, Nonempty (G ≃* Q i)) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 512 ≤
      ∑ i, rankFourFirstChildBudget (q i).ker := by
  refine (fixed_rank_groups_le_marked_root_sum (a := 6) (t := 3)
    (by decide : 4 ≤ 6) Q hQ J q hq hcover).trans ?_
  apply sum_le_sum
  intro i _
  have hRi : (q i).ker.index = 2 ^ 6 :=
    (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (q i) (hq i)).toEquiv).trans (hQ i)
  have hPhi := free_ker_le_exponentTwoLayer_of_rank (a := 6) (hJ i) (Q i) (hQ i : Nat.card (Q i) = 2 ^ 6) (hQr i) (q i) (hq i)
  exact card_rank_four_kernels_le_first_child_budget (hJ i) FreeGroup.of
    (FreeGroup.closure_range_of (J i)) (q i).ker hRi hPhi

end Erdos1160

/-- info: 'Erdos1160.order512_rank_four_le_weighted_first_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_four_le_weighted_first_children
