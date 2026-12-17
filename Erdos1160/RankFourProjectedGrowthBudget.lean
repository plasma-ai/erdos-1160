module

public import Erdos1160.CentralTwoMarkedGrowth
public import Erdos1160.RankFourFirstChildAssignments

/-!
# Weight bounds from vanishing marked relations

A central square root forces zero growth. Otherwise, the remaining
relative squares and commutators bound the growth in the first step.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

variable {Q : Type} [Group Q] [Finite Q]

private theorem rank_four_marked_child_surjective
    (g : Fin 4 → Q) (q : FreeGroup (Fin 4) →* Q) (hq : Function.Surjective q)
    (N : ExponentTwoLayerChild q.ker 1) (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c)
    (hker : N.1.1 = (markedCentralTwoLift g c hc).ker) :
    Function.Surjective (markedCentralTwoLift g c hc) := by
  let f := markedCentralTwoLift g c hc
  apply MonoidHom.range_eq_top.mp
  apply f.range.eq_top_of_card_eq
  rw [← index_ker, ← hker, ← relIndex_mul_index N.1.2.2, N.2]
  have hqcard : q.ker.index = Nat.card Q := by
    rw [index_ker, MonoidHom.range_eq_top.mpr hq, Subgroup.card_top]
  change 2 ^ 1 * q.ker.index = Nat.card (Q × ZMod 2)
  rw [hqcard, Nat.card_prod, Nat.card_zmod, pow_one, mul_comm]

private theorem exponentTwoLayerSpace_finrank_congr {G : Type*} [Group G]
    {R S : Subgroup G} [R.Normal] [S.Normal] (h : R = S) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) =
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace S) := by
  subst S
  rfl

/-- A computed set of vanishing coordinates bounds the contribution
of every marked first relation child. -/
theorem rankFourFirstChildBudget_le_projected_weights {A : Type} [DecidableEq A]
    (w : CentralTwoGeneratorWords Q (Fin 4)) (hQ : IsPGroup 2 Q)
    (hPhi : (FreeGroup.lift w.generator).ker ≤ exponentTwoLayer ⊤)
    (mu : ℕ) (hmu : Module.finrank (ZMod 2)
      (ExponentTwoLayerSpace (FreeGroup.lift w.generator).ker) ≤ mu)
    (assign : (Q → Q → ZMod 2) → A) (s : Finset A)
    (zeroGrowth : A → Bool) (keep : A → Finset (Option (Fin 4)))
    (hinj : Set.InjOn assign {c | IsCentralTwoCocycle c ∧ w.ColumnsNormalized c})
    (hmem : ∀ c, IsCentralTwoCocycle c → w.ColumnsNormalized c → c ≠ 0 → assign c ∈ s)
    (hzero : ∀ c, IsCentralTwoCocycle c → w.ColumnsNormalized c → zeroGrowth (assign c) = true →
      HasCentralLineSquareRoot c)
    (hkeep : ∀ c, IsCentralTwoCocycle c → w.ColumnsNormalized c → ∀ j ∉ keep (assign c),
      match j with
      | none => MarkedRelativeSquareVanishes w.generator c
      | some i => MarkedRelativeCommutatorVanishes w.generator c i) :
    rankFourFirstChildBudget (FreeGroup.lift w.generator).ker ≤ ∑ a ∈ s,
      2 ^ (2 * (if zeroGrowth a then mu else mu + ((keep a).card - 1)) + 4) := by
  apply rankFourFirstChildBudget_le_assignment_sum w assign s _ hinj hmem
  intro N c hc hn _ hker
  let q := FreeGroup.lift w.generator
  let f := markedCentralTwoLift w.generator c hc
  have hq : Function.Surjective q := by
    intro x
    refine ⟨((w.word x).map FreeGroup.of).prod, ?_⟩
    have hgen : (q : FreeGroup (Fin 4) → Q) ∘ FreeGroup.of = w.generator :=
      funext fun _ => FreeGroup.lift_apply_of
    rw [map_list_prod, List.map_map, hgen, w.prod_word]
  have hk : N.1.1 = f.ker := hker
  have hf := rank_four_marked_child_surjective w.generator q hq N c hc hk
  have hNR : f.ker ≤ q.ker := hk ▸ N.1.2.2
  have hRN : exponentTwoLayer q.ker ≤ f.ker := hk ▸ N.1.2.1
  have hindex : f.ker.relIndex q.ker = 2 := hk ▸ N.2
  have hdim : Module.finrank (ZMod 2) (ExponentTwoLayerSpace f.ker) ≤
      if zeroGrowth (assign c) then mu else mu + ((keep (assign c)).card - 1) := by
    split
    · rename_i h
      exact (marked_central_two_growth_le_zero_of_central_line_square _ _ hc hf hNR hRN
        hPhi hindex (hzero c hc hn h)).trans hmu
    · have h := marked_central_two_growth_le_of_retained_coordinates _ _ hc hf hQ hq hNR hRN
        hPhi hindex (keep (assign c)) (hkeep c hc hn)
      change Module.finrank (ZMod 2) (ExponentTwoLayerSpace f.ker) + 1 ≤
        Module.finrank (ZMod 2) (ExponentTwoLayerSpace q.ker) + (keep (assign c)).card at h
      change Module.finrank (ZMod 2) (ExponentTwoLayerSpace q.ker) ≤ mu at hmu
      omega
  apply Nat.pow_le_pow_right (by decide)
  let : N.1.1.Normal := exponentTwoIntermediate_normal _ N.1
  have hdim_eq := exponentTwoLayerSpace_finrank_congr hk
  omega

end Erdos1160

/-- info: 'Erdos1160.rankFourFirstChildBudget_le_projected_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankFourFirstChildBudget_le_projected_weights
