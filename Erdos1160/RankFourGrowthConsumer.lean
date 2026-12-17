module

public import Erdos1160.RankFourGrowthSoundness
public import Erdos1160.RankFourProjectedGrowthBudget

public import Erdos1160.MarkedRelationLayerCocycles

/-!
# Weighted relation children from a checked rank-four chart

The checked free coordinates inject the first children into the
numerical support used for the two remaining central extensions.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.Order128RootChart

variable (c : Order128RootChart) (hc : c.Checked) (hr : c.rank = 4)
variable (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))

/-- The certified generator word tree reindexed by the four marked directions. -/
def rankFourCheckedWords : CentralTwoGeneratorWords (c.RootModel hf) (Fin 4) :=
  let e := finCongr hr
  let w := c.checkedGeneratorWords hc hf
  { generator := w.generator ∘ e.symm
    word := fun x => (w.word x).map e
    word_one := by rw [w.word_one, List.map_nil]
    word_generator := fun i => by
      change (w.word (w.generator (e.symm i))).map e = [i]
      rw [w.word_generator, List.map_cons, List.map_nil, e.apply_symm_apply]
    prod_word := fun x => by
      rw [List.map_map]
      have he : (w.generator ∘ e.symm) ∘ e = w.generator := by
        funext i
        simp
      rw [he, w.prod_word]
    word_step := fun x hx => by
      obtain ⟨p, i, hp, hi⟩ := w.word_step x hx
      refine ⟨p, e i, ?_, ?_⟩
      · change x = p * w.generator (e.symm (e i))
        rw [e.symm_apply_apply]
        exact hp
      · rw [hi, List.map_append, List.map_cons, List.map_nil] }

theorem rankFourCheckedWords_generator :
    (c.rankFourCheckedWords hc hr hf).generator = fun j => c.rootDecode hf (c.rankFourMark hr j) := rfl

/-- All marked first children are bounded by the computed sum of their
remaining two-step weights. -/
theorem rank_four_first_children_le_certificate_weight
    (hQ : IsPGroup 2 (c.RootModel hf))
    (hPhi : (FreeGroup.lift (c.rankFourCheckedWords hc hr hf).generator).ker ≤ exponentTwoLayer ⊤)
    (forms : RankFourGrowthForms) {squareWords : List (Fin 64 × List (Fin 64))}
    (hforms : forms.Checked c hr squareWords) :
    rankFourFirstChildBudget (FreeGroup.lift (c.rankFourCheckedWords hc hr hf).generator).ker ≤
      forms.totalWeight := by
  classical
  let w := c.rankFourCheckedWords hc hr hf
  let A := c.normalizedCocycleFreeAssignment hc hf
  let assign (f : c.RootModel hf → c.RootModel hf → ZMod 2) := packBinaryCoefficients (A f)
  have hn {f} (h : w.ColumnsNormalized f) : (c.checkedGeneratorWords hc hf).ColumnsNormalized f :=
    fun a i hi => by
      let e := finCongr hr
      let w₀ := c.checkedGeneratorWords hc hf
      have h' := h a (e i)
      change ((w₀.word (a * w₀.generator (e.symm (e i)))).map e =
        (w₀.word a).map e ++ [e i]) → f a (w₀.generator (e.symm (e i))) = 0 at h'
      rw [e.symm_apply_apply] at h'
      apply h'
      rw [hi, List.map_append, List.map_cons, List.map_nil]
  have hA : Set.InjOn A {f | IsCentralTwoCocycle f ∧ w.ColumnsNormalized f} := by
    intro f hfc g hgc hfg
    let f' : {f // IsCentralTwoCocycle f ∧ (c.checkedGeneratorWords hc hf).ColumnsNormalized f} :=
      ⟨f, hfc.1, hn hfc.2⟩
    let g' : {f // IsCentralTwoCocycle f ∧ (c.checkedGeneratorWords hc hf).ColumnsNormalized f} :=
      ⟨g, hgc.1, hn hgc.2⟩
    exact congrArg Subtype.val (c.normalized_cocycle_free_assignment_injective hc hf
      (show A f' = A g' from hfg))
  have hi : Set.InjOn assign {f | IsCentralTwoCocycle f ∧ w.ColumnsNormalized f} :=
    fun _ hf' _ hg' he => hA hf' hg' (packBinaryCoefficients_injective he)
  have hlt (f) : assign f < 2 ^ forms.dimension := by
    rw [hforms.1, ← c.free_length]
    exact packBinaryCoefficients_lt (A f)
  have hzero : A 0 = 0 := by
    funext i
    rfl
  have hmem (f) (hc' : IsCentralTwoCocycle f) (hn' : w.ColumnsNormalized f) (hz : f ≠ 0) :
      assign f ∈ forms.nonzeroAssignments := by
    rw [forms.mem_nonzeroAssignments]
    refine ⟨fun ha => hz (hA ⟨hc', hn'⟩ ?_ ?_), hlt f⟩
    · exact ⟨by simp [IsCentralTwoCocycle], fun _ _ _ => rfl⟩
    · exact ((packBinaryCoefficients_eq_zero_iff (A f)).mp ha).trans hzero.symm
  have hμ : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (FreeGroup.lift w.generator).ker) ≤
      forms.dimension := by
    apply marked_relation_layer_finrank_le_of_cocycle_card w
    let e (f : {f // IsCentralTwoCocycle f ∧ w.ColumnsNormalized f}) : Fin (2 ^ forms.dimension) :=
      ⟨assign f.val, hlt f.val⟩
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective e
      (fun f g he => Subtype.ext (hi f.property g.property (congrArg Fin.val he)))
  have hroot (f) (hc' : IsCentralTwoCocycle f) (hn' : w.ColumnsNormalized f)
      (h : forms.hasCentralSquare (assign f) = true) :=
    forms.hasCentralLineSquareRoot_of_checked hc hr hf hforms f hc' (hn hn') h
  have hkeep (f) (hc' : IsCentralTwoCocycle f) (hn' : w.ColumnsNormalized f) :
      ∀ j ∉ forms.keptCoordinates (assign f), match j with
      | none => MarkedRelativeSquareVanishes w.generator f
      | some i => MarkedRelativeCommutatorVanishes w.generator f i := by
    intro j hj
    cases j with
    | none =>
      have hb : forms.removesLine (assign f) = true := by
        simpa [RankFourGrowthForms.keptCoordinates, RankFourGrowthForms.removesCoordinate] using hj
      exact forms.markedRelativeSquareVanishes_of_checked hc hr hf hforms f hc' (hn hn') hQ hb
    | some i =>
      have hb : forms.removesMarked (assign f) i = true := by
        simpa [RankFourGrowthForms.keptCoordinates, RankFourGrowthForms.removesCoordinate] using hj
      exact forms.markedRelativeCommutatorVanishes_of_checked hc hr hf hforms f hc' (hn hn') i hb
  refine (rankFourFirstChildBudget_le_projected_weights w hQ hPhi forms.dimension hμ assign
    forms.nonzeroAssignments forms.hasCentralSquare forms.keptCoordinates hi hmem hroot hkeep).trans ?_
  rw [← forms.sum_weight_nonzeroAssignments]
  apply sum_le_sum
  intro a _
  rw [RankFourGrowthForms.weight, forms.growthBound_eq_keptCoordinates]

end Erdos1160.Order128RootChart

/-- info: 'Erdos1160.Order128RootChart.rank_four_first_children_le_certificate_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order128RootChart.rank_four_first_children_le_certificate_weight
