module

public import Erdos1160.MarkedIndexTwoChildCocycle
public import Erdos1160.RankFourFirstChildWeighted

/-!
# Weighting the free coordinates of marked first children

Distinct first-child relation kernels require distinct normalized cocycles,
so an injective free-column assignment supplies a finite sum bound.
-/

@[expose] public section

namespace Erdos1160

open Finset Subgroup

theorem rankFourFirstChildBudget_le_assignment_sum {I Q A : Type}
    [Finite I] [Group Q] [Finite Q] [DecidableEq A]
    (w : CentralTwoGeneratorWords Q I) (assign : (Q → Q → ZMod 2) → A)
    (s : Finset A) (weight : A → ℕ)
    (hinj : Set.InjOn assign {c | IsCentralTwoCocycle c ∧ w.ColumnsNormalized c})
    (hmem : ∀ c, IsCentralTwoCocycle c → w.ColumnsNormalized c → c ≠ 0 → assign c ∈ s)
    (hweight : ∀ (N : ExponentTwoLayerChild (FreeGroup.lift w.generator).ker 1)
      (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c), w.ColumnsNormalized c → c ≠ 0 →
      N.1.1 = markedCentralTwoKernel w.generator c hc →
      letI : N.1.1.Normal := exponentTwoIntermediate_normal _ N.1
      2 ^ (2 * Module.finrank (ZMod 2) (ExponentTwoLayerSpace N.1.1) + 4) ≤ weight (assign c)) :
    rankFourFirstChildBudget (FreeGroup.lift w.generator).ker ≤ ∑ a ∈ s, weight a := by
  classical
  let R := (FreeGroup.lift w.generator).ker
  let C := ExponentTwoLayerChild R 1
  let : Finite C := finite_rankFourFirstChildren R
  let : Fintype C := Fintype.ofFinite _
  let H (N : C) := marked_index_two_child_has_normalized_cocycle w N
  let c (N : C) := (H N).choose
  have hc (N : C) : IsCentralTwoCocycle (c N) := (H N).choose_spec.choose
  have hn (N : C) : w.ColumnsNormalized (c N) := (H N).choose_spec.choose_spec.1
  have hz (N : C) : c N ≠ 0 := (H N).choose_spec.choose_spec.2.1
  have hk (N : C) : N.1.1 = markedCentralTwoKernel w.generator (c N) (hc N) :=
    (H N).choose_spec.choose_spec.2.2
  have hi : Function.Injective (assign ∘ c) := by
    intro N M h
    have h' : c N = c M := hinj ⟨hc N, hn N⟩ ⟨hc M, hn M⟩ h
    apply Subtype.ext
    apply Subtype.ext
    rw [hk N, hk M]
    congr
  have hs : univ.image (assign ∘ c) ⊆ s := by
    intro a ha
    obtain ⟨N, _, rfl⟩ := mem_image.mp ha
    exact hmem _ (hc N) (hn N) (hz N)
  calc
    rankFourFirstChildBudget R ≤ ∑ N : C, weight ((assign ∘ c) N) :=
      sum_le_sum fun N _ => hweight N (c N) (hc N) (hn N) (hz N) (hk N)
    _ = ∑ a ∈ univ.image (assign ∘ c), weight a := (sum_image hi.injOn).symm
    _ ≤ ∑ a ∈ s, weight a := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.zero_le _

end Erdos1160

/-- info: 'Erdos1160.rankFourFirstChildBudget_le_assignment_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankFourFirstChildBudget_le_assignment_sum
