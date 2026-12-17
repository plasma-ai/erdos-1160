module

public import Erdos1160.Order1024RankFourChildBudget
public import Erdos1160.RankFourChildKeyData
public import Erdos1160.RankFourGrowthConsumer

/-!
# Aggregating the classified first children of order-64 rank-four roots
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

theorem rankFourFirstChildDepthBudget_le_assignment_sum (t : ℕ) {I Q A : Type}
    [Finite I] [Group Q] [Finite Q] [DecidableEq A]
    (w : CentralTwoGeneratorWords Q I) (assign : (Q → Q → ZMod 2) → A)
    (s : Finset A) (weight : A → ℕ)
    (hinj : Set.InjOn assign {c | IsCentralTwoCocycle c ∧ w.ColumnsNormalized c})
    (hmem : ∀ c, IsCentralTwoCocycle c → w.ColumnsNormalized c → c ≠ 0 → assign c ∈ s)
    (hweight : ∀ (N : ExponentTwoLayerChild (FreeGroup.lift w.generator).ker 1)
      (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c), w.ColumnsNormalized c → c ≠ 0 →
      N.1.1 = markedCentralTwoKernel w.generator c hc →
      let : N.1.1.Normal := exponentTwoIntermediate_normal _ N.1
      rankFourDepthWeight t (Module.finrank (ZMod 2) (ExponentTwoLayerSpace N.1.1)) ≤ weight (assign c)) :
    rankFourFirstChildDepthBudget t (FreeGroup.lift w.generator).ker ≤ ∑ a ∈ s, weight a := by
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
    rankFourFirstChildDepthBudget t R ≤ ∑ N : C, weight ((assign ∘ c) N) :=
      sum_le_sum fun N _ => hweight N (c N) (hc N) (hn N) (hz N) (hk N)
    _ = ∑ a ∈ univ.image (assign ∘ c), weight a := (sum_image hi.injOn).symm
    _ ≤ ∑ a ∈ s, weight a := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.zero_le _

theorem order1024RankFourFirstChildBudget_le_assignment_sum {I Q A : Type}
    [Finite I] [Group Q] [Finite Q] [DecidableEq A]
    (w : CentralTwoGeneratorWords Q I) (assign : (Q → Q → ZMod 2) → A)
    (s : Finset A) (weight : A → ℕ)
    (hinj : Set.InjOn assign {c | IsCentralTwoCocycle c ∧ w.ColumnsNormalized c})
    (hmem : ∀ c, IsCentralTwoCocycle c → w.ColumnsNormalized c → c ≠ 0 → assign c ∈ s)
    (hweight : ∀ (N : ExponentTwoLayerChild (FreeGroup.lift w.generator).ker 1)
      (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c), w.ColumnsNormalized c → c ≠ 0 →
      N.1.1 = markedCentralTwoKernel w.generator c hc →
      let : N.1.1.Normal := exponentTwoIntermediate_normal _ N.1
      2 ^ (3 * Module.finrank (ZMod 2) (ExponentTwoLayerSpace N.1.1) + 12) ≤ weight (assign c)) :
    order1024RankFourFirstChildBudget (FreeGroup.lift w.generator).ker ≤ ∑ a ∈ s, weight a :=
  rankFourFirstChildDepthBudget_le_assignment_sum 3 w assign s weight hinj hmem hweight

namespace RankFourChildKeys

/-- The packed assignment of the normalized factor set of an actual marked child. -/
def assignment (j : Fin 68)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle (rankFour64Representative j).parentIndex
      (rankFour64Representative j).parentRoot))
    (f : (rankFour64Representative j).RootModel hf → (rankFour64Representative j).RootModel hf → ZMod 2) : ℕ :=
  packBinaryCoefficients ((rankFour64Representative j).normalizedCocycleFreeAssignment
    (rankFour64RepresentativePivots_checked j) hf f)

/-- Each actual marked kernel has relation dimension bounded by the checked keys
of its free-column assignment. This is the input from the cocycle obstruction certificate. -/
def ChildDimensionCertificate : Prop :=
  ∀ (j : Fin 68) (hf : IsCentralTwoCocycle (order64DecodedCocycle
      (rankFour64Representative j).parentIndex (rankFour64Representative j).parentRoot)),
    let w := rankFour64MarkedWords j hf
    ∀ (N : ExponentTwoLayerChild (FreeGroup.lift w.generator).ker 1)
      (f : (rankFour64Representative j).RootModel hf → (rankFour64Representative j).RootModel hf → ZMod 2)
      (hc : IsCentralTwoCocycle f), w.ColumnsNormalized f → f ≠ 0 →
      N.1.1 = markedCentralTwoKernel w.generator f hc →
      let : N.1.1.Normal := exponentTwoIntermediate_normal _ N.1
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace N.1.1) ≤ dimension (width j) (rows j) (assignment j hf f)

set_option maxRecDepth 16000 in
theorem width_eq_freeCount (j : Fin 68) : width j = (rankFour64Representative j).freeCount := by
  revert j
  decide +kernel

private def support (n : ℕ) : Finset ℕ :=
  ⟨List.range' 1 (2^n-1), List.nodup_range'⟩

/-- Sum the remaining depth charge over nonzero assignments of a checked root. -/
def depthTotal (t n : ℕ) (data : List ℕ) : ℕ :=
  ((List.range' 1 (2^n-1)).map (fun a => rankFourDepthWeight t (dimension n data a))).sum

private theorem chart_budget_le_depthTotal (t : ℕ) (c : Order128RootChart) (hc : c.Checked)
    (hr : c.rank = 4) (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (n : ℕ) (hnw : n = c.freeCount) (data : List ℕ)
    (h : ∀ (N : ExponentTwoLayerChild (FreeGroup.lift (c.rankFourCheckedWords hc hr hf).generator).ker 1)
      (f : c.RootModel hf → c.RootModel hf → ZMod 2) (hfc : IsCentralTwoCocycle f),
      (c.rankFourCheckedWords hc hr hf).ColumnsNormalized f → f ≠ 0 →
      N.1.1 = markedCentralTwoKernel (c.rankFourCheckedWords hc hr hf).generator f hfc →
      let : N.1.1.Normal := exponentTwoIntermediate_normal _ N.1
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace N.1.1) ≤
        dimension n data (packBinaryCoefficients (c.normalizedCocycleFreeAssignment hc hf f))) :
    rankFourFirstChildDepthBudget t (FreeGroup.lift (c.rankFourCheckedWords hc hr hf).generator).ker ≤
      depthTotal t n data := by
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
  have hlt (f) : assign f < 2 ^ n := by
    rw [hnw, ← c.free_length]
    exact packBinaryCoefficients_lt (A f)
  have hzero : A 0 = 0 := by funext i; rfl
  have hmem (f) (hc' : IsCentralTwoCocycle f) (hn' : w.ColumnsNormalized f) (hz : f ≠ 0) :
      assign f ∈ support n := by
    change assign f ∈ List.range' 1 (2^n-1)
    rw [List.mem_range'_1]
    have hne : assign f ≠ 0 := by
      intro ha
      apply hz (hA ⟨hc', hn'⟩ ⟨by simp [IsCentralTwoCocycle], fun _ _ _ => rfl⟩ ?_)
      exact ((packBinaryCoefficients_eq_zero_iff (A f)).mp ha).trans hzero.symm
    have := hlt f
    omega
  calc
    _ ≤ ∑ a ∈ support n, rankFourDepthWeight t (dimension n data a) := by
      apply rankFourFirstChildDepthBudget_le_assignment_sum t w assign _ _ hi hmem
      intro N f hfc hfn hf0 hker
      let : N.1.1.Normal := exponentTwoIntermediate_normal _ N.1
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_left t
        (h N f hfc hfn hf0 hker)) (4 * t.choose 2))
    _ = _ := by
      change ((List.range' 1 (2^n-1)).map (fun a => rankFourDepthWeight t (dimension n data a))).sum = _
      rfl

/-- Actual first children have distinct, nonzero packed assignments. Their individual
relation bounds can therefore be charged once at each representative. -/
theorem root_budget_le_depthTotal (t : ℕ) (h : ChildDimensionCertificate) (j : Fin 68)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle (rankFour64Representative j).parentIndex
      (rankFour64Representative j).parentRoot)) :
    rankFourFirstChildDepthBudget t (FreeGroup.lift (rankFour64MarkedWords j hf).generator).ker ≤
      depthTotal t (width j) (rows j) :=
  chart_budget_le_depthTotal t _ _ _ hf _ (width_eq_freeCount j) _ (h j hf)

/-- At depth three the packed assignment sum is the order-1024 root weight. -/
theorem root_budget_le_totalWeight (h : ChildDimensionCertificate) (j : Fin 68)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle (rankFour64Representative j).parentIndex
      (rankFour64Representative j).parentRoot)) :
    order1024RankFourFirstChildBudget (FreeGroup.lift (rankFour64MarkedWords j hf).generator).ker ≤
      totalWeight (width j) (rows j) := by
  have hd := root_budget_le_depthTotal 3 h j hf
  simpa only [order1024RankFourFirstChildBudget, depthTotal, totalWeight, weight, rankFourDepthWeight, show 4 * (3 : ℕ).choose 2 = 12 by decide,
    List.sum_eq_foldl_nat, List.foldl_map, Function.comp_def] using hd

/-- Only the actual child relation bound and the numerical charges of the packed
rows enter the order-1024 rank-four estimate. -/
theorem order1024_rank_four_le_packed_child_total (h : ChildDimensionCertificate) :
    gWith (fun G => Group.rank G = 4) 1024 ≤ ∑ j : Fin 68, totalWeight (width j) (rows j) :=
  order1024_rank_four_le_of_root_budgets _ (root_budget_le_totalWeight h)

end RankFourChildKeys
end Erdos1160
