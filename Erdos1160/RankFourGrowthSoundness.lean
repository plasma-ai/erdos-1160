module

public import Erdos1160.CentralTwoMarkedGrowth
public import Erdos1160.OrderSixtyFourRootWalkProjection
public import Erdos1160.PackedBinaryCocycleAssignments
public import Erdos1160.RankFourGrowthCertificate
public import Erdos1160.RankFourGrowthFiniteSupport

/-!
# Meaning of the rank-four growth certificates

A checked form identifies an actual factor-set value or commutator sum.
Consequently every removed coordinate supplies the corresponding group fact.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.RankFourGrowthForms

variable {c : Order128RootChart} (hc : c.Checked) (hr : c.rank = 4)
variable (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
variable (forms : RankFourGrowthForms) {squareWords : List (Fin 64 × List (Fin 64))}
variable (hforms : forms.Checked c hr squareWords)
variable (f : c.RootModel hf → c.RootModel hf → ZMod 2) (hfc : IsCentralTwoCocycle f)
variable (hfn : (c.checkedGeneratorWords hc hf).ColumnsNormalized f)

/-- Pack the free columns of the marked cocycle. -/
abbrev assignment :=
  packBinaryCoefficients (c.normalizedCocycleFreeAssignment hc hf f)

include hfc hfn

private theorem value_eq_bit (a b : Fin 64) (form : RankFourGrowthForm)
    (hform : c.RankFourProjection (c.rankFourValueRow a b) form)
    (hdim : forms.dimension = c.freeCount) :
    f (c.rootDecode hf a) (c.rootDecode hf b) =
      if form.bit forms.dimension (assignment hc hf f) then 1 else 0 := by
  have h := hform.2
  rw [← hform.1] at h
  rw [c.normalized_cocycle_project_walk hc hf f hfc hfn a b form.mask form.selected h,
    rowValue_packBinaryCoefficients]
  rw [RankFourGrowthForm.bit, hdim, ← c.free_length]

private theorem sum_eq_bit (a b p q : Fin 64) (form : RankFourGrowthForm)
    (hform : c.RankFourProjection (c.rankFourValueRow a b ^^^ c.rankFourValueRow p q) form)
    (hdim : forms.dimension = c.freeCount) :
    f (c.rootDecode hf a) (c.rootDecode hf b) + f (c.rootDecode hf p) (c.rootDecode hf q) =
      if form.bit forms.dimension (assignment hc hf f) then 1 else 0 := by
  have h := hform.2
  rw [← hform.1] at h
  rw [c.normalized_cocycle_project_walk_xor hc hf f hfc hfn a b p q form.mask form.selected h,
    rowValue_packBinaryCoefficients]
  rw [RankFourGrowthForm.bit, hdim, ← c.free_length]

include hforms

/-- A computed central square is a root of the binary kernel generator. -/
theorem hasCentralLineSquareRoot_of_checked
    (h : forms.hasCentralSquare (assignment hc hf f) = true) :
    HasCentralLineSquareRoot f := by
  obtain ⟨p, hp, hbit⟩ := List.any_eq_true.mp h
  have hs := of_decide_eq_true (List.all_eq_true.mp hforms.2.1 p hp)
  refine ⟨c.rootDecode hf p.1, c.root_decode_mem_center hc hf p.1 hs.2.1,
    c.root_decode_square_eq_one hc hf p.1 hs.1, ?_⟩
  simpa only [hbit, ite_true] using value_eq_bit hc hf forms f hfc hfn _ _ _ hs.2.2 hforms.1

omit hforms hfc hfn in
private theorem bit_sum_zero_iff {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rw [← add_left_inj b, h, CharTwo.add_self_eq_zero]

/-- A removed marked coordinate supplies the corresponding relative relation. -/
theorem markedRelativeCommutatorVanishes_of_checked (i : Fin 4)
    (h : forms.removesMarked (assignment hc hf f) i = true) :
    MarkedRelativeCommutatorVanishes (fun j => c.rootDecode hf (c.rankFourMark hr j)) f i := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp h
    have hi : p.1 = i := by simpa using (Bool.and_eq_true_iff.mp hb).1
    have hs := of_decide_eq_true (List.all_eq_true.mp hforms.2.2.1 p hp)
    have hv := value_eq_bit hc hf forms f hfc hfn _ _ _ hs.2 hforms.1
    rw [(Bool.and_eq_true_iff.mp hb).2] at hv
    exact Or.inl ⟨hi ▸ c.root_decode_square_eq_one hc hf _ hs.1, hi ▸ hv⟩
  · obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp h
    have hi : p.1 = i := by simpa using (Bool.and_eq_true_iff.mp hb).1
    have hs := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hforms.2.2.2.1 p hp)
    refine Or.inr (fun j => ?_)
    rcases (of_decide_eq_true hs.1) j with hj | hj
    · simp only [hj, hi]
      exact ⟨Commute.refl _, trivial⟩
    · obtain ⟨q, hq, hjq⟩ := List.any_eq_true.mp hj
      have hj' : q.1 = j := by simpa using hjq
      have hs' := of_decide_eq_true (List.all_eq_true.mp hs.2 q hq)
      have hz : q.2.bit forms.dimension (assignment hc hf f) = false := by
        simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp hb).2 q hq
      have hv := sum_eq_bit hc hf forms f hfc hfn _ _ _ _ _ hs'.2 hforms.1
      rw [hz] at hv
      exact ⟨hi ▸ hj' ▸ c.root_decode_commute hc hf _ _ hs'.1, hi ▸ hj' ▸ bit_sum_zero_iff hv⟩

/-- A removed line coordinate provides a Frattini involution and a marked
commutator whose binary coordinate is one. -/
theorem markedRelativeSquareVanishes_of_checked (hQ : IsPGroup 2 (c.RootModel hf))
    (h : forms.removesLine (assignment hc hf f) = true) :
    MarkedRelativeSquareVanishes (fun j => c.rootDecode hf (c.rankFourMark hr j)) f := by
  obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp h
  have hs := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hforms.2.2.2.2 p hp)
  have hs' := of_decide_eq_true hs.1
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hs'.2.1
  obtain ⟨q, hq, hbq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hb).2
  have hpbit : p.2.1.bit forms.dimension (assignment hc hf f) = false := by
    simpa using (Bool.and_eq_true_iff.mp hb).1
  have hqs := of_decide_eq_true (List.all_eq_true.mp hs.2 q hq)
  refine ⟨c.rootDecode hf p.1, c.root_decode_mem_frattini_of_squares hc hf hQ p.1 w.2
    (by simpa using (Bool.and_eq_true_iff.mp hw).2), c.root_decode_square_eq_one hc hf _ hs'.1, ?_,
    q.1, c.root_decode_commute hc hf _ _ hqs.1, ?_⟩
  · simpa only [hpbit, ite_false, Bool.false_eq_true] using
      value_eq_bit hc hf forms f hfc hfn _ _ _ hs'.2.2 hforms.1
  · simpa only [hbq, ite_true] using sum_eq_bit hc hf forms f hfc hfn _ _ _ _ _ hqs.2 hforms.1

end Erdos1160.RankFourGrowthForms
