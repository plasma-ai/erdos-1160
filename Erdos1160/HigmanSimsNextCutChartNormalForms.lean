module

public import Erdos1160.HigmanSimsGlobalChartCollection
public import Erdos1160.HigmanSimsNextCutMarkedKernel
public import Erdos1160.HigmanSimsRelativeRadices

import all Erdos1160.HigmanSimsMarkedQuotientAdapter
import all Erdos1160.HigmanSimsStoredChartWeightAttachment

/-!
# Normal forms at two successive cuts of one actual chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
variable {n i : ℕ} {layout : SimsWeightChartLayout n i}

/-- The lower digit radix is one on a killed mark and is otherwise its
recorded relative index in the actual tail chart. -/
noncomputable def SimsActualWeightChart.cutRadix
    (X : SimsActualWeightChart G layout) (c : ℕ) (a : Fin n) : ℕ :=
  if layout.weight a < c then X.rawRadix a else 1

/-- Projecting a coherent tail chart gives a lower-strip normal form. The
retained marks keep their actual radices, and the discarded digits are zero. -/
theorem SimsActualWeightChart.exists_cut_normalForm (X : SimsActualWeightChart G layout)
    {c : ℕ} (hic : i ≤ c) :
    ∃ E : ((a : Fin n) → Fin (X.cutRadix c a)) ≃ simsWeightStrip G i c,
      ∀ d, E d = relativePrefixWord
        (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ c) ∘
          (simsWeightStripMap G i (c + 1) ∘ X.mark))
        (X.cutRadix c) le_rfl d := by
  let f := simsWeightStripMap G i c
  let x := f ∘ X.mark
  obtain ⟨p, _, hp, hker⟩ := X.exists_weight_prefix hic
  have hr (a : Fin n) : 0 < X.cutRadix c a := by
    by_cases ha : layout.weight a < c
    · simpa only [SimsActualWeightChart.cutRadix, ite_eq_left ha] using X.rawRadix_pos a
    · simp [SimsActualWeightChart.cutRadix, ha]
  have hgen : closure (Set.range x) = ⊤ := simsWeightStripMap_marks_generate X.mark X.generates
  have hidx (a : Fin n) : (PrimePresentation.generatorPrefix x a.val).relIndex
      (PrimePresentation.generatorPrefix x (a.val + 1)) = X.cutRadix c a :=
    simsWeightStripMap_relIndex_of_weight_prefix layout.weight X.mark X.rawRadix
      X.mark_weight hp hker.ge (fun _ => rfl) a
  have hnormal (a : Fin n) : (PrimePresentation.generatorPrefix x a.val).Normal := by
    change (PrimePresentation.generatorPrefix (f ∘ X.mark) a.val).Normal
    rw [← map_simsGeneratorPrefix f X.mark a.val]
    exact (X.prefix_normal a).map f (simsWeightStripMap_surjective G i c)
  obtain ⟨E, he⟩ := exists_relativeNormalForm x (X.cutRadix c) hr hgen
    (fun a => by
      let : (PrimePresentation.generatorPrefix x a.val).Normal := hnormal a
      rw [normalizer_eq_top]
      exact mem_top _)
    (fun a => by
      let : (PrimePresentation.generatorPrefix x a.val).Normal := hnormal a
      rw [← hidx a]
      exact (PrimePresentation.generatorPrefix x a.val).pow_relIndex_mem (PrimePresentation.mem_generatorPrefix x a (Nat.lt_succ_self _)))
    hidx
  have hmarks : simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ c) ∘
      (simsWeightStripMap G i (c + 1) ∘ X.mark) = x := by
    funext a
    exact simsWeightStripTruncate_map_mark le_rfl (Nat.le_succ c) (X.mark a) (X.mark a) rfl
  rw [hmarks]
  exact ⟨E, he⟩

omit [Finite G] [Group.IsNilpotent G] in
private theorem simsWeightStrip_singleLayer_mul_comm {c : ℕ} (hc : 0 < c)
    (a b : simsWeightStrip G c (c + 1)) : a * b = b * a := by
  obtain ⟨g, hg, he⟩ := mem_map.mp a.property
  obtain ⟨h, hh, hf⟩ := mem_map.mp b.property
  apply Subtype.ext
  change (a : G ⧸ simsWeightSubgroup G (c + 1)) * (b : G ⧸ simsWeightSubgroup G (c + 1)) =
    (b : G ⧸ simsWeightSubgroup G (c + 1)) * (a : G ⧸ simsWeightSubgroup G (c + 1))
  rw [← he, ← hf]
  have hab : ⁅g, h⁆ ∈ simsWeightSubgroup G (c + 1) :=
    simsWeightCommutator_mem hc hc (Nat.add_le_add_left (show 1 ≤ c from hc) c) hg hh
  have hkill : simsWeightProjection G (c + 1) ⁅g, h⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hab
  rw [map_commutatorElement] at hkill
  exact commutatorElement_eq_one_iff_mul_comm.mp hkill

omit [Group.IsNilpotent G] in
/-- The normal form on the next-cut kernel uses precisely the recorded
relative radices of the sorted marks at the cutoff weight. -/
theorem SimsActualWeightChart.exists_nextKernel_normalForm (X : SimsActualWeightChart G layout)
    {c : ℕ} (hic : i ≤ c) :
    ∃ E : ((a : Fin (layout.layerSize c)) → Fin (2 ^ X.radixExponent c a)) ≃
        (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ c)).ker,
      ∀ d, E d = relativePrefixWord
        (fun a => simsWeightStripNextKernelEquiv G hic
          (simsWeightChartProjectedMarks layout X.mark X.mark_weight c a))
        (fun a => 2 ^ X.radixExponent c a) le_rfl d := by
  let A := simsWeightStrip G c (c + 1)
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := simsWeightStrip_singleLayer_mul_comm (layout.positive.trans_le hic) }
  obtain ⟨E, he⟩ := exists_simsAbelianLayerRelativeNormalForm
    (simsWeightChartProjectedMarks layout X.mark X.mark_weight c) (X.radixExponent c)
    (X.layer_generates c hic) (X.layer_relIndex c hic)
  exact exists_simsWeightStripNextKernelRelativeNormalForm G hic
    (simsWeightChartLayerLifts layout X.mark X.mark_weight c) (fun a => 2 ^ X.radixExponent c a) E he

end Erdos1160.Higman
