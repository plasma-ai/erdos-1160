module

public import Erdos1160.HigmanSimsNextCutChartNormalForms
public import Erdos1160.HigmanSimsNextCutKernel
public import Erdos1160.HigmanSimsNestedStoredOrder

import all Erdos1160.HigmanSimsGlobalChartCollection

/-!
# Reading a bounded stored row at the next cut
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G H : Type*} [Group G] [Group H]
variable {n i : ℕ} {layout : SimsWeightChartLayout n i}

private theorem simsList_prod_map_mul_of_center {A B : Type*} [Group B]
    (l : List A) (f g : A → B) (hg : ∀ a, g a ∈ center B) :
    (l.map fun a => f a * g a).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have h := mem_center_iff.mp (hg a) (l.map f).prod
    calc
      _ = f a * ((g a * (l.map f).prod) * (l.map g).prod) := by simp only [mul_assoc]
      _ = _ := by rw [← h]; simp only [mul_assoc]

/-- The original bounded coefficients of a stored row at each sorted
position of the cutoff layer. -/
def SimsActualWeightChart.nextKernelDigits [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) {c : ℕ} (hic : i ≤ c)
    (row : Fin n → ℕ) (hrow : ∀ a, layout.weight a ≤ c → row a < X.rawRadix a) :
    (p : Fin (layout.layerSize c)) → Fin (2 ^ X.radixExponent c p) := fun p =>
  ⟨row (layout.locate c p), by
    rw [← X.rawRadix_locate c hic p]
    exact hrow _ (layout.locate_weight c p).le⟩

/-- An actual stored row splits into its surviving lower word and its
sorted cutoff-layer word. Any heavier marks disappear in the high quotient. -/
theorem SimsActualWeightChart.exists_nextCut_storedRow_factorization
    [Finite G] [Group.IsNilpotent G] (X : SimsActualWeightChart G layout) {c : ℕ} (hic : i ≤ c)
    (row : Fin n → ℕ) (hrow : ∀ a, layout.weight a ≤ c → row a < X.rawRadix a) :
    let a := simsWeightStripMap G i (c + 1) ∘ X.mark
    let b := fun p => (simsWeightStripNextKernelEquiv G hic
      (simsWeightChartProjectedMarks layout X.mark X.mark_weight c p) : simsWeightStrip G i (c + 1))
    ∃ d : (p : Fin n) → Fin (X.cutRadix c p),
      evalPowerWord a (simsStoredCoefficientWord (List.finRange n) row) =
        relativePrefixWord a (X.cutRadix c) le_rfl d *
          relativePrefixWord b (fun p => 2 ^ X.radixExponent c p) le_rfl (X.nextKernelDigits hic row hrow) := by
  let A := simsWeightStrip G i (c + 1)
  let a := simsWeightStripMap G i (c + 1) ∘ X.mark
  let b := fun p => simsWeightStripNextKernelEquiv G hic
    (simsWeightChartProjectedMarks layout X.mark X.mark_weight c p)
  let d (p : Fin n) : Fin (X.cutRadix c p) :=
    ⟨if layout.weight p < c then row p else 0, by
      by_cases hp : layout.weight p < c
      · simpa only [SimsActualWeightChart.cutRadix, ite_eq_left hp] using hrow p hp.le
      · simp [SimsActualWeightChart.cutRadix, hp]⟩
  let s (p : Fin n) := if layout.weight p = c then row p else 0
  have hb (p : Fin (layout.layerSize c)) : (b p : A) = a (layout.locate c p) := by
    apply Subtype.ext
    exact simsWeightStripNextKernelEquiv_val G hic
      (simsWeightChartProjectedMarks layout X.mark X.mark_weight c p)
  have hcenter := simsWeightStripTruncate_next_ker_le_center G (i := i) (layout.positive.trans_le hic)
  have hcentral (p : Fin n) : a p ^ s p ∈ center A := by
    by_cases hp : layout.weight p = c
    · obtain ⟨q, rfl⟩ := layout.locate_of_weight hp
      rw [← hb q]
      exact (center A).pow_mem (hcenter (b q).property) _
    · simp [s, hp]
  have hkill (p : Fin n) (hp : c < layout.weight p) : a p = 1 := by
    change simsWeightStripMap G i (c + 1) (X.mark p) = 1
    apply MonoidHom.mem_ker.mp
    rw [simsWeightStripMap_ker]
    exact simsWeightSubgroup_antitone (Nat.succ_le_of_lt hp) (X.mark_weight p)
  have hsplit (p : Fin n) : a p ^ row p = a p ^ (d p).val * a p ^ s p := by
    rcases lt_trichotomy (layout.weight p) c with hp | hp | hp
    · simp [d, s, hp, hp.ne]
    · simp [d, s, hp]
    · simp [hkill p hp]
  have hs (p : Fin n) (hp : p ∉ Set.range (layout.locate c).toEmbedding) : s p = 0 := by
    have hn : layout.weight p ≠ c := fun hw => hp (layout.locate_of_weight hw)
    simp [s, hn]
  have hkernel : (List.ofFn fun p => a p ^ s p).prod =
      relativePrefixWord (fun p => (b p : A)) (fun p => 2 ^ X.radixExponent c p)
        le_rfl (X.nextKernelDigits hic row hrow) := by
    rw [← simsEvalStoredCoefficientWord_finRange a s]
    rw [← simsEvalStoredWord_restrict (layout.locate c).toEmbedding a
      (fun p => (b p : A)) hb (List.finRange n) s hs]
    rw [simsRestrictStoredOrder_finRange, simsEvalStoredCoefficientWord_finRange]
    unfold relativePrefixWord
    simp only [Fin.castLE_refl]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext p
    change (b p : A) ^ s (layout.locate c p) = (b p : A) ^ row (layout.locate c p)
    simp [s, layout.locate_weight]
  refine ⟨d, ?_⟩
  rw [simsEvalStoredCoefficientWord_finRange, ← hkernel]
  unfold relativePrefixWord
  simp only [Fin.castLE_refl, List.ofFn_eq_map]
  rw [show (fun p => a p ^ row p) = (fun p => a p ^ (d p).val * a p ^ s p) from funext hsplit]
  exact simsList_prod_map_mul_of_center (List.finRange n) (fun p => a p ^ (d p).val)
    (fun p => a p ^ s p) hcentral

/-- A decoder that reads lower words followed by cutoff-layer words reads
the original cutoff-layer digits from an actual projected stored row. -/
theorem SimsActualWeightChart.nextCut_decode_storedRow [Finite G] [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) {c : ℕ} (hic : i ≤ c)
    (coeff : simsWeightStrip G i (c + 1) →
      ((p : Fin (layout.layerSize c)) → Fin (2 ^ X.radixExponent c p)))
    (hread : ∀ d u, coeff
      (relativePrefixWord (simsWeightStripMap G i (c + 1) ∘ X.mark) (X.cutRadix c) le_rfl d *
        relativePrefixWord
          (fun p => (simsWeightStripNextKernelEquiv G hic
            (simsWeightChartProjectedMarks layout X.mark X.mark_weight c p) : simsWeightStrip G i (c + 1)))
          (fun p => 2 ^ X.radixExponent c p) le_rfl u) = u)
    (row : Fin n → ℕ) (hrow : ∀ a, layout.weight a ≤ c → row a < X.rawRadix a) :
    coeff (simsWeightStripMap G i (c + 1)
      (evalPowerWord X.mark (simsStoredCoefficientWord (List.finRange n) row))) =
        X.nextKernelDigits hic row hrow := by
  rw [map_evalPowerWord]
  obtain ⟨d, hd⟩ := X.exists_nextCut_storedRow_factorization hic row hrow
  rw [hd]
  exact hread d _

/-- Transporting an actual stored row through a marked high-cut equivalence
preserves its written powers and order in the target strip. -/
theorem simsNextCut_map_storedRow_of_marks
    (X : SimsActualWeightChart G layout) (Y : SimsActualWeightChart H layout) (c : ℕ)
    (E : simsWeightStrip G i (c + 1) ≃* simsWeightStrip H i (c + 1))
    (hE : ∀ p, E (simsWeightStripMap G i (c + 1) (X.mark p)) =
      simsWeightStripMap H i (c + 1) (Y.mark p)) (row : Fin n → ℕ) :
    E (simsWeightStripMap G i (c + 1)
      (evalPowerWord X.mark (simsStoredCoefficientWord (List.finRange n) row))) =
    simsWeightStripMap H i (c + 1)
      (evalPowerWord Y.mark (simsStoredCoefficientWord (List.finRange n) row)) := by
  change E.toMonoidHom (simsWeightStripMap G i (c + 1)
    (evalPowerWord X.mark (simsStoredCoefficientWord (List.finRange n) row))) = _
  rw [map_evalPowerWord, map_evalPowerWord, map_evalPowerWord]
  rw [show E.toMonoidHom ∘ (simsWeightStripMap G i (c + 1) ∘ X.mark) =
    simsWeightStripMap H i (c + 1) ∘ Y.mark from funext hE]

/-- The target decoder reads the original cutoff-layer coefficients of a
row transported by a marked high-cut comparison. Only retained radices
need to agree. -/
theorem SimsActualWeightChart.nextCut_decode_transportedStoredRow
    [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    (X : SimsActualWeightChart G layout) (Y : SimsActualWeightChart H layout) {c : ℕ} (hic : i ≤ c)
    (E : simsWeightStrip G i (c + 1) ≃* simsWeightStrip H i (c + 1))
    (hE : ∀ p, E (simsWeightStripMap G i (c + 1) (X.mark p)) =
      simsWeightStripMap H i (c + 1) (Y.mark p))
    (hblocks : ∀ j, i ≤ j → j < c + 1 →
      List.ofFn (X.radixExponent j) = List.ofFn (Y.radixExponent j))
    (coeff : simsWeightStrip H i (c + 1) →
      ((p : Fin (layout.layerSize c)) → Fin (2 ^ Y.radixExponent c p)))
    (hread : ∀ d u, coeff
      (relativePrefixWord (simsWeightStripMap H i (c + 1) ∘ Y.mark) (Y.cutRadix c) le_rfl d *
        relativePrefixWord
          (fun p => (simsWeightStripNextKernelEquiv H hic
            (simsWeightChartProjectedMarks layout Y.mark Y.mark_weight c p) : simsWeightStrip H i (c + 1)))
          (fun p => 2 ^ Y.radixExponent c p) le_rfl u) = u)
    (row : Fin n → ℕ) (hrow : ∀ a, layout.weight a ≤ c → row a < X.rawRadix a)
    (p : Fin (layout.layerSize c)) :
    (coeff (E (simsWeightStripMap G i (c + 1)
      (evalPowerWord X.mark (simsStoredCoefficientWord (List.finRange n) row)))) p).val =
        row (layout.locate c p) := by
  have hy (a : Fin n) (ha : layout.weight a ≤ c) : row a < Y.rawRadix a := by
    rw [← X.rawRadix_eq_of_blocks Y hblocks a (Nat.lt_succ_of_le ha)]
    exact hrow a ha
  rw [simsNextCut_map_storedRow_of_marks X Y c E hE, Y.nextCut_decode_storedRow hic coeff hread row hy]
  rfl

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsActualWeightChart.nextCut_decode_transportedStoredRow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsActualWeightChart.nextCut_decode_transportedStoredRow
