module

public import Erdos1160.HigmanSimsActualNextCutDigits
public import Erdos1160.HigmanSimsNextCutStoredRowRead

meta import Lean.Elab.Tactic.Omega

/-!
# The next-cut character on actual bounded bracket rows
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G H : Type*} [Group G] [Group H] [Finite H]
variable [Group.IsNilpotent G] [Group.IsNilpotent H]

/-- The next-cut map is central, kills the next matched degree, and vanishes
on a paired word exactly when its bounded rows agree in the cutoff layer. -/
theorem exists_simsNextCutCharacter_of_boundedRows
    {n i ξ : ℕ} {layout : SimsWeightChartLayout n i}
    (X : SimsActualWeightChart G layout) (Y : SimsActualWeightChart H layout)
    (e : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (E : simsWeightStrip G i (i + ξ + 1) ≃* simsWeightStrip H i (i + ξ + 1))
    (eNext : simsWeightStrip G (i + 1) (i + 1 + ξ) ≃* simsWeightStrip H (i + 1) (i + 1 + ξ))
    (hE : ∀ p, E (simsWeightStripMap G i (i + ξ + 1) (X.mark p)) =
      simsWeightStripMap H i (i + ξ + 1) (Y.mark p))
    (hblocks : ∀ j, i ≤ j → j < i + ξ + 1 →
      List.ofFn (X.radixExponent j) = List.ofFn (Y.radixExponent j))
    (h : e.toMonoidHom.comp
        (simsWeightStripTruncate G (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))) =
      (simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ (i + ξ))).comp E.toMonoidHom)
    (hcut : i + ξ + 1 ≤ i + 1 + ξ)
    (hNext : E.toMonoidHom.comp (simsWeightStripTruncate G (Nat.le_succ i) hcut) =
      (simsWeightStripTruncate H (Nat.le_succ i) hcut).comp eNext.toMonoidHom) :
    let c := i + ξ
    let q := simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ c)
    ∃ χ : simsWeightMatchedPairs e →* q.ker,
      (∀ v : simsWeightMatchedPairs e, (v : G × H) ∈ simsWeightMatchedPairs eNext → χ v = 1) ∧
      ∀ (v : simsWeightMatchedPairs e) (row₀ row₁ : Fin n → ℕ),
        (∀ a, layout.weight a ≤ c → row₀ a < X.rawRadix a) →
        (∀ a, layout.weight a ≤ c → row₁ a < Y.rawRadix a) →
        simsMatchedPairStripFst e (c + 1) v = simsWeightStripMap G i (c + 1)
          (evalPowerWord X.mark (simsStoredCoefficientWord (List.finRange n) row₀)) →
        simsMatchedPairStripSnd e (c + 1) v = simsWeightStripMap H i (c + 1)
          (evalPowerWord Y.mark (simsStoredCoefficientWord (List.finRange n) row₁)) →
        (χ v = 1 ↔ ∀ p : Fin (layout.layerSize c), row₀ (layout.locate c p) = row₁ (layout.locate c p)) := by
  let c := i + ξ
  let q := simsWeightStripTruncate H (i := i) (j := i) le_rfl (Nat.le_succ c)
  let f₀ := E.toMonoidHom.comp (simsMatchedPairStripFst e (c + 1))
  let f₁ := simsMatchedPairStripSnd e (c + 1)
  have hic : i ≤ c := Nat.le_add_right i ξ
  have hc := simsWeightStripTruncate_next_ker_le_center H (i := i) (layout.positive.trans_le hic)
  have hquot (v : simsWeightMatchedPairs e) : q (f₁ v) = q (f₀ v) :=
    simsMatchedPairNextCut_agrees_after_truncate e E h v
  let χ := simsCentralStripDifference hc f₀ f₁ (simsCentralStripDifference_match_of_map q f₀ f₁ hquot)
  have hzero (v : simsWeightMatchedPairs e) : χ v = 1 ↔ f₁ v = f₀ v := by
    constructor
    · intro hv
      have hz := congrArg Subtype.val hv
      change f₁ v / f₀ v = 1 at hz
      exact div_eq_one.mp hz
    · intro hv
      apply Subtype.ext
      change f₁ v / f₀ v = 1
      exact div_eq_one.mpr hv
  obtain ⟨coeff, hinj, hread, _⟩ := Y.exists_nextCut_digitEvaluator e E h
  refine ⟨χ, fun v hv => (hzero v).mpr (simsMatchedPairNextCut_agrees_on_next_degree e E eNext hcut hNext v hv),
    fun v row₀ row₁ hrow₀ hrow₁ hword₀ hword₁ => ?_⟩
  have hcoeff (p : Fin (layout.layerSize c)) : (coeff (f₀ v) p).val = row₀ (layout.locate c p) := by
    change (coeff (E (simsMatchedPairStripFst e (c + 1) v)) p).val = _
    rw [hword₀]
    exact X.nextCut_decode_transportedStoredRow Y hic E hE hblocks coeff hread row₀ hrow₀ p
  have hcoeff' (p : Fin (layout.layerSize c)) : (coeff (f₁ v) p).val = row₁ (layout.locate c p) := by
    change (coeff (simsMatchedPairStripSnd e (c + 1) v) p).val = _
    rw [hword₁, Y.nextCut_decode_storedRow hic coeff hread row₁ hrow₁]
    rfl
  rw [hzero]
  constructor
  · intro he p
    exact (hcoeff p).symm.trans ((congrArg (fun z => (coeff z p).val) he.symm).trans (hcoeff' p))
  · intro he
    apply hinj
    apply Prod.ext
    · exact hquot v
    · funext p
      apply Fin.ext
      exact (hcoeff' p).trans ((he p).symm.trans (hcoeff p).symm)

end Erdos1160.Higman
