module

public import Erdos1160.HigmanSimsMatchedCyclicMixed
public import Erdos1160.HigmanSimsMixedFiberRestriction
public import Erdos1160.HigmanSimsNextCutBoundedComparison

/-!
# Recovery of the original mixed coefficient array at one excess
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H] [Finite H]
variable [Group.IsNilpotent G] [Group.IsNilpotent H]

/-- At one fixed excess, the selected stored mixed rows determine the
whole current array for two actual matched charts. Only the retained
row digits must be bounded in the higher cut. -/
theorem simsMatchedMixedArray_eq_of_selected {n s r ξ : ℕ} {layout : SimsWeightChartLayout n 3}
    (X : SimsActualWeightChart G layout) (Y : SimsActualWeightChart H layout)
    (e₁ : simsWeightStrip G 1 (1 + ξ) ≃* simsWeightStrip H 1 (1 + ξ))
    (e₂ : simsWeightStrip G 2 (3 + ξ) ≃* simsWeightStrip H 2 (3 + ξ))
    (e₃ : simsWeightStrip G 3 (3 + ξ) ≃* simsWeightStrip H 3 (3 + ξ))
    (E₃ : simsWeightStrip G 3 (3 + ξ + 1) ≃* simsWeightStrip H 3 (3 + ξ + 1))
    (e₄ : simsWeightStrip G 4 (4 + ξ) ≃* simsWeightStrip H 4 (4 + ξ))
    (hR : simsWeightMatchedAtCut e₂ ≤ simsWeightMatchedPairs e₁)
    (hS : simsWeightMatchedPairs e₃ ≤ simsWeightMatchedPairs e₁)
    (hN : simsWeightMatchedPairs e₄ ≤ simsWeightMatchedPairs e₃)
    (hRS : ⁅simsWeightMatchedAtCut e₂, simsWeightMatchedPairs e₁⁆ ≤ simsWeightMatchedPairs e₃)
    (hSN : ⁅simsWeightMatchedPairs e₃, simsWeightMatchedPairs e₁⁆ ≤ simsWeightMatchedPairs e₄)
    (h23 : e₂.toMonoidHom.comp
        (simsWeightStripTruncate G (show 2 ≤ 3 from by decide) (le_rfl : 3 + ξ ≤ 3 + ξ)) =
      (simsWeightStripTruncate H (show 2 ≤ 3 from by decide) (le_rfl : 3 + ξ ≤ 3 + ξ)).comp
        e₃.toMonoidHom)
    (hE : ∀ p, E₃ (simsWeightStripMap G 3 (3 + ξ + 1) (X.mark p)) =
      simsWeightStripMap H 3 (3 + ξ + 1) (Y.mark p))
    (hblocks : ∀ j, 3 ≤ j → j < 3 + ξ + 1 →
      List.ofFn (X.radixExponent j) = List.ofFn (Y.radixExponent j))
    (h : e₃.toMonoidHom.comp (simsWeightStripTruncate G (i := 3) (j := 3) le_rfl (Nat.le_succ (3 + ξ))) =
      (simsWeightStripTruncate H (i := 3) (j := 3) le_rfl (Nat.le_succ (3 + ξ))).comp E₃.toMonoidHom)
    (hcut : 3 + ξ + 1 ≤ 4 + ξ)
    (hNext : E₃.toMonoidHom.comp (simsWeightStripTruncate G (show 3 ≤ 4 from by decide) hcut) =
      (simsWeightStripTruncate H (show 3 ≤ 4 from by decide) hcut).comp e₄.toMonoidHom)
    (x : Fin s → simsWeightMatchedPairs e₁)
    (hcore : ∀ a b, ⁅(x a : G × H), (x b : G × H)⁆ ∈ simsWeightMatchedAtCut e₂)
    (a b : Fin r → Fin s) (hab : ∀ j, a j < b j)
    (row₀ row₁ : Fin s → Fin r → Fin n → ℕ)
    (hrow₀ : ∀ k j p, layout.weight p ≤ 3 + ξ → row₀ k j p < X.rawRadix p)
    (hrow₁ : ∀ k j p, layout.weight p ≤ 3 + ξ → row₁ k j p < Y.rawRadix p) :
    let c := 3 + ξ
    let u (a b : Fin s) : simsWeightMatchedAtCut e₂ := ⟨⁅(x a : G × H), (x b : G × H)⁆, hcore a b⟩
    let B (a b : Fin s) : simsWeightStrip G 2 3 :=
      simsWeightStripMap G 2 3 (simsWeightMatchedAtCut_first e₂ (u a b))
    let v (a b k : Fin s) : simsWeightMatchedPairs e₃ :=
      ⟨⁅(u a b : G × H)⁻¹, (x k : G × H)⁻¹⁆,
        hRS (commutator_mem_commutator ((simsWeightMatchedAtCut e₂).inv_mem (hcore a b))
          ((simsWeightMatchedPairs e₁).inv_mem (x k).property))⟩
    let U (k : Fin s) (j : Fin r) (p : Fin (layout.layerSize c)) := row₀ k j (layout.locate c p)
    let V (k : Fin s) (j : Fin r) (p : Fin (layout.layerSize c)) := row₁ k j (layout.locate c p)
    closure (Set.range fun j => B (a j) (b j)) = ⊤ →
    (∀ k j, simsMatchedPairStripFst e₃ (c + 1) (v (a j) (b j) k) =
      simsWeightStripMap G 3 (c + 1) (evalPowerWord X.mark
        (simsStoredCoefficientWord (List.finRange n) (row₀ k j)))) →
    (∀ k j, simsMatchedPairStripSnd e₃ (c + 1) (v (a j) (b j) k) =
      simsWeightStripMap H 3 (c + 1) (evalPowerWord Y.mark
        (simsStoredCoefficientWord (List.finRange n) (row₁ k j)))) →
    (∀ k j, k ≤ b j → U k j = V k j) →
    ∀ k j, U k j = V k j := by
  intro c u B v U V hgen hword₀ hword₁ hselected
  let q := simsWeightStripTruncate H (i := 3) (j := 3) le_rfl (Nat.le_succ (3 + ξ))
  have hK : q.ker ≤ center (simsWeightStrip H 3 (3 + ξ + 1)) :=
    simsWeightStripTruncate_next_ker_le_center H
      ((show 0 < 3 from by decide).trans_le (Nat.le_add_right 3 ξ))
  let : CommGroup q.ker :=
    { (inferInstance : Group q.ker) with
      mul_comm := fun u v => Subtype.ext (mem_center_iff.mp (hK v.property) _) }
  obtain ⟨χ, hχ, hrow⟩ := exists_simsNextCutCharacter_of_boundedRows X Y e₃ E₃ e₄ hE
    hblocks h hcut hNext
  obtain ⟨δ, hδ, hcyc⟩ := exists_simsMatchedCyclicMixedSlices e₁ e₂ e₃ e₄ hR hS hN hRS hSN h23 x hcore χ hχ
  have hread (k : Fin s) (j : Fin r) : δ k (B (a j) (b j)) = 1 ↔ U k j = V k j := by
    have hv : δ k (B (a j) (b j)) = χ (v (a j) (b j) k) := hδ (a j) (b j) k
    rw [hv]
    exact (hrow (v (a j) (b j) k) (row₀ k j) (row₁ k j) (hrow₀ k j) (hrow₁ k j)
      (hword₀ k j) (hword₁ k j)).trans ⟨fun hp => funext hp, fun hp => congrFun hp⟩
  exact simsMixedArray_eq_of_cyclicSlices U V B a b hab hgen δ hcyc hread hselected

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.simsMatchedMixedArray_eq_of_selected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsMatchedMixedArray_eq_of_selected
