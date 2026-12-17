module

public import Erdos1160.HigmanSimsPaidCurrentSites
public import Erdos1160.HigmanSimsReferenceFiberCount

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {R : Type*} [Group R] {n s ξ : ℕ} {L : SimsWeightChartLayout n 1}
variable (P : SimsCurrentSites L s) (Z : SimsStoredWeightChart R L (List.finRange n))

/-- A realizing chart for the fixed metadata, exact pivots, and prior excesses. -/
structure SimsCurrentWitness (P : SimsCurrentSites L s) (Z : SimsStoredWeightChart R L (List.finRange n)) (ξ : ℕ) where
  carrier : Type
  [group : Group carrier]
  [finite : Finite carrier]
  [nilpotent : Group.IsNilpotent carrier]
  chart : SimsStoredWeightChart carrier L (List.finRange n)
  prior : SimsStoredChartPrefix chart Z (Finset.univ.sup L.weight + 1) ξ
  boundedPower : ∀ p t, chart.power p t < chart.actual.rawRadix t
  bounded : ∀ p q, p < q → ∀ t, chart.bracket p q t < chart.actual.rawRadix t
  second : ∀ j, chart.bracket (P.mark (P.a j)) (P.mark (P.b j)) =
    fun t => if t = L.locate 2 j then 1 else 0
  third : ∀ z, chart.bracket (L.locate 2 (P.thirdSite z).1) (P.mark (P.thirdSite z).2) =
    fun t => if t = L.locate 3 z then 1 else 0

attribute [instance] SimsCurrentWitness.group SimsCurrentWitness.finite SimsCurrentWitness.nilpotent

namespace SimsCurrentWitness

variable {P Z} (W V : SimsCurrentWitness P Z ξ)

theorem cap (t : Fin n) : L.weight t < Finset.univ.sup L.weight + 1 :=
  Nat.lt_succ_of_le (Finset.le_sup (f := L.weight) (Finset.mem_univ t))

theorem commonPrefix : SimsStoredChartPrefix W.chart V.chart (Finset.univ.sup L.weight + 1) ξ :=
  ⟨fun i hi hc => (W.prior.layer_blocks i hi hc).trans (V.prior.layer_blocks i hi hc).symm,
    W.prior.power.trans V.prior.power.symm,
    fun a b hab t ht hξ => (W.prior.bracket a b hab t ht hξ).trans (V.prior.bracket a b hab t ht hξ).symm⟩

variable [Group.IsNilpotent R]

noncomputable def digits (p q : Fin n) (hpq : p < q) (u : ℕ) : SimsCurrentDigits Z.actual u :=
  fun t => ⟨W.chart.bracket p q (L.locate u t), (W.bounded p q hpq _).trans_eq
    (W.chart.actual.rawRadix_eq_of_blocks Z.actual W.prior.layer_blocks _ (cap _))⟩

noncomputable def inside : SimsCurrentInside P Z.actual ξ :=
  (fun i => W.digits (L.locate 1 i.val.val.val.1) (L.locate 1 i.val.val.val.2)
      ((L.locate 1).strictMono i.val.val.property) (2 + ξ),
   fun i => W.digits (L.locate 2 (P.mixedSite i).1) (P.mark (P.mixedSite i).2)
      (P.heavy_lt_mark _ (by rw [L.locate_weight]; decide) _) (3 + ξ),
   fun p k => W.digits p.val (P.mark k) (P.heavy_lt_mark p.val (lt_of_lt_of_le (by decide : 1 < 3) p.property) _) (L.weight p.val + 1 + ξ))

noncomputable def slice := fun (p q : Fin n) (h : p < q) => W.digits p q h (L.weight p + L.weight q + ξ)

private theorem digits_eq_of_slice_eq (h : W.slice = V.slice) (p q : Fin n) (hpq : p < q) (u : ℕ)
    (hu : L.weight p + L.weight q + ξ = u) : W.digits p q hpq u = V.digits p q hpq u := by
  subst u
  exact congrFun (congrFun (congrFun h p) q) hpq

/-- The paid inside code is determined by the actual slice, independently of the chosen witness. -/
theorem inside_eq_of_slice_eq (h : W.slice = V.slice) : W.inside = V.inside := by
  apply Prod.ext
  · funext i
    exact W.digits_eq_of_slice_eq V h _ _ ((L.locate 1).strictMono i.val.val.property) _ (by simp only [L.locate_weight])
  · apply Prod.ext
    · funext i
      exact W.digits_eq_of_slice_eq V h _ _ (P.heavy_lt_mark _ (by rw [L.locate_weight]; decide) _) _
        (by simp only [L.locate_weight, P.weight_mark])
    · funext p k
      exact W.digits_eq_of_slice_eq V h _ _ (P.heavy_lt_mark _ (lt_of_lt_of_le (by decide : 1 < 3) p.property) _) _
        (by rw [P.weight_mark])

end SimsCurrentWitness

variable [Group.IsNilpotent R]

/-- Distinct full bounded current slices. A group and its chart witness membership only. -/
abbrev SimsRealizedCurrentFiber (P : SimsCurrentSites L s) (Z : SimsStoredWeightChart R L (List.finRange n)) (ξ : ℕ) :=
  Set.range (fun W : SimsCurrentWitness P Z ξ => W.slice)

theorem finite_simsRealizedCurrentFiber (P : SimsCurrentSites L s) (Z : SimsStoredWeightChart R L (List.finRange n))
    (ξ : ℕ) : Finite (SimsRealizedCurrentFiber P Z ξ) := inferInstance

namespace SimsRealizedCurrentFiber

variable {P Z}

noncomputable def representative (x : SimsRealizedCurrentFiber P Z ξ) : SimsCurrentWitness P Z ξ :=
  Classical.choose x.property

theorem representative_spec (x : SimsRealizedCurrentFiber P Z ξ) : (representative x).slice = x.val :=
  Classical.choose_spec x.property

theorem eq_of_rows (x y : SimsRealizedCurrentFiber P Z ξ)
    (h : ∀ p q, p < q → ∀ t, L.weight t = L.weight p + L.weight q + ξ →
      (representative x).chart.bracket p q t = (representative y).chart.bracket p q t) : x = y := by
  apply Subtype.ext
  rw [← representative_spec x, ← representative_spec y]
  funext p q hpq t
  exact Fin.ext (h p q hpq _ (L.locate_weight _ _))

end SimsRealizedCurrentFiber

end Erdos1160.Higman
