module

public import Erdos1160.HigmanSimsGradedAdjointMapCount

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

attribute [local instance] simsReadLayerCommGroup

variable {R : Type*} [Group R] [Finite R] [Group.IsNilpotent R]
variable {n s : ℕ} {L : SimsWeightChartLayout n 1} {P : SimsCurrentSites L s}
variable {Z : SimsStoredWeightChart R L (List.finRange n)}

namespace SimsCurrentWitness

variable (W : SimsCurrentWitness P Z 0)

theorem exists_leadingLayerEquiv (i : ℕ) (hi : 0 < i) :
    ∃ e : SimsReadLayer W.carrier i ≃* SimsReadLayer R i, SimsOneExcessPreserves hi e W.chart Z :=
  (W.prior.allCuts_of_weight_lt cap (i + 1)).exists_tailComparison (SimsWeightChartTailLayout.ofCut L i)
    hi (Nat.le_succ i) le_rfl (by omega)

/-- The reference consecutive factor is available once the power data and radix lists agree. -/
noncomputable def leadingLayerEquiv (i : ℕ) (hi : 0 < i) : SimsReadLayer W.carrier i ≃* SimsReadLayer R i :=
  Classical.choose (exists_leadingLayerEquiv W i hi)

theorem leadingLayerEquiv_marked (i : ℕ) (hi : 0 < i) :
    SimsOneExcessPreserves hi (W.leadingLayerEquiv i hi) W.chart Z :=
  Classical.choose_spec (exists_leadingLayerEquiv W i hi)

/-- Store actual graded adjoints in the fixed reference factors before the leading brackets are known. -/
theorem exists_gradedAdjointCode {u b : ℕ} (hu : 0 < u) (hb : P.breadth W.chart.actual u ≤ b) :
    let d := (W.leadingLayerEquiv u hu).toAdditive
    let c := (W.leadingLayerEquiv (1 + u) (by omega)).toAdditive
    ∃ code : Fin s → SimsBoundedGradedAdjoint R u b, ∀ k x,
      (code k).val (d x) = c ((P.gradedAdjoint W.chart.actual hu k).val x) := by
  intro d c
  let a (k : Fin s) := (P.gradedAdjoint W.chart.actual hu k).val
  let f (k : Fin s) := c.toAddMonoidHom.comp ((a k).comp d.symm.toAddMonoidHom)
  have hr (k : Fin s) : (f k).range = (a k).range.map c.toAddMonoidHom := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨d.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨d x, by simp [f]⟩
  have hsize (k : Fin s) : Nat.card (f k).range ≤ 2 ^ b := by
    have he := Nat.card_congr (c.addSubgroupMap (a k).range).toEquiv
    rw [hr]
    apply he.symm.le.trans
    exact (P.gradedAdjoint W.chart.actual hu k).property.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  exact ⟨fun k => ⟨f k, hsize k⟩, fun k x => by simp [f, a]⟩

end SimsCurrentWitness

end Erdos1160.Higman
