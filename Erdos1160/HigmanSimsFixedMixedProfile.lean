module

public import Erdos1160.HigmanSimsRestrictedFirstTable
public import Erdos1160.HigmanSimsOuterProfileWitness

/-!
# Class fibres with fixed power words and selected mixed leading digits
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- A single finite key determines both tables on the fixed power fibre.
The key can include an action paired with an admissible first table. -/
theorem gWith_simsLeadingKeyProfilePower_le {K : Type*} [Finite K] {R : Type} [Group R] [Finite R]
    [Group.IsNilpotent R] (V : P.Witness R) (first : K → SimsFirstBinaryTable P.layout)
    (mixed : K → P.sites.Mixed → Fin (P.layout.layerSize 3) → ℕ) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.chart.power = V.chart.power ∧
      ∃ k, W.chart.firstBinaryTable = first k ∧ W.chart.selectedMixedTable P.sites = mixed k) (2 ^ m) ≤
      Nat.card K * 2 ^ (P.sites.higherLeadingCost P.radixExponent +
        ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1)) := by
  classical
  let qualifies {G : Type} [Group G] [Finite G] (X : SimsStoredWeightChart G P.layout (List.finRange P.size)) :=
    (∃ k, X.firstBinaryTable = first k ∧ X.selectedMixedTable P.sites = mixed k) ∧
      ∀ u, 0 < u → P.sites.breadth X.actual u = P.breadth u
  let anchor : SimsCurrentWitness P.sites V.chart 0 :=
    { carrier := R
      chart := V.chart
      prior := SimsStoredChartPrefix.zero_of_blocks_power (fun _ _ _ => rfl) rfl
      boundedPower := V.boundedPower
      bounded := fun p q _ => V.boundedBracket p q
      second := V.second
      third := V.third }
  have hr (j : Fin (P.layout.layerSize 2)) : V.chart.actual.radixExponent 2 j = 1 := by
    rw [V.radix]
    exact h₂ j
  let key (W : {W : SimsCurrentWitness P.sites V.chart 0 // qualifies W.chart}) : K :=
    Classical.choose W.property.1
  have hkey (W : {W : SimsCurrentWitness P.sites V.chart 0 // qualifies W.chart}) :
      W.val.chart.firstBinaryTable = first (key W) ∧ W.val.chart.selectedMixedTable P.sites = mixed (key W) :=
    Classical.choose_spec W.property.1
  have hlead := card_simsLeadingSlices_le_of_key hr (@qualifies) key (fun W U he =>
    ⟨(hkey W).1.trans ((congrArg first he).trans (hkey U).1.symm),
      (hkey W).2.trans ((congrArg mixed he).trans (hkey U).2.symm)⟩)
  refine (gWith_le_simsRestrictedLeading_of_cover (@qualifies) _ _ hlead P.breadth (fun _ h => h.2)
    anchor V.breadth _ c P.2.1.val.property ?_).trans_eq ?_
  · rintro G _ ⟨W, hpower, hrow⟩
    have hpre : SimsStoredChartPrefix W.chart V.chart (Finset.univ.sup P.layout.weight + 1) 0 :=
      SimsStoredChartPrefix.zero_of_blocks_power
        (fun j _ _ => congrArg List.ofFn (congrFun (W.radix.trans V.radix.symm) j)) hpower
    exact ⟨W.chart, hpre, W.boundedPower, fun p q _ => W.boundedBracket p q, W.second, W.third,
      hrow, W.breadth⟩
  · rw [show anchor.chart.actual = V.chart.actual from rfl, V.radix]

/-- For each fixed power array and mixed table, the allowed first tables,
higher core digits and positive-excess continuations bound the number of classes. -/
theorem gWith_simsFixedMixedProfilePower_le {R : Type} [Group R] [Finite R]
    [Group.IsNilpotent R] (V : P.Witness R) (T : Set (SimsFirstBinaryTable P.layout))
    (mixed : P.sites.Mixed → Fin (P.layout.layerSize 3) → ℕ) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.chart.power = V.chart.power ∧
      W.chart.firstBinaryTable ∈ T ∧ W.chart.selectedMixedTable P.sites = mixed) (2 ^ m) ≤
      Nat.card T * 2 ^ (P.sites.higherLeadingCost P.radixExponent +
        ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1)) := by
  have he (G : FiniteGrp.{0}) :
      (∃ W : P.Witness G, W.chart.power = V.chart.power ∧ W.chart.firstBinaryTable ∈ T ∧
        W.chart.selectedMixedTable P.sites = mixed) ↔
      (∃ W : P.Witness G, W.chart.power = V.chart.power ∧ ∃ k : T,
        W.chart.firstBinaryTable = k.val ∧ W.chart.selectedMixedTable P.sites = mixed) := by
    constructor
    · rintro ⟨W, hp, hT, hm⟩
      exact ⟨W, hp, ⟨_, hT⟩, rfl, hm⟩
    · rintro ⟨W, hp, k, hk, hm⟩
      exact ⟨W, hp, hk ▸ k.property, hm⟩
  rw [funext fun G => propext (he G)]
  exact gWith_simsLeadingKeyProfilePower_le V Subtype.val (fun _ : T => mixed) h₂

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsFixedMixedProfilePower_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsFixedMixedProfilePower_le
