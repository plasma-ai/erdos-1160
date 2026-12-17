module

public import Erdos1160.HigmanSimsFixedProfileCount

meta import Lean.Elab.Tactic.Omega

/-!
# The group count with a complete sharp leading profile
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {R : Type} [Group R] [Finite R] [Group.IsNilpotent R]
variable {n s : ℕ} {L : SimsWeightChartLayout n 1}
variable {P : SimsCurrentSites L s} {Z : SimsStoredWeightChart R L (List.finRange n)}

omit [Finite R] [Group.IsNilpotent R] in
private theorem radixExponent_eq_zeroExcess (W : SimsCurrentWitness P Z 0) :
    W.chart.actual.radixExponent = Z.actual.radixExponent := by
  funext u t
  have hi : 1 ≤ u := by simpa only [L.locate_weight] using L.min_weight (L.locate u t)
  exact congrFun (List.ofFn_injective ((W.prior.allCuts_of_weight_lt SimsCurrentWitness.cap (u + 1)).layer_blocks
    u hi (Nat.lt_succ_self u))) t

/-- For realized data of fixed breadth, both the sharp leading cost and
the later excess cost are determined before choosing the ambient group. -/
theorem gWith_le_simsLeadingProfile_of_cover {m : ℕ} (b : ℕ → ℕ)
    (anchor : SimsCurrentWitness P Z 0) (ha : ∀ u, 0 < u → P.breadth anchor.chart.actual u = b u)
    (family : FiniteGrp.{0} → Prop) (c : ℕ) (hweight : ∀ t, L.weight t ≤ c)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → family G →
      ∃ X : SimsStoredWeightChart G L (List.finRange n),
        SimsStoredChartPrefix X Z (Finset.univ.sup L.weight + 1) 0 ∧
        (∀ p t, X.power p t < X.actual.rawRadix t) ∧
        (∀ p q, p < q → ∀ t, X.bracket p q t < X.actual.rawRadix t) ∧
        (∀ j, X.bracket (P.mark (P.a j)) (P.mark (P.b j)) = fun t => if t = L.locate 2 j then 1 else 0) ∧
        (∀ z, X.bracket (L.locate 2 (P.thirdSite z).1) (P.mark (P.thirdSite z).2) =
          fun t => if t = L.locate 3 z then 1 else 0) ∧
        ∀ u, 0 < u → P.breadth X.actual u = b u) :
    let h := fun u => ∑ t, Z.actual.radixExponent u t
    gWith family (2 ^ m) ≤ Nat.card (SimsRealizedLeadingRows P Z (b 2)) *
      2 ^ ((∑ u ∈ Finset.Icc 3 c,
        min (L.layerSize u * (s * h (u + 1))) (s * (b u * (h u + h (u + 1) - b u + 1)))) +
        ∑ j ∈ Finset.range (c - 2), P.positiveExcessCost anchor.chart.actual (j + 1)) := by
  intro h
  have hdepth (p q t : Fin n) : L.weight t - (L.weight p + L.weight q) < c - 2 + 1 := by
    have hp := L.min_weight p
    have hq := L.min_weight q
    have ht := hweight t
    omega
  have hcost (W : SimsCurrentWitness P Z 0) (hW : ∀ u, 0 < u → P.breadth W.chart.actual u = b u) :
      (∑ j ∈ Finset.range (c - 2), P.positiveExcessCost W.chart.actual (j + 1)) ≤
        ∑ j ∈ Finset.range (c - 2), P.positiveExcessCost anchor.chart.actual (j + 1) := by
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    have hpos : 0 < 2 + (j + 1) := by omega
    simp only [SimsCurrentSites.positiveExcessCost, radixExponent_eq_zeroExcess W,
      radixExponent_eq_zeroExcess anchor, hW _ hpos, ha _ hpos]
  have hb (u : ℕ) (hu : u ∈ Finset.Icc 3 c) : b u ≤ ∑ t, Z.actual.radixExponent (u + 1) t := by
    have hpos : 0 < u := (by decide : 0 < 3).trans_le (Finset.mem_Icc.mp hu).1
    have hbound := (P.breadth_le_min anchor.chart.actual hpos).trans (min_le_right _ _)
    rw [ha u hpos, radixExponent_eq_zeroExcess anchor] at hbound
    exact hbound
  refine (gWith_le_simsLeadingSlicesAtBreadths_mul_of_cost b family hdepth hcost hcover).trans ?_
  apply (Nat.mul_le_mul_right _ (card_simsRealizedLeadingSlicesAtBreadths_le P Z b c hweight hb)).trans_eq
  rw [Nat.mul_assoc, ← pow_add]

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_le_simsLeadingProfile_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_le_simsLeadingProfile_of_cover
