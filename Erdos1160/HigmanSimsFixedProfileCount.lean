module

public import Erdos1160.HigmanSimsActualLeadingRecovery
public import Erdos1160.HigmanSimsPositiveExcessCost
public import Erdos1160.HigmanSimsSharpLeadingCount

meta import Lean.Elab.Tactic.Omega

/-!
# Counting group classes from complete leading slices and their continuations
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {R : Type} [Group R] [Group.IsNilpotent R]
variable {n s : ℕ} {L : SimsWeightChartLayout n 1}
variable {P : SimsCurrentSites L s} {Z : SimsStoredWeightChart R L (List.finRange n)}

namespace SimsCurrentWitness

/-- Equality of complete leading slices fixes the stored prefix at excess one. -/
theorem leadingPrefix_of_slice_eq (W V : SimsCurrentWitness P Z 0) (he : W.slice = V.slice) :
    SimsStoredChartPrefix W.chart V.chart (Finset.univ.sup L.weight + 1) 1 := by
  let common := W.commonPrefix V
  refine ⟨common.layer_blocks, common.power, ?_⟩
  intro p q hpq t ht hu
  have hweight : L.weight t = L.weight p + L.weight q + 0 := by omega
  obtain ⟨u, hu⟩ := L.locate_of_weight hweight
  have hrow := congrArg (fun a => (a p q hpq u).val) he
  change W.chart.bracket p q (L.locate _ u) = V.chart.bracket p q (L.locate _ u) at hrow
  simpa only [hu] using hrow

end SimsCurrentWitness

/-- Complete leading slices whose realizing chart satisfies the specified restriction. -/
noncomputable abbrev SimsRealizedLeadingSlicesMatching (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n))
    (qualifies : ∀ {G : Type} [Group G] [Finite G], SimsStoredWeightChart G L (List.finRange n) → Prop) :=
  Set.range (fun W : {W : SimsCurrentWitness P Z 0 // qualifies W.chart} => W.val.slice)

/-- Count a covered group family by its permitted full leading slices and their continuations. -/
theorem gWith_le_simsLeadingSlicesMatching_mul_of_cost {m k cost : ℕ}
    (qualifies : ∀ {G : Type} [Group G] [Finite G], SimsStoredWeightChart G L (List.finRange n) → Prop)
    (family : FiniteGrp.{0} → Prop) (hdepth : ∀ p q t, L.weight t - (L.weight p + L.weight q) < k + 1)
    (hcost : ∀ W : SimsCurrentWitness P Z 0, qualifies W.chart →
      (∑ j ∈ Finset.range k, P.positiveExcessCost W.chart.actual (j + 1)) ≤ cost)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → family G →
      ∃ X : SimsStoredWeightChart G L (List.finRange n),
        SimsStoredChartPrefix X Z (Finset.univ.sup L.weight + 1) 0 ∧
        (∀ p t, X.power p t < X.actual.rawRadix t) ∧
        (∀ p q, p < q → ∀ t, X.bracket p q t < X.actual.rawRadix t) ∧
        (∀ j, X.bracket (P.mark (P.a j)) (P.mark (P.b j)) = fun t => if t = L.locate 2 j then 1 else 0) ∧
        (∀ z, X.bracket (L.locate 2 (P.thirdSite z).1) (P.mark (P.thirdSite z).2) =
          fun t => if t = L.locate 3 z then 1 else 0) ∧
        qualifies X) :
    gWith family (2 ^ m) ≤ Nat.card (SimsRealizedLeadingSlicesMatching P Z qualifies) * 2 ^ cost := by
  classical
  let S := SimsRealizedLeadingSlicesMatching P Z qualifies
  let ref (x : S) := Classical.choose x.property
  have href (x : S) : (ref x).val.slice = x.val := Classical.choose_spec x.property
  let C := Σ x : S, SimsRealizedBracketPrefix P (ref x).val.chart k
  let code (c : C) : SimsStoredWeightChartCode :=
    { size := n
      layout := L
      radixExponent := Z.actual.radixExponent
      power := Z.power
      bracket := fun p q t => (c.2.val p q t).val }
  apply (gWith_le_nat_card_of_simsStoredWeightChartCode code family ?_).trans
  · let : Fintype S := Fintype.ofFinite _
    calc
      Nat.card C = ∑ x : S, Nat.card (SimsRealizedBracketPrefix P (ref x).val.chart k) := Nat.card_sigma
      _ ≤ ∑ _x : S, 2 ^ cost := by
        apply Finset.sum_le_sum
        intro x _
        exact (SimsRealizedBracketPrefix.card_le_two_pow_sum_cost P (ref x).val.chart k).trans
          (Nat.pow_le_pow_right (by decide) (hcost (ref x).val (ref x).property))
      _ = _ := by
        rw [Nat.card_eq_fintype_card (α := S)]
        simp [S]
  · intro G hG hFamily
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    obtain ⟨X, hprior, hpow, hbr, hsecond, hthird, hwidth⟩ := hcover G hG hFamily
    let W : SimsCurrentWitness P Z 0 :=
      { carrier := G
        chart := X
        prior := hprior
        boundedPower := hpow
        bounded := hbr
        second := hsecond
        third := hthird }
    let x : S := ⟨W.slice, ⟨⟨W, hwidth⟩, rfl⟩⟩
    let U : SimsCurrentWitness P (ref x).val.chart 1 :=
      { carrier := G
        chart := X
        prior := W.leadingPrefix_of_slice_eq (ref x).val (href x).symm
        boundedPower := hpow
        bounded := hbr
        second := hsecond
        third := hthird }
    let a : C := ⟨x, ⟨U.prefixDigits k, ⟨U, rfl⟩⟩⟩
    refine ⟨a, X, ?_, hprior.power, ?_⟩
    · intro j
      apply List.ofFn_inj.mpr
      funext t
      have hw := L.locate_weight j t
      have h₁ := L.min_weight (L.locate j t)
      have hcap := SimsCurrentWitness.cap (L := L) (L.locate j t)
      exact congrFun (List.ofFn_inj.mp (hprior.layer_blocks j (by omega) (by omega))) t
    · intro p q hpq t
      change X.bracket p q t = (U.prefixDigits k p q t).val
      by_cases hsum : L.weight p + L.weight q ≤ L.weight t
      · simp only [SimsCurrentWitness.prefixDigits, dite_eq_left
          (And.intro hpq (And.intro hsum (hdepth p q t)))]
        rfl
      · have hn : ¬(p < q ∧ L.weight p + L.weight q ≤ L.weight t ∧
            L.weight t - (L.weight p + L.weight q) < k + 1) := fun h => hsum h.2.1
        simp only [SimsCurrentWitness.prefixDigits, dite_eq_right hn]
        exact X.bracket_weight p q t (Nat.lt_of_not_ge hsum)

/-- A bound on later costs for all realized leading slices gives a class count
for groups admitting the specified initial data and second-layer breadth. -/
theorem gWith_le_simsLeadingSlices_mul_of_cost {m b k cost : ℕ}
    (family : FiniteGrp.{0} → Prop) (hweight : ∀ t, L.weight t < k + 1)
    (hcost : ∀ W : SimsCurrentWitness P Z 0, P.breadth W.chart.actual 2 = b →
      (∑ j ∈ Finset.range k, P.positiveExcessCost W.chart.actual (j + 1)) ≤ cost)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → family G →
      ∃ X : SimsStoredWeightChart G L (List.finRange n),
        SimsStoredChartPrefix X Z (Finset.univ.sup L.weight + 1) 0 ∧
        (∀ p t, X.power p t < X.actual.rawRadix t) ∧
        (∀ p q, p < q → ∀ t, X.bracket p q t < X.actual.rawRadix t) ∧
        (∀ j, X.bracket (P.mark (P.a j)) (P.mark (P.b j)) = fun t => if t = L.locate 2 j then 1 else 0) ∧
        (∀ z, X.bracket (L.locate 2 (P.thirdSite z).1) (P.mark (P.thirdSite z).2) =
          fun t => if t = L.locate 3 z then 1 else 0) ∧
        P.breadth X.actual 2 = b) :
    gWith family (2 ^ m) ≤ Nat.card (SimsRealizedLeadingSlices P Z b) * 2 ^ cost :=
  gWith_le_simsLeadingSlicesMatching_mul_of_cost (P := P) (Z := Z) (fun X => P.breadth X.actual 2 = b)
    family (fun _ _ t => (Nat.sub_le _ _).trans_lt (hweight t)) hcost hcover

/-- The same complete chart count with the entire breadth profile fixed. -/
theorem gWith_le_simsLeadingSlicesAtBreadths_mul_of_cost {m k cost : ℕ} (b : ℕ → ℕ)
    (family : FiniteGrp.{0} → Prop) (hdepth : ∀ p q t, L.weight t - (L.weight p + L.weight q) < k + 1)
    (hcost : ∀ W : SimsCurrentWitness P Z 0, (∀ u, 0 < u → P.breadth W.chart.actual u = b u) →
      (∑ j ∈ Finset.range k, P.positiveExcessCost W.chart.actual (j + 1)) ≤ cost)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → family G →
      ∃ X : SimsStoredWeightChart G L (List.finRange n),
        SimsStoredChartPrefix X Z (Finset.univ.sup L.weight + 1) 0 ∧
        (∀ p t, X.power p t < X.actual.rawRadix t) ∧
        (∀ p q, p < q → ∀ t, X.bracket p q t < X.actual.rawRadix t) ∧
        (∀ j, X.bracket (P.mark (P.a j)) (P.mark (P.b j)) = fun t => if t = L.locate 2 j then 1 else 0) ∧
        (∀ z, X.bracket (L.locate 2 (P.thirdSite z).1) (P.mark (P.thirdSite z).2) =
          fun t => if t = L.locate 3 z then 1 else 0) ∧
        ∀ u, 0 < u → P.breadth X.actual u = b u) :
    gWith family (2 ^ m) ≤ Nat.card (SimsRealizedLeadingSlicesAtBreadths P Z b) * 2 ^ cost :=
  gWith_le_simsLeadingSlicesMatching_mul_of_cost (P := P) (Z := Z) (fun X => ∀ u, 0 < u → P.breadth X.actual u = b u)
    family hdepth hcost hcover

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_le_simsLeadingSlices_mul_of_cost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_le_simsLeadingSlices_mul_of_cost

/--
info: 'Erdos1160.Higman.gWith_le_simsLeadingSlicesAtBreadths_mul_of_cost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_le_simsLeadingSlicesAtBreadths_mul_of_cost
