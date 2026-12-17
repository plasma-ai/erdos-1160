module

public import Erdos1160.HigmanSimsFixedProfileCount
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
meta import Lean.Elab.Tactic.Omega

/-!
# Counting leading slices with restricted first-layer tables
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {n s : ℕ} {L : SimsWeightChartLayout n 1}

/-- Weight-two output coordinates at every strict pair of first-layer marks. -/
abbrev SimsFirstBinaryTable (L : SimsWeightChartLayout n 1) :=
  Fin (L.layerSize 2) → {q : Fin (L.layerSize 1) × Fin (L.layerSize 1) // q.1 < q.2} → ZMod 2

/-- Read the actual stored digits in matrix row and strict-pair column order. -/
def SimsStoredWeightChart.firstBinaryTable {G : Type*} [Group G]
    (X : SimsStoredWeightChart G L (List.finRange n)) : SimsFirstBinaryTable L :=
  fun t q => (X.bracket (L.locate 1 q.val.1) (L.locate 1 q.val.2) (L.locate 2 t) : ZMod 2)

variable {R : Type} [Group R] [Finite R] [Group.IsNilpotent R]
variable {P : SimsCurrentSites L s} {Z : SimsStoredWeightChart R L (List.finRange n)}

omit [Finite R] in
private theorem firstDigits_eq_of_table_eq (W V : SimsCurrentWitness P Z 0)
    (h₂ : ∀ t, Z.actual.radixExponent 2 t = 1) (he : W.chart.firstBinaryTable = V.chart.firstBinaryTable)
    (a b : Fin (L.layerSize 1)) (hab : a < b) (t : Fin (L.layerSize 2)) :
    W.chart.bracket (L.locate 1 a) (L.locate 1 b) (L.locate 2 t) =
      V.chart.bracket (L.locate 1 a) (L.locate 1 b) (L.locate 2 t) := by
  have bound (U : SimsCurrentWitness P Z 0) : U.chart.bracket (L.locate 1 a) (L.locate 1 b) (L.locate 2 t) < 2 := by
    have h := (U.digits (L.locate 1 a) (L.locate 1 b) ((L.locate 1).strictMono hab) 2 t).isLt
    change U.chart.bracket (L.locate 1 a) (L.locate 1 b) (L.locate 2 t) < Z.actual.rawRadix (L.locate 2 t) at h
    rw [Z.actual.rawRadix_locate 2 (by decide), h₂, pow_one] at h
    exact h
  have h := congrArg (fun f : SimsFirstBinaryTable L => (f t ⟨(a, b), hab⟩).val) he
  simpa only [SimsStoredWeightChart.firstBinaryTable, ZMod.val_natCast_of_lt (bound W),
    ZMod.val_natCast_of_lt (bound V)] using h

/-- The stored, nondefining mixed leading digits at the selected sites. -/
def SimsStoredWeightChart.selectedMixedTable {G : Type*} [Group G]
    (X : SimsStoredWeightChart G L (List.finRange n)) (P : SimsCurrentSites L s) :
    P.Mixed → Fin (L.layerSize 3) → ℕ :=
  fun i t => X.bracket (L.locate 2 (P.mixedSite i).1) (P.mark (P.mixedSite i).2) (L.locate 3 t)

/-- The leading digit cost of the core rows whose first mark has weight at least three. -/
noncomputable def SimsCurrentSites.higherLeadingCost (_P : SimsCurrentSites L s)
    (e : ∀ i, Fin (L.layerSize i) → ℕ) : ℕ :=
  ∑ p : SimsCurrentSites.Higher L, (∑ t, e (L.weight p.val + 1) t) * s

/-- The residual leading rows after fixing a complete first table are the selected
mixed rows and the higher core rows. -/
noncomputable def SimsCurrentSites.leadingTailCost (P : SimsCurrentSites L s)
    (e : ∀ i, Fin (L.layerSize i) → ℕ) : ℕ :=
  let h := fun i => ∑ t, e i t
  h 3 * ((simsSelectedThirdPositions P.b).card - L.layerSize 3) +
    ∑ p : SimsCurrentSites.Higher L, h (L.weight p.val + 1) * s

/-- A finite key recovering the first and selected mixed tables is charged once,
including when several keys have the same first table. -/
theorem card_simsLeadingSlices_le_of_key {K : Type*} [Finite K]
    (h₂ : ∀ t, Z.actual.radixExponent 2 t = 1)
    (qualifies : ∀ {G : Type} [Group G] [Finite G], SimsStoredWeightChart G L (List.finRange n) → Prop)
    (key : {W : SimsCurrentWitness P Z 0 // qualifies W.chart} → K)
    (hkey : ∀ W V, key W = key V → W.val.chart.firstBinaryTable = V.val.chart.firstBinaryTable ∧
      W.val.chart.selectedMixedTable P = V.val.chart.selectedMixedTable P) :
    Nat.card (SimsRealizedLeadingSlicesMatching P Z qualifies) ≤
      Nat.card K * 2 ^ P.higherLeadingCost Z.actual.radixExponent := by
  classical
  let M := SimsRealizedLeadingSlicesMatching P Z qualifies
  let H := (p : SimsCurrentSites.Higher L) → Fin s → SimsCurrentDigits Z.actual (L.weight p.val + 1)
  let W (x : M) := Classical.choose x.property
  have hw (x : M) : (W x).val.slice = x.val := Classical.choose_spec x.property
  let encode (x : M) : K × H := (key (W x), (W x).val.inside.2.2)
  have hinj : Function.Injective encode := by
    intro x y he
    obtain ⟨table, mixed⟩ := hkey _ _ (congrArg Prod.fst he)
    have digits := firstDigits_eq_of_table_eq (W x).val (W y).val h₂ table
    have paid : (W x).val.inside = (W y).val.inside := by
      refine Prod.ext ?_ (Prod.ext ?_ (congrArg (fun r : K × H => r.2) he))
      · funext i t
        exact Fin.ext (digits _ _ i.val.val.property t)
      · funext i t
        exact Fin.ext (congrFun (congrFun mixed i) t)
    have outside : (W x).val.leadingOutside = (W y).val.leadingOutside := by
      funext o
      exact ((W x).val.leadingOutside_eq_iff (W y).val o).mpr (digits _ _ o.property)
    apply Subtype.ext
    rw [← hw x, ← hw y]
    funext p q hpq t
    exact Fin.ext ((W x).val.leadingBracket_eq_of_paid (W y).val paid outside p q hpq _ (L.locate_weight _ t))
  refine (Nat.card_le_card_of_injective encode hinj).trans_eq ?_
  rw [Nat.card_prod]
  congr 1
  change Nat.card ((p : SimsCurrentSites.Higher L) → Fin s → SimsCurrentDigits Z.actual (L.weight p.val + 1)) = _
  rw [Nat.card_pi]
  have hh (p : SimsCurrentSites.Higher L) : Nat.card (Fin s → SimsCurrentDigits Z.actual (L.weight p.val + 1)) =
      2 ^ ((∑ t, Z.actual.radixExponent (L.weight p.val + 1) t) * s) := by
    rw [Nat.card_fun, Nat.card_fin, card_simsCurrentDigits Z.actual (Nat.succ_pos _), pow_mul]
  simp only [hh, Finset.prod_pow_eq_pow_sum, SimsCurrentSites.higherLeadingCost]

/-- A permitted first table, the selected mixed digits, and the higher core
digits determine the entire homogeneous slice of every qualified witness. -/
theorem card_simsLeadingSlices_le_of_firstTables (T : Set (SimsFirstBinaryTable L))
    (h₂ : ∀ t, Z.actual.radixExponent 2 t = 1)
    (qualifies : ∀ {G : Type} [Group G] [Finite G], SimsStoredWeightChart G L (List.finRange n) → Prop)
    (hT : ∀ W : SimsCurrentWitness P Z 0, qualifies W.chart → W.chart.firstBinaryTable ∈ T) :
    Nat.card (SimsRealizedLeadingSlicesMatching P Z qualifies) ≤
      Nat.card T * 2 ^ P.leadingTailCost Z.actual.radixExponent := by
  let D := P.Mixed → SimsCurrentDigits Z.actual 3
  let key (W : {W : SimsCurrentWitness P Z 0 // qualifies W.chart}) : T × D :=
    (⟨W.val.chart.firstBinaryTable, hT _ W.property⟩, W.val.inside.2.1)
  refine (card_simsLeadingSlices_le_of_key h₂ (@qualifies) key (fun W V he => ?_)).trans_eq ?_
  · refine ⟨congrArg (fun k : T × D => k.1.val) he, ?_⟩
    funext i t
    exact congrArg (fun k : T × D => (k.2 i t).val) he
  · rw [Nat.card_prod, Nat.mul_assoc]
    change Nat.card T * (Nat.card (P.Mixed → SimsCurrentDigits Z.actual 3) * _) = _
    rw [Nat.card_fun, P.card_mixed, card_simsCurrentDigits Z.actual (by decide : 0 < 3),
      ← pow_mul, ← pow_add]
    rfl

/-- The first table and the higher core rows determine the slice when
qualifying witnesses with the same first table agree at every selected mixed site. -/
theorem card_simsLeadingSlices_le_of_firstTables_fixedMixed (T : Set (SimsFirstBinaryTable L))
    (h₂ : ∀ t, Z.actual.radixExponent 2 t = 1)
    (qualifies : ∀ {G : Type} [Group G] [Finite G], SimsStoredWeightChart G L (List.finRange n) → Prop)
    (hT : ∀ W : SimsCurrentWitness P Z 0, qualifies W.chart → W.chart.firstBinaryTable ∈ T)
    (hmixed : ∀ W V : SimsCurrentWitness P Z 0, qualifies W.chart → qualifies V.chart →
      W.chart.firstBinaryTable = V.chart.firstBinaryTable → W.chart.selectedMixedTable P = V.chart.selectedMixedTable P) :
    Nat.card (SimsRealizedLeadingSlicesMatching P Z qualifies) ≤ Nat.card T * 2 ^ P.higherLeadingCost Z.actual.radixExponent := by
  let key (W : {W : SimsCurrentWitness P Z 0 // qualifies W.chart}) : T :=
    ⟨W.val.chart.firstBinaryTable, hT _ W.property⟩
  apply card_simsLeadingSlices_le_of_key h₂ (@qualifies) key
  intro W V he
  have htab := congrArg Subtype.val he
  exact ⟨htab, hmixed W.val V.val W.property V.property htab⟩

omit [Finite R] in
/-- Attach a bound for qualifying leading slices to the common breadth profile
and its positive-excess continuations. -/
theorem gWith_le_simsRestrictedLeading_of_cover {m : ℕ}
    (qualifies : ∀ {G : Type} [Group G] [Finite G], SimsStoredWeightChart G L (List.finRange n) → Prop)
    (K H : ℕ) (hlead : Nat.card (SimsRealizedLeadingSlicesMatching P Z qualifies) ≤ K * 2 ^ H)
    (b : ℕ → ℕ) (hb : ∀ W : SimsCurrentWitness P Z 0, qualifies W.chart → ∀ u, 0 < u → P.breadth W.chart.actual u = b u)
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
        qualifies X) :
    gWith family (2 ^ m) ≤ K * 2 ^ (H +
      ∑ j ∈ Finset.range (c - 2), P.positiveExcessCost anchor.chart.actual (j + 1)) := by
  have hdepth (p q t : Fin n) : L.weight t - (L.weight p + L.weight q) < c - 2 + 1 := by
    have hp := L.min_weight p
    have hq := L.min_weight q
    have ht := hweight t
    omega
  have hrad (W : SimsCurrentWitness P Z 0) : W.chart.actual.radixExponent = Z.actual.radixExponent := by
    funext u t
    have hi : 1 ≤ u := by simpa only [L.locate_weight] using L.min_weight (L.locate u t)
    exact congrFun (List.ofFn_injective ((W.prior.allCuts_of_weight_lt SimsCurrentWitness.cap (u + 1)).layer_blocks
      u hi (Nat.lt_succ_self u))) t
  have hcost (W : SimsCurrentWitness P Z 0) (hW : qualifies W.chart) :
      (∑ j ∈ Finset.range (c - 2), P.positiveExcessCost W.chart.actual (j + 1)) ≤
        ∑ j ∈ Finset.range (c - 2), P.positiveExcessCost anchor.chart.actual (j + 1) := by
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    have hpos : 0 < 2 + (j + 1) := by omega
    simp only [SimsCurrentSites.positiveExcessCost, hrad W, hrad anchor, hb W hW _ hpos, ha _ hpos]
  refine (gWith_le_simsLeadingSlicesMatching_mul_of_cost (P := P) (Z := Z)
    (@qualifies) family hdepth hcost hcover).trans ?_
  apply (Nat.mul_le_mul_right _ hlead).trans_eq
  rw [Nat.mul_assoc, ← pow_add]

/-- A class family covered by these tables pays for each first table once, then for
the other leading digits and the realized fixed-profile continuations. -/
theorem gWith_le_simsRestrictedFirstTables_of_cover {m : ℕ} (T : Set (SimsFirstBinaryTable L))
    (h₂ : ∀ t, Z.actual.radixExponent 2 t = 1) (b : ℕ → ℕ)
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
        X.firstBinaryTable ∈ T ∧ (∀ u, 0 < u → P.breadth X.actual u = b u)) :
    gWith family (2 ^ m) ≤ Nat.card T * 2 ^ (P.leadingTailCost Z.actual.radixExponent +
      ∑ j ∈ Finset.range (c - 2), P.positiveExcessCost anchor.chart.actual (j + 1)) := by
  let qualifies {G : Type} [Group G] [Finite G] (X : SimsStoredWeightChart G L (List.finRange n)) :=
    X.firstBinaryTable ∈ T ∧ ∀ u, 0 < u → P.breadth X.actual u = b u
  exact gWith_le_simsRestrictedLeading_of_cover (@qualifies) _ _
    (card_simsLeadingSlices_le_of_firstTables T h₂ (@qualifies) (fun _ h => h.1))
    b (fun _ h => h.2) anchor ha family c hweight hcover

/-- A fixed selected mixed table leaves the higher core digits at zero excess.
The class fibre pays the usual sum of positive-excess costs. -/
theorem gWith_le_simsRestrictedFirstTables_fixedMixed_of_cover {m : ℕ} (T : Set (SimsFirstBinaryTable L))
    (mixed : P.Mixed → Fin (L.layerSize 3) → ℕ)
    (h₂ : ∀ t, Z.actual.radixExponent 2 t = 1) (b : ℕ → ℕ)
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
        X.firstBinaryTable ∈ T ∧ X.selectedMixedTable P = mixed ∧ (∀ u, 0 < u → P.breadth X.actual u = b u)) :
    gWith family (2 ^ m) ≤ Nat.card T * 2 ^ (P.higherLeadingCost Z.actual.radixExponent +
      ∑ j ∈ Finset.range (c - 2), P.positiveExcessCost anchor.chart.actual (j + 1)) := by
  let qualifies {G : Type} [Group G] [Finite G] (X : SimsStoredWeightChart G L (List.finRange n)) :=
    X.firstBinaryTable ∈ T ∧ X.selectedMixedTable P = mixed ∧ ∀ u, 0 < u → P.breadth X.actual u = b u
  exact gWith_le_simsRestrictedLeading_of_cover (@qualifies) _ _
    (card_simsLeadingSlices_le_of_firstTables_fixedMixed T h₂ (@qualifies) (fun _ h => h.1)
      (fun _ _ hW hV _ => hW.2.1.trans hV.2.1.symm))
    b (fun _ h => h.2.2) anchor ha family c hweight hcover

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsLeadingSlices_le_of_firstTables' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsLeadingSlices_le_of_firstTables

/--
info: 'Erdos1160.Higman.gWith_le_simsRestrictedFirstTables_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_le_simsRestrictedFirstTables_of_cover

/--
info: 'Erdos1160.Higman.gWith_le_simsRestrictedFirstTables_fixedMixed_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_le_simsRestrictedFirstTables_fixedMixed_of_cover
