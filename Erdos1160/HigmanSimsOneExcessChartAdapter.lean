module

public import Erdos1160.HigmanSimsFixedChartCommutator
public import Erdos1160.HigmanSimsOneChartNextCut
public import Erdos1160.HigmanSimsWeightedBracketCorrection
public import Erdos1160.HigmanSimsStrongSecondCoreRows
public import Erdos1160.HigmanSimsMatchedMixedFiberRecovery

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- Truncating compatible diagrams preserves matched membership even
when the two cuts have different excesses. -/
private theorem matchedAtCut_le_of_commutes {i j c d : ℕ} (hij : i ≤ j) (hcd : c ≤ d)
    (e : simsWeightStrip G i c ≃* simsWeightStrip H i c)
    (E : simsWeightStrip G j d ≃* simsWeightStrip H j d)
    (h : e.toMonoidHom.comp (simsWeightStripTruncate G hij hcd) =
      (simsWeightStripTruncate H hij hcd).comp E.toMonoidHom) :
    simsWeightMatchedAtCut E ≤ simsWeightMatchedAtCut e := by
  intro z hz
  obtain ⟨⟨hz₀, hz₁⟩, a, ha₀, ha₁⟩ := mem_simsMatchedPairs.mp hz
  let f := simsWeightStripTruncate G hij hcd
  let g := simsWeightStripTruncate H hij hcd
  refine mem_simsMatchedPairs.mpr
    ⟨⟨simsWeightSubgroup_antitone hij hz₀, simsWeightSubgroup_antitone hij hz₁⟩, f a, ?_, ?_⟩
  · change simsWeightCutMap G hcd (a : G ⧸ simsWeightSubgroup G d) = _
    rw [ha₀, simsWeightCutMap_projection]
  · change (e (f a) : H ⧸ simsWeightSubgroup H c) = _
    have he : e (f a) = g (E a) := DFunLike.congr_fun h a
    rw [he]
    change simsWeightCutMap H hcd (E a : H ⧸ simsWeightSubgroup H d) = _
    rw [ha₁, simsWeightCutMap_projection]

variable {n ξ : ℕ} {layout : SimsWeightChartLayout n 1}
variable {ord : List (Fin n)} {X : SimsStoredWeightChart G layout ord}
variable {Y : SimsStoredWeightChart H layout ord}

noncomputable abbrev simsOneExcessTail (layout : SimsWeightChartLayout n 1) (i : ℕ) :=
  SimsWeightChartTailLayout.ofCut layout i

abbrev SimsOneExcessPreserves {i c : ℕ} (hi : 1 ≤ i)
    (e : simsWeightStrip G i c ≃* simsWeightStrip H i c)
    (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord) :=
  ∀ p, e (simsWeightStripMap G i c ((simsOneExcessTail layout i).restrictMark hi X.actual p)) =
    simsWeightStripMap H i c ((simsOneExcessTail layout i).restrictMark hi Y.actual p)

private theorem lowerPrefix {c d : ℕ} (P : SimsStoredChartPrefix X Y d ξ) (hc : c ≤ d) :
    SimsStoredChartPrefix X Y c ξ :=
  ⟨fun j hj hc' => P.layer_blocks j hj (hc'.trans_le hc), P.power, P.bracket⟩

/-- All strip maps and diagrams in the mixed-fiber recovery theorem come
from one common ambient prefix of two independent actual charts. -/
structure SimsOneExcessComparisons
    (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord) (ξ : ℕ) where
  e₁ : simsWeightStrip G 1 (1 + ξ) ≃* simsWeightStrip H 1 (1 + ξ)
  e₂ : simsWeightStrip G 2 (3 + ξ) ≃* simsWeightStrip H 2 (3 + ξ)
  e₃ : simsWeightStrip G 3 (3 + ξ) ≃* simsWeightStrip H 3 (3 + ξ)
  E₃ : simsWeightStrip G 3 (3 + ξ + 1) ≃* simsWeightStrip H 3 (3 + ξ + 1)
  e₄ : simsWeightStrip G 4 (4 + ξ) ≃* simsWeightStrip H 4 (4 + ξ)
  mark₁ : SimsOneExcessPreserves (by decide) e₁ X Y
  mark₂ : SimsOneExcessPreserves (by decide) e₂ X Y
  markHigh : SimsOneExcessPreserves (by decide) E₃ X Y
  hR : simsWeightMatchedAtCut e₂ ≤ simsWeightMatchedPairs e₁
  hS : simsWeightMatchedPairs e₃ ≤ simsWeightMatchedPairs e₁
  hN : simsWeightMatchedPairs e₄ ≤ simsWeightMatchedPairs e₃
  hRS : ⁅simsWeightMatchedAtCut e₂, simsWeightMatchedPairs e₁⁆ ≤ simsWeightMatchedPairs e₃
  hSN : ⁅simsWeightMatchedPairs e₃, simsWeightMatchedPairs e₁⁆ ≤ simsWeightMatchedPairs e₄
  h23 : e₂.toMonoidHom.comp
      (simsWeightStripTruncate G (show 2 ≤ 3 from by decide) (le_rfl : 3 + ξ ≤ 3 + ξ)) =
    (simsWeightStripTruncate H (show 2 ≤ 3 from by decide) (le_rfl : 3 + ξ ≤ 3 + ξ)).comp e₃.toMonoidHom
  hLow : e₃.toMonoidHom.comp (simsWeightStripTruncate G (i := 3) (j := 3) le_rfl (Nat.le_succ (3 + ξ))) =
    (simsWeightStripTruncate H (i := 3) (j := 3) le_rfl (Nat.le_succ (3 + ξ))).comp E₃.toMonoidHom
  hNext : E₃.toMonoidHom.comp (simsWeightStripTruncate G (show 3 ≤ 4 from by decide)
      (show 3 + ξ + 1 ≤ 4 + ξ from by omega)) =
    (simsWeightStripTruncate H (show 3 ≤ 4 from by decide) (show 3 + ξ + 1 ≤ 4 + ξ from by omega)).comp e₄.toMonoidHom

theorem SimsStoredChartPrefix.oneExcessComparisons [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H]
    (P : SimsStoredChartPrefix X Y (3 + ξ + 1) ξ) :
    Nonempty (SimsOneExcessComparisons X Y ξ) := by
  let T := simsOneExcessTail layout
  obtain ⟨e₁, m₁⟩ := P.exists_tailComparison (T 1) le_rfl (Nat.le_add_right 1 ξ)
    (show 1 + ξ ≤ 3 + ξ + 1 from by omega) (Nat.le_succ (1 + ξ))
  obtain ⟨f₂, mf⟩ := P.exists_tailComparison (T 2) (by decide) (Nat.le_add_right 2 ξ)
    (show 2 + ξ ≤ 3 + ξ + 1 from by omega) (Nat.le_succ (2 + ξ))
  obtain ⟨e₂, m₂⟩ := P.exists_tailComparison (T 2) (by decide) (show 2 ≤ 3 + ξ from by omega)
    (Nat.le_succ (3 + ξ)) (show 3 + ξ ≤ 2 + ξ + 1 from by omega)
  obtain ⟨e₃, E₃, e₄, m₃, mE, m₄, hLow, hNext⟩ :=
    P.exists_nextCutComparisons (i := 3) (by decide)
  have h23 := (T 2).comparison_commutes (T 3) (by decide) (by decide) le_rfl
    X.actual Y.actual e₂ e₃ m₂ m₃
  have hR := matchedAtCut_le_of_commutes (by decide) (by omega) e₁ e₂
    ((T 1).comparison_commutes (T 2) le_rfl (by decide) (by omega) X.actual Y.actual e₁ e₂ m₁ m₂)
  have hS := matchedAtCut_le_of_commutes (by decide) (by omega) e₁ e₃
    ((T 1).comparison_commutes (T 3) le_rfl (by decide) (by omega) X.actual Y.actual e₁ e₃ m₁ m₃)
  have hN := matchedAtCut_le_of_commutes (by decide) (by omega) e₃ e₄
    ((T 3).comparison_commutes (T 4) (by decide) (by decide) (by omega) X.actual Y.actual e₃ e₄ m₃ m₄)
  have hf := matchedAtCut_le_of_commutes le_rfl (by omega) f₂ e₂
    ((T 2).comparison_commutes (T 2) (by decide) le_rfl (by omega) X.actual Y.actual f₂ e₂ mf m₂)
  have hbr := (lowerPrefix P (show 2 + 1 + ξ ≤ 3 + ξ + 1 from by omega)).matchedPairCommutator_of_marked
    (i := 2) (j := 1) (by decide) le_rfl f₂ e₁ e₃ mf m₁ m₃
  have hSN := (lowerPrefix P (show 3 + 1 + ξ ≤ 3 + ξ + 1 from by omega)).matchedPairCommutator_of_marked
    (i := 3) (j := 1) (by decide) le_rfl e₃ e₁ e₄ m₃ m₁ m₄
  exact ⟨⟨e₁, e₂, e₃, E₃, e₄, m₁, m₂, mE, hR, hS, hN,
    (commutator_mono_left hf).trans hbr, hSN, h23, hLow, hNext⟩⟩

abbrev simsOneExcessPair (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord)
    (p : Fin n) : G × H := ((X.actual.mark p : G), (Y.actual.mark p : H))

theorem SimsOneExcessComparisons.mark_mem (D : SimsOneExcessComparisons X Y ξ) (p : Fin n) :
    simsOneExcessPair X Y p ∈ simsWeightMatchedPairs D.e₁ := by
  let T := simsOneExcessTail layout 1
  obtain ⟨l, hl⟩ := (T.mem_range_label p).mpr (layout.min_weight p)
  subst p
  let u := T.restrictMark le_rfl X.actual l
  let v := T.restrictMark le_rfl Y.actual l
  exact mem_simsMatchedPairs.mpr ⟨⟨u.property, v.property⟩, simsWeightStripMap G 1 (1 + ξ) u,
    rfl, congrArg Subtype.val (D.mark₁ l)⟩

/-- Read just the current core/core digit in addition to the prior prefix.
No current mixed row is required for strong second membership. -/
theorem SimsOneExcessComparisons.core_mem [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H]
    (D : SimsOneExcessComparisons X Y ξ)
    (P : SimsStoredChartPrefix X Y (3 + ξ + 1) ξ)
    (i j : Fin n) (hi : layout.weight i = 1) (hj : layout.weight j = 1)
    (hc : ∀ a b, ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → a < b →
      ∀ p, layout.weight p = 2 + ξ → X.bracket a b p = Y.bracket a b p) :
    ⁅simsOneExcessPair X Y i, simsOneExcessPair X Y j⁆ ∈ simsWeightMatchedAtCut D.e₂ := by
  let T := simsOneExcessTail layout 2
  let left (p : Fin n) := (X.actual.mark p : G)
  let right (p : Fin n) := (Y.actual.mark p : H)
  have oriented (a b : Fin n) (hab : a < b)
      (hcase : (a = i ∧ b = j) ∨ (a = j ∧ b = i))
      (ha : layout.weight a = 1) (hb : layout.weight b = 1) :
      SimsStoredBracketRow left right layout.weight ord 2 (ξ + 1)
        (simsOneExcessPair X Y a) (simsOneExcessPair X Y b) := by
    let r : SimsStoredBracketRow left right layout.weight ord 2 ξ
        (simsOneExcessPair X Y a) (simsOneExcessPair X Y b) :=
      { coeff₀ := X.bracket a b
        coeff₁ := Y.bracket a b
        realizes₀ := by
          have h := congrArg (simsWeightSubgroup G 1).subtype (X.bracket_realized a b hab)
          simpa only [left, simsOneExcessPair, inverseFirstCommutator, map_commutatorElement,
            map_inv, map_evalPowerWord, Function.comp_def, Subgroup.subtype_apply] using h
        realizes₁ := by
          have h := congrArg (simsWeightSubgroup H 1).subtype (Y.bracket_realized a b hab)
          simpa only [right, simsOneExcessPair, inverseFirstCommutator, map_commutatorElement,
            map_inv, map_evalPowerWord, Function.comp_def, Subgroup.subtype_apply] using h
        below := fun p hp => ⟨X.bracket_weight a b p (by simpa only [ha, hb] using hp),
          Y.bracket_weight a b p (by simpa only [ha, hb] using hp)⟩
        prefix_eq := fun p hp hprior => P.bracket a b hab p
          (by simpa only [ha, hb] using hp) (by simpa only [ha, hb] using hprior) }
    exact r.extendExcess (hc a b hcase hab)
  let row : SimsStoredBracketRowInEitherOrder left right layout.weight ord 2 (ξ + 1)
      (simsOneExcessPair X Y i) (simsOneExcessPair X Y j) := by
    classical
    by_cases h : i < j
    · exact Sum.inl (oriented i j h (Or.inl ⟨rfl, rfl⟩) hi hj)
    by_cases heq : i = j
    · subst j
      exact Sum.inl (SimsStoredBracketRow.diagonal _ _ _ _ _ _)
    exact Sum.inr (oriented j i (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm heq))
      (Or.inr ⟨rfl, rfl⟩) hj hi)
  let x := T.restrictMark (by decide) X.actual
  let y := T.restrictMark (by decide) Y.actual
  have r := row.restrictTail T.label.toEmbedding (fun p => (x p : G)) (fun p => (y p : H))
    (fun _ => rfl) (fun _ => rfl) (le_rfl : 2 ≤ 2) (fun p hp => (T.mem_range_label p).mpr hp)
  have h3to2 := matchedAtCut_le_of_commutes (by decide) le_rfl D.e₂ D.e₃ D.h23
  exact simsStrongSecond_coreBracket_mem_of_storedRow D.e₂ x y D.mark₂ _ (D.hRS.trans h3to2)
    _ _ (T.restrictMark_weight (by decide) X.actual) (T.restrictMark_weight (by decide) Y.actual)
    (D.mark_mem i) (D.mark_mem j) r

/-- Restrict an original mixed coefficient row to the degree-three tail
without changing the evaluated ambient word. -/
theorem simsOneExcess_mixedRawWord {m : ℕ} {L : SimsWeightChartLayout m 1}
    (Z : SimsStoredWeightChart G L (List.finRange m)) (i j : Fin m)
    (hi : L.weight i = 2) (hj : L.weight j = 1) :
    let T := simsOneExcessTail L 3
    let row (p : Fin T.length) := Z.bracket i j (T.label p)
    inverseFirstCommutator (Z.actual.mark i : G) (Z.actual.mark j : G) =
      ((evalPowerWord (T.restrictMark (by decide) Z.actual)
        (simsStoredCoefficientWord (List.finRange T.length) row) : simsWeightSubgroup G 3) : G) := by
  intro T row
  have hij : i < j := by
    apply lt_of_not_ge
    intro h
    have hh := L.antitone_weight h
    rw [hi, hj] at hh
    exact (by decide : ¬ (2 ≤ 1)) hh
  have hzero (p : Fin m) (hp : p ∉ Set.range T.label.toEmbedding) : Z.bracket i j p = 0 := by
    apply Z.bracket_weight
    rw [hi, hj]
    exact lt_of_not_ge (fun h => hp ((T.mem_range_label p).mpr h))
  have hrest := simsEvalStoredWord_restrict T.label.toEmbedding (fun p => (Z.actual.mark p : G))
    (fun p => (T.restrictMark (by decide) Z.actual p : G)) (fun _ => rfl)
    (List.finRange m) (Z.bracket i j) hzero
  rw [simsRestrictStoredOrder_finRange] at hrest
  have he := congrArg (simsWeightSubgroup G 1).subtype (Z.bracket_realized i j hij)
  simp only [inverseFirstCommutator, map_commutatorElement, map_inv, map_evalPowerWord,
    Function.comp_def, Subgroup.subtype_apply] at he
  change _ = (simsWeightSubgroup G 3).subtype (evalPowerWord _ _)
  rw [map_evalPowerWord]
  exact he.trans hrest.symm

/-- An actual retained degree-two mark is in the strong second group,
regardless of which representative of its leading class was chosen. -/
theorem SimsOneExcessComparisons.secondMark_mem (D : SimsOneExcessComparisons X Y ξ)
    (p : Fin n) (hp : 2 ≤ layout.weight p) :
    simsOneExcessPair X Y p ∈ simsWeightMatchedAtCut D.e₂ := by
  let T := simsOneExcessTail layout 2
  obtain ⟨l, hl⟩ := (T.mem_range_label p).mpr hp
  subst p
  let u := T.restrictMark (by decide) X.actual l
  let v := T.restrictMark (by decide) Y.actual l
  exact mem_simsMatchedPairs.mpr ⟨⟨u.property, v.property⟩, simsWeightStripMap G 2 (3 + ξ) u,
    rfl, congrArg Subtype.val (D.mark₂ l)⟩

/-- The strong mixed slices read any marked representative of a leading
class. On raw core commutators they still satisfy the Hall-Witt equation. -/
theorem SimsOneExcessComparisons.slices_on_all {A : Type*} [CommGroup A] {s : ℕ}
    (D : SimsOneExcessComparisons X Y ξ) (x : Fin s → simsWeightMatchedPairs D.e₁)
    (hcore : ∀ a b, ⁅(x a : G × H), (x b : G × H)⁆ ∈ simsWeightMatchedAtCut D.e₂)
    (χ : simsWeightMatchedPairs D.e₃ →* A)
    (hχ : ∀ v : simsWeightMatchedPairs D.e₃, (v : G × H) ∈ simsWeightMatchedPairs D.e₄ → χ v = 1) :
    let π := (simsWeightStripMap G 2 3).comp (simsWeightMatchedAtCut_first D.e₂)
    let u (a b : Fin s) : simsWeightMatchedAtCut D.e₂ := ⟨⁅(x a : G × H), (x b : G × H)⁆, hcore a b⟩
    let v (y : simsWeightMatchedAtCut D.e₂) (k : Fin s) : simsWeightMatchedPairs D.e₃ :=
      ⟨inverseFirstCommutator (y : G × H) (x k : G × H),
        D.hRS (commutator_mem_commutator ((simsWeightMatchedAtCut D.e₂).inv_mem y.property)
          ((simsWeightMatchedPairs D.e₁).inv_mem (x k).property))⟩
    ∃ δ : Fin s → simsWeightStrip G 2 3 →* A,
      (∀ k y, δ k (π y) = χ (v y k)) ∧
      ∀ a b k, δ k (π (u a b)) * δ a (π (u b k)) * δ b (π (u k a)) = 1 := by
  intro π u v
  let P := simsWeightMatchedPairs D.e₁
  let R := (simsWeightMatchedAtCut D.e₂).subgroupOf P
  let S := (simsWeightMatchedPairs D.e₃).subgroupOf P
  let N := (simsWeightMatchedPairs D.e₄).subgroupOf P
  let f := Subgroup.subgroupOfEquivOfLe D.hR
  let g := Subgroup.subgroupOfEquivOfLe D.hS
  let p : R →* simsWeightStrip G 2 3 := π.comp f.toMonoidHom
  have hp : Function.Surjective p := (simsWeightStripMap_surjective G 2 3).comp
    ((simsWeightMatchedAtCut_first_surjective D.e₂).comp f.surjective)
  have hker : p.ker.map R.subtype ≤ S := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : f z ∈ π.ker := hz
    exact simsWeightMatchedAtCut_secondKer_le_third (Nat.le_add_right 3 ξ) D.e₂ D.e₃ D.h23
      (mem_map_of_mem (simsWeightMatchedAtCut D.e₂).subtype hz')
  have hrs : ⁅R, ⊤⁆ ≤ S := by
    apply commutator_le.mpr
    intro t ht w _
    exact D.hRS (commutator_mem_commutator ht w.property)
  have hsn : ⁅S, ⊤⁆ ≤ N := by
    apply commutator_le.mpr
    intro t ht w _
    exact D.hSN (commutator_mem_commutator ht w.property)
  have hx (a b : Fin s) : ⁅x a, x b⁆ ∈ R := hcore a b
  obtain ⟨δ, hδ, hcyc⟩ := exists_simsCyclicMixedSlices hrs hsn (fun _ hw => D.hN hw)
    (χ.comp g.toMonoidHom) (fun t ht => hχ (g t) ht) p hp hker x hx
  exact ⟨δ, fun k y => hδ k (f.symm y), hcyc⟩

/-- The inverse-first and raw inner brackets have the same ordinary
weight-two image. Their actual lifts can differ at the next degree. -/
theorem simsOneExcess_inverseFirst_leading (a b : G) :
    simsWeightProjection G 3 (inverseFirstCommutator a b) = simsWeightProjection G 3 ⁅a,b⁆ := by
  let q := simsWeightProjection G 3
  have hm : inverseFirstCommutator a b ∈ simsWeightSubgroup G 2 :=
    commutator_mem_commutator (mem_top _) (mem_top _)
  have hcent : q (inverseFirstCommutator a b) ∈ center (G ⧸ simsWeightSubgroup G 3) :=
    simsWeightProjection_mem_center (by decide : 0 < 2) hm
  have hraw : (a * b) * inverseFirstCommutator a b * (a * b)⁻¹ = ⁅a, b⁆ := by
    simp [inverseFirstCommutator, commutatorElement_def, mul_assoc]
  have he := congrArg q hraw
  simp only [map_mul, map_inv] at he
  rw [mem_center_iff.mp hcent (q a * q b), mul_assoc, mul_inv_cancel, mul_one] at he
  exact he

/-- Equality of the first leading class suffices for the actual stored rows.
In particular the sorted defining marks may use the exact inverse-first
commutators in both groups, including every positive excess. -/
theorem simsOneExcess_actualMixedRows_eq [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H]
    {s r : ℕ}
    (X : SimsStoredWeightChart G layout (List.finRange n))
    (Y : SimsStoredWeightChart H layout (List.finRange n))
    (P : SimsStoredChartPrefix X Y (3 + ξ + 1) ξ)
    (core : Fin s → Fin n) (lower : Fin r → Fin n) (a b : Fin r → Fin s)
    (hab : ∀ j, a j < b j)
    (hw : ∀ k, layout.weight (core k) = 1) (hl : ∀ j, layout.weight (lower j) = 2)
    (hcharge : ∀ t u, core t < core u → ∀ p, layout.weight p = 2 + ξ →
      X.bracket (core t) (core u) p = Y.bracket (core t) (core u) p)
    (hcover : ∀ p : Fin (layout.layerSize 2), ∃ j, lower j = layout.locate 2 p)
    (hseed : ∀ j, simsWeightProjection G 3 (X.actual.mark (lower j) : G) =
      simsWeightProjection G 3 ⁅(X.actual.mark (core (a j)) : G), (X.actual.mark (core (b j)) : G)⁆)
    (hbx : ∀ k j p, layout.weight p ≤ 3 + ξ →
      X.bracket (lower j) (core k) p < X.actual.rawRadix p)
    (hby : ∀ k j p, layout.weight p ≤ 3 + ξ →
      Y.bracket (lower j) (core k) p < Y.actual.rawRadix p) :
    let T := simsOneExcessTail layout 3
    let ix (p : Fin (T.layerSize (3 + ξ))) := T.label (T.locate (3 + ξ) p)
    let U (k : Fin s) (j : Fin r) (p : Fin (T.layerSize (3 + ξ))) := X.bracket (lower j) (core k) (ix p)
    let V (k : Fin s) (j : Fin r) (p : Fin (T.layerSize (3 + ξ))) := Y.bracket (lower j) (core k) (ix p)
    (∀ k j, k ≤ b j → U k j = V k j) → ∀ k j, U k j = V k j := by
  intro T ix U V hsel
  obtain ⟨D⟩ := P.oneExcessComparisons
  let x (k : Fin s) : simsWeightMatchedPairs D.e₁ :=
    ⟨simsOneExcessPair X Y (core k), D.mark_mem (core k)⟩
  have hcore (v w : Fin s) : ⁅(x v : G × H), (x w : G × H)⁆ ∈ simsWeightMatchedAtCut D.e₂ := by
    apply D.core_mem P (core v) (core w) (hw v) (hw w)
    intro i j hcase hlt p hp
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcharge v w hlt p hp
    · exact hcharge w v hlt p hp
  let AX := T.restrictActual (by decide) X.actual
  let AY := T.restrictActual (by decide) Y.actual
  let rx (k : Fin s) (j : Fin r) (p : Fin T.length) := X.bracket (lower j) (core k) (T.label p)
  let ry (k : Fin s) (j : Fin r) (p : Fin T.length) := Y.bracket (lower j) (core k) (T.label p)
  have bx (k : Fin s) (j : Fin r) (p : Fin T.length) (hp : (T.layout (by decide)).weight p ≤ 3 + ξ) :
      rx k j p < AX.rawRadix p := by
    change _ < (T.restrictActual (by decide) X.actual).rawRadix p
    rw [T.restrictActual_rawRadix]
    exact hbx k j _ hp
  have by' (k : Fin s) (j : Fin r) (p : Fin T.length) (hp : (T.layout (by decide)).weight p ≤ 3 + ξ) :
      ry k j p < AY.rawRadix p := by
    change _ < (T.restrictActual (by decide) Y.actual).rawRadix p
    rw [T.restrictActual_rawRadix]
    exact hby k j _ hp
  have blocks (j : ℕ) (hj : 3 ≤ j) (hj' : j < 3 + ξ + 1) :
      List.ofFn (AX.radixExponent j) = List.ofFn (AY.radixExponent j) := by
    change List.ofFn ((T.restrictActual (by decide) X.actual).radixExponent j) =
      List.ofFn ((T.restrictActual (by decide) Y.actual).radixExponent j)
    rw [T.restrictActual_blocks (by decide) X.actual hj, T.restrictActual_blocks (by decide) Y.actual hj]
    exact P.layer_blocks j (by omega) hj'
  let q := simsWeightStripTruncate H (i := 3) (j := 3) le_rfl (Nat.le_succ (3 + ξ))
  have hK : q.ker ≤ center (simsWeightStrip H 3 (3 + ξ + 1)) :=
    simsWeightStripTruncate_next_ker_le_center H ((show 0 < 3 from by decide).trans_le (Nat.le_add_right 3 ξ))
  let : CommGroup q.ker :=
    { (inferInstance : Group q.ker) with
      mul_comm := fun u v => Subtype.ext (mem_center_iff.mp (hK v.property) _) }
  obtain ⟨χ, hχ, hread⟩ := exists_simsNextCutCharacter_of_boundedRows AX AY D.e₃ D.E₃ D.e₄
    D.markHigh blocks D.hLow (by omega) D.hNext
  let π := (simsWeightStripMap G 2 3).comp (simsWeightMatchedAtCut_first D.e₂)
  let u (i j : Fin s) : simsWeightMatchedAtCut D.e₂ := ⟨⁅(x i : G × H), (x j : G × H)⁆, hcore i j⟩
  let B (i j : Fin s) := π (u i j)
  let y (j : Fin r) : simsWeightMatchedAtCut D.e₂ :=
    ⟨simsOneExcessPair X Y (lower j), D.secondMark_mem _ (hl j).ge⟩
  let v (k : Fin s) (j : Fin r) : simsWeightMatchedPairs D.e₃ :=
    ⟨inverseFirstCommutator (y j : G × H) (x k : G × H),
      D.hRS (commutator_mem_commutator ((simsWeightMatchedAtCut D.e₂).inv_mem (y j).property)
        ((simsWeightMatchedPairs D.e₁).inv_mem (x k).property))⟩
  obtain ⟨δ, hδ, hcyc⟩ := D.slices_on_all x hcore χ hχ
  have hπ (j : Fin r) : π (y j) = B (a j) (b j) := Subtype.ext (hseed j)
  have hgen : closure (Set.range fun j => B (a j) (b j)) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← X.actual.layer_generates 2 (by decide)]
    apply closure_mono
    rintro _ ⟨p, rfl⟩
    obtain ⟨j, hj⟩ := hcover p
    refine ⟨j, ?_⟩
    change B (a j) (b j) = _
    rw [← hπ j]
    apply Subtype.ext
    change simsWeightProjection G 3 (X.actual.mark (lower j) : G) =
      simsWeightProjection G 3 (X.actual.mark (layout.locate 2 p) : G)
    rw [hj]
  have hword₀ (k : Fin s) (j : Fin r) :
      simsMatchedPairStripFst D.e₃ (3 + ξ + 1) (v k j) =
        simsWeightStripMap G 3 (3 + ξ + 1) (evalPowerWord AX.mark
          (simsStoredCoefficientWord (List.finRange T.length) (rx k j))) := by
    apply Subtype.ext
    exact congrArg (simsWeightProjection G (3 + ξ + 1))
      (simsOneExcess_mixedRawWord X (lower j) (core k) (hl j) (hw k))
  have hword₁ (k : Fin s) (j : Fin r) :
      simsMatchedPairStripSnd D.e₃ (3 + ξ + 1) (v k j) =
        simsWeightStripMap H 3 (3 + ξ + 1) (evalPowerWord AY.mark
          (simsStoredCoefficientWord (List.finRange T.length) (ry k j))) := by
    apply Subtype.ext
    exact congrArg (simsWeightProjection H (3 + ξ + 1))
      (simsOneExcess_mixedRawWord Y (lower j) (core k) (hl j) (hw k))
  apply simsMixedArray_eq_of_cyclicSlices U V B a b hab hgen δ hcyc _ hsel
  intro k j
  have he : δ k (B (a j) (b j)) = χ (v k j) := (congrArg (δ k) (hπ j)).symm.trans (hδ k (y j))
  rw [he]
  exact (hread (v k j) (rx k j) (ry k j) (bx k j) (by' k j) (hword₀ k j) (hword₁ k j)).trans
    ⟨fun h => funext h, fun h => congrFun h⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.simsOneExcess_actualMixedRows_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsOneExcess_actualMixedRows_eq
