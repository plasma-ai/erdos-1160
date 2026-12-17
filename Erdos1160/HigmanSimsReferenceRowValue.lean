module

public import Erdos1160.HigmanSimsDefectStoredChartRows

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement
attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H] {n ξ : ℕ}
variable {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
variable {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord}

/-- The contribution of a slot to a consecutive factor. Strictly heavier marks project to zero. -/
def SimsActualWeightChart.sliceMark (Y : SimsActualWeightChart H layout) (c : ℕ) (p : Fin n) :
    SimsReadAddLayer H c :=
  if h : c ≤ layout.weight p then Y.homogeneousMark c p h else 0

/-- Evaluate a row in the ordinary factor using the target chart's actual ordered marks. -/
def SimsActualWeightChart.sliceValue (Y : SimsActualWeightChart H layout) (c : ℕ)
    (ord : List (Fin n)) (r : Fin n → ℕ) : SimsReadAddLayer H c :=
  (ord.map fun p => r p • Y.sliceMark c p).sum

private theorem simsBracketStored_prod {A : Type*} [Group A] (x : Fin n → A) (l : List (Fin n)) (r : Fin n → ℕ) :
    evalPowerWord x (simsStoredCoefficientWord l r) = (l.map fun p => x p ^ r p).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases hp : r p = 0
    · simpa [simsStoredCoefficientWord, evalPowerWord, hp] using ih
    · simpa [simsStoredCoefficientWord, evalPowerWord, hp] using congrArg (fun z => x p ^ r p * z) ih

/-- One letter of the ordered word lies in the low graph and has its exact current-layer read. -/
private theorem simsRowLetter (S : SimsDefectSystem G H ξ) {m : ℕ} (hm : 0 < m)
    (hmark : SimsOneExcessPreserves hm (S.cut m hm).high X Y)
    (p : Fin n) (r t : ℕ) (hbelow : layout.weight p < m → r = 0 ∧ t = 0)
    (heq : m ≤ layout.weight p → layout.weight p < m + ξ → r = t) :
    ∃ v : S.F m, (v : G × H) = ((X.actual.mark p : G) ^ r, (Y.actual.mark p : H) ^ t) ∧
      Additive.ofMul ((S.cut m hm).read hm v) =
        t • Y.actual.sliceMark (m + ξ) p - r • Y.actual.sliceMark (m + ξ) p := by
  let T := S.cut m hm
  by_cases hmp : m ≤ layout.weight p
  · have hpair := simsStoredChart_pair_mem hm T.high hmark p hmp
    let g : S.F m := ⟨simsOneExcessPair X Y p, S.high_le m hm hpair⟩
    have hg : T.read hm g = 1 := T.read_high hm g hpair
    by_cases hc : m + ξ ≤ layout.weight p
    · let y := (Y.actual.mark p : H)
      have hy : y ∈ simsWeightSubgroup H (m + ξ) := simsWeightSubgroup_antitone hc (Y.actual.mark_weight p)
      have hlow : ((1 : G), y) ∈ S.F m := by
        rw [S.low_eq m hm]
        exact (simsMatched_rightOnly_iff (Nat.le_add_right m ξ) T.low y).mpr hy
      let e : S.F m := ⟨(1, y), hlow⟩
      have hread : Additive.ofMul (T.read hm e) = Y.actual.sliceMark (m + ξ) p := by
        rw [SimsActualWeightChart.sliceMark, dite_eq_left hc]
        apply congrArg Additive.ofMul
        exact Subtype.ext (T.read_right hm e rfl)
      refine ⟨g ^ r * (e ^ r)⁻¹ * e ^ t, Prod.ext ?_ ?_, ?_⟩
      · change (X.actual.mark p : G) ^ r * ((1 : G) ^ r)⁻¹ * 1 ^ t = _
        simp
      · change y ^ r * (y ^ r)⁻¹ * y ^ t = y ^ t
        simp
      · change Additive.ofMul (T.read hm _) = _
        simp only [map_mul (T.read hm), map_inv (T.read hm), map_pow (T.read hm), hg, one_pow, one_mul]
        change -(r • Additive.ofMul (T.read hm e)) + t • Additive.ofMul (T.read hm e) = _
        rw [hread]
        abel
    · have hrt := heq hmp (lt_of_not_ge hc)
      subst t
      refine ⟨g ^ r, rfl, ?_⟩
      change Additive.ofMul (T.read hm (g ^ r)) = _
      rw [map_pow, hg, one_pow, sub_self]; rfl
  · obtain ⟨rfl, rfl⟩ := hbelow (lt_of_not_ge hmp)
    exact ⟨1, by simp; rfl, by simp⟩

/-- Multiply the letter reads, preserving their original order in both realizations. -/
private theorem simsReadRow_prod {A : Type*} [AddCommGroup A] {F : Subgroup (G × H)}
    (χ : F →* Multiplicative A) (v : Fin n → F) (x : Fin n → G) (y : Fin n → H)
    (w : Fin n → A) (r t : Fin n → ℕ)
    (hv : ∀ p, (v p : G × H) = (x p ^ r p, y p ^ t p))
    (hχ : ∀ p, (χ (v p)).toAdd = t p • w p - r p • w p) (l : List (Fin n)) :
    (((l.map v).prod : F) : G × H) = ((l.map fun p => x p ^ r p).prod, (l.map fun p => y p ^ t p).prod) ∧
      (χ (l.map v).prod).toAdd = (l.map fun p => t p • w p).sum - (l.map fun p => r p • w p).sum := by
  induction l with
  | nil => simp; rfl
  | cons p l ih =>
    constructor
    · simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, hv p, ih.1, Prod.mk_mul_mk]
    · simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, toAdd_mul, hχ p, ih.2]
      abel

private theorem simsStoredBracket_real_prod (Z : SimsStoredWeightChart G layout ord) (p q : Fin n) (hpq : p < q) :
    inverseFirstCommutator (Z.actual.mark p : G) (Z.actual.mark q : G) =
      (ord.map fun a => (Z.actual.mark a : G) ^ Z.bracket p q a).prod := by
  rw [← simsBracketStored_prod]
  have h := congrArg (simsWeightSubgroup G 1).subtype (Z.bracket_realized p q hpq)
  simpa only [inverseFirstCommutator, map_commutatorElement, map_inv, map_evalPowerWord,
    Subgroup.subtype_apply, Function.comp_def] using h

/-- A marked defect reads the target's cutoff word minus the source's cutoff word,
both evaluated on the target's actual consecutive-layer marks. -/
theorem SimsDefectSystem.operation_eq_sliceValue_sub (S : SimsDefectSystem G H ξ) {C i j : ℕ}
    (P : SimsStoredChartPrefix X Y C ξ) (hmarks : ∀ a ha, SimsOneExcessPreserves ha (S.cut a ha).high X Y)
    (hi : 0 < i) (hj : 0 < j) (p q : Fin n) (hpq : p < q) (hp : layout.weight p = i) (hq : layout.weight q = j) :
    S.operation i j (Y.actual.homogeneousMark i p hp.ge) (Y.actual.homogeneousMark j q hq.ge) =
      Y.actual.sliceValue (i + j + ξ) ord (Y.bracket p q) - Y.actual.sliceValue (i + j + ξ) ord (X.bracket p q) := by
  let m := i + j
  have hm : 0 < m := Nat.add_pos_left hi j
  have hx := simsStoredChart_pair_mem hi (S.cut i hi).high (hmarks i hi) p hp.ge
  have hy := simsStoredChart_pair_mem hj (S.cut j hj).high (hmarks j hj) q hq.ge
  let x : S.F i := ⟨simsOneExcessPair X Y p, S.high_le i hi hx⟩
  let y : S.F j := ⟨simsOneExcessPair X Y q, S.high_le j hj hy⟩
  let z := simsFilteredCommutator S.anti S.bracket hi hj le_rfl x⁻¹ y⁻¹
  let χ := (S.cut m hm).read hm
  have hletters (a : Fin n) := simsRowLetter S hm (hmarks m hm) a (X.bracket p q a) (Y.bracket p q a)
    (fun h => ⟨X.bracket_weight p q a (by simpa only [hp, hq, m] using h),
      Y.bracket_weight p q a (by simpa only [hp, hq, m] using h)⟩)
    (fun ha hc => P.bracket p q hpq a (by simpa only [hp, hq, m] using ha)
      (by rw [hp, hq]; dsimp [m] at ha hc; omega))
  choose v hv hval using hletters
  have hprod := simsReadRow_prod (A := SimsReadAddLayer H (m + ξ))
    (χ := χ) v (fun a => (X.actual.mark a : G)) (fun a => (Y.actual.mark a : H))
    (Y.actual.sliceMark (m + ξ)) (X.bracket p q) (Y.bracket p q) hv hval ord
  have he : z = (ord.map v).prod := by
    apply Subtype.ext
    exact (Prod.ext (simsStoredBracket_real_prod X p q hpq) (simsStoredBracket_real_prod Y p q hpq)).trans hprod.1.symm
  rw [S.operation_read hi hj _ _ x y hx hy rfl rfl]
  change Additive.ofMul (χ (simsFilteredCommutator S.anti S.bracket hi hj le_rfl x y)) = _
  rw [← simsFilteredChar_inverseFirst S.anti S.bracket hi hj χ (S.kills_next m hm) x y]
  change Additive.ofMul (χ z) = _
  rw [he]
  exact hprod.2

end Erdos1160.Higman
