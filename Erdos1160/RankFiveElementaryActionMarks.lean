module

public import Erdos1160.ElementaryEightPairActions

import all Erdos1160.ElementaryEightPairActions
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Two commuting actions on the elementary group of order eight

The two types of Klein four action have either a common image line or a
common fixed plane. Finite column calculations normalize the action and
describe all square-one automorphisms commuting with the two generators.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Multiplicative coordinates for the elementary Frattini kernel. -/
abbrev RankFiveElementaryKernelEight := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

/-- Multiplicative coordinates for the two active generators. -/
abbrev RankFiveElementaryActivePair := Multiplicative (ZMod 2 × ZMod 2)

private def lineSecondColumns : Cols := ((1, 0, 0), (1, 1, 0), (0, 0, 1))

private def planeSecondColumns : Cols := ((1, 0, 0), (0, 1, 0), (0, 1, 1))

/-- The first generator of either normalized action. -/
@[no_expose] noncomputable def rankFiveElementaryLineFirst : MulAut RankFiveElementaryKernelEight := firstInvolution

/-- The second generator of the common-image-line action. -/
@[no_expose] noncomputable def rankFiveElementaryLineSecond : MulAut RankFiveElementaryKernelEight :=
  columnsAut lineSecondColumns (by decide +kernel)

/-- The second generator of the common-fixed-plane action. -/
@[no_expose] noncomputable def rankFiveElementaryPlaneSecond : MulAut RankFiveElementaryKernelEight :=
  columnsAut planeSecondColumns (by decide +kernel)

private theorem first_columns : columns rankFiveElementaryLineFirst = involutionColumns := by
  unfold rankFiveElementaryLineFirst firstInvolution
  rw [columns_columnsAut]

private theorem line_second_columns : columns rankFiveElementaryLineSecond = lineSecondColumns :=
  columns_columnsAut _ _

private theorem plane_second_columns : columns rankFiveElementaryPlaneSecond = planeSecondColumns :=
  columns_columnsAut _ _

/-- The first normalized generator is a nonidentity involution. -/
theorem rankFiveElementaryLineFirst_ne_one : rankFiveElementaryLineFirst ≠ 1 := by
  intro h
  have he := first_columns.symm.trans ((congrArg columns h).trans columns_one)
  exact (by decide +kernel : involutionColumns ≠ identityColumns) he

/-- The second normalized generator is nonidentity. -/
theorem rankFiveElementaryLineSecond_ne_one : rankFiveElementaryLineSecond ≠ 1 := by
  intro h
  have he := line_second_columns.symm.trans ((congrArg columns h).trans columns_one)
  exact (by decide +kernel : lineSecondColumns ≠ identityColumns) he

/-- The first normalized generator has square one. -/
theorem rankFiveElementaryLineFirst_sq : rankFiveElementaryLineFirst ^ 2 = 1 := by
  apply columns_injective
  rw [pow_two, columns_mul, first_columns, columns_one]
  decide +kernel

/-- The first marked generator adds the third coordinate to the first. -/
theorem rankFiveElementaryLineFirst_apply (x : RankFiveElementaryKernelEight) :
    (rankFiveElementaryLineFirst x).toAdd = (x.toAdd.1 + x.toAdd.2.2, x.toAdd.2) := by
  have h := apply_columns rankFiveElementaryLineFirst x.toAdd
  rw [first_columns] at h
  exact h.symm.trans ((by decide +kernel : ∀ v : Vec,
    applyColumns involutionColumns v = (v.1 + v.2.2, v.2)) x.toAdd)

/-- The second marked generator adds the second coordinate to the first. -/
theorem rankFiveElementaryLineSecond_apply (x : RankFiveElementaryKernelEight) :
    (rankFiveElementaryLineSecond x).toAdd = (x.toAdd.1 + x.toAdd.2.1, x.toAdd.2) := by
  have h := apply_columns rankFiveElementaryLineSecond x.toAdd
  rw [line_second_columns] at h
  exact h.symm.trans ((by decide +kernel : ∀ v : Vec,
    applyColumns lineSecondColumns v = (v.1 + v.2.1, v.2)) x.toAdd)

private def NormalizingSecond (b c : Cols) : Prop :=
  Nondegenerate c ∧
  columnProduct involutionColumns c = columnProduct c involutionColumns ∧
  (columnProduct b c = columnProduct c lineSecondColumns ∨
    columnProduct b c = columnProduct c planeSecondColumns)

private instance (b c : Cols) : Decidable (NormalizingSecond b c) := by
  unfold NormalizingSecond
  infer_instance

private def NormalizingInput (b : Cols) : Prop :=
  columnProduct b b = identityColumns ∧ b ≠ identityColumns ∧ b ≠ involutionColumns ∧
    columnProduct involutionColumns b = columnProduct b involutionColumns

private instance (b : Cols) : Decidable (NormalizingInput b) := by
  unfold NormalizingInput
  infer_instance

set_option maxRecDepth 8192 in
private theorem normalize_second_columns (b : Cols) (h : NormalizingInput b) :
    ∃ c : Cols, NormalizingSecond b c := by
  have hc := (by decide +kernel : ∀ b : Cols,
    (if NormalizingInput b then decide (∃ c : Cols, NormalizingSecond b c) else true) = true) b
  rw [ite_eq_left h] at hc
  exact of_decide_eq_true hc

/-- Two distinct nonidentity commuting involutions can be marked by the
common-image-line pair or the common-fixed-plane pair. -/
theorem exists_rankFive_elementary_pair_marks (a b : MulAut RankFiveElementaryKernelEight)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (ha₁ : a ≠ 1) (hb₁ : b ≠ 1) (hab : a ≠ b)
    (hcomm : Commute a b) :
    ∃ e : MulAut RankFiveElementaryKernelEight,
      MulAut.conj e a = rankFiveElementaryLineFirst ∧
      (MulAut.conj e b = rankFiveElementaryLineSecond ∨
        MulAut.conj e b = rankFiveElementaryPlaneSecond) := by
  obtain ⟨d, hd⟩ := (normalize_involution a ha).resolve_left ha₁
  have hd' : MulAut.conj d a = rankFiveElementaryLineFirst := hd
  let b' := MulAut.conj d b
  have hb₂' : b' ^ 2 = 1 := by change (MulAut.conj d b) ^ 2 = 1; rw [← map_pow, hb, map_one]
  have hb₁' : columns b' ≠ identityColumns := by
    intro h
    apply hb₁
    have he : b' = 1 := columns_injective (h.trans columns_one.symm)
    exact (MulAut.conj d).injective (he.trans (map_one (MulAut.conj d)).symm)
  have hab' : columns b' ≠ involutionColumns := by
    intro h
    exact hab ((MulAut.conj d).injective (hd'.trans
      (columns_injective (first_columns.trans h.symm))))
  have hc : columnProduct involutionColumns (columns b') = columnProduct (columns b') involutionColumns := by
    rw [← first_columns, ← columns_mul, ← columns_mul, ← hd']
    exact congrArg columns (hcomm.map (MulAut.conj d).toMonoidHom).eq
  obtain ⟨c, hE, hc₁, hc₂⟩ :=
    normalize_second_columns (columns b') ⟨columns_square b' hb₂', hb₁', hab', hc⟩
  let e := (columnsAut c hE)⁻¹
  have hfirst : MulAut.conj e rankFiveElementaryLineFirst = rankFiveElementaryLineFirst :=
    conj_of_columns hE (by rwa [first_columns])
  have he (x : MulAut RankFiveElementaryKernelEight) :
      MulAut.conj (e * d) x = MulAut.conj e (MulAut.conj d x) :=
    DFunLike.congr_fun (map_mul MulAut.conj e d) x
  refine ⟨e * d, by rw [he, hd', hfirst], ?_⟩
  rw [he]
  change MulAut.conj e b' = rankFiveElementaryLineSecond ∨
    MulAut.conj e b' = rankFiveElementaryPlaneSecond
  rcases hc₂ with h | h
  · exact Or.inl (conj_of_columns hE (by rwa [line_second_columns]))
  · exact Or.inr (conj_of_columns hE (by rwa [plane_second_columns]))

private def lineActionColumns (p : ZMod 2 × ZMod 2) : Cols :=
  ((1, 0, 0), (p.2, 1, 0), (p.1, 0, 1))

private theorem lineActionColumns_nondegenerate : ∀ p, Nondegenerate (lineActionColumns p) := by
  decide +kernel

private theorem lineActionColumns_mul : ∀ p q : ZMod 2 × ZMod 2,
    lineActionColumns (p + q) = columnProduct (lineActionColumns p) (lineActionColumns q) := by
  decide +kernel

/-- The common-image-line action with its two binary coordinates. -/
@[no_expose] noncomputable def rankFiveElementaryLineAction :
    RankFiveElementaryActivePair →* MulAut RankFiveElementaryKernelEight where
  toFun p := columnsAut (lineActionColumns p.toAdd) (lineActionColumns_nondegenerate _)
  map_one' := columns_injective (by rw [columns_columnsAut, columns_one]; decide +kernel)
  map_mul' p q := columns_injective (by
    rw [columns_mul, columns_columnsAut, columns_columnsAut, columns_columnsAut]
    exact lineActionColumns_mul p.toAdd q.toAdd)

private theorem lineAction_columns (p : RankFiveElementaryActivePair) :
    columns (rankFiveElementaryLineAction p) = lineActionColumns p.toAdd := by
  change columns (columnsAut _ (lineActionColumns_nondegenerate p.toAdd)) = _
  rw [columns_columnsAut]

/-- Each parameter pair induces a distinct marked action. -/
theorem rankFiveElementaryLineAction_injective : Function.Injective rankFiveElementaryLineAction := by
  intro p q hp
  have h := congrArg columns hp
  rw [lineAction_columns, lineAction_columns] at h
  exact Multiplicative.toAdd.injective (Prod.ext
    (congrArg (fun c : Cols => c.2.2.1) h) (congrArg (fun c : Cols => c.2.1.1) h))

/-- The first standard parameter is the first marked generator. -/
theorem rankFiveElementaryLineAction_first :
    rankFiveElementaryLineAction (Multiplicative.ofAdd (1, 0)) = rankFiveElementaryLineFirst := by
  apply columns_injective
  rw [lineAction_columns, first_columns]
  decide +kernel

/-- The second standard parameter is the second marked generator. -/
theorem rankFiveElementaryLineAction_second :
    rankFiveElementaryLineAction (Multiplicative.ofAdd (0, 1)) = rankFiveElementaryLineSecond := by
  apply columns_injective
  rw [lineAction_columns, line_second_columns]
  decide +kernel

private def CentralizingInput (s c : Cols) : Prop :=
  columnProduct c c = identityColumns ∧
    columnProduct involutionColumns c = columnProduct c involutionColumns ∧
    columnProduct s c = columnProduct c s

private instance (s c : Cols) : Decidable (CentralizingInput s c) := by
  unfold CentralizingInput
  infer_instance

set_option maxRecDepth 8192 in
private theorem line_centralizing_columns (c : Cols) (h : CentralizingInput lineSecondColumns c) :
    ∃ p : ZMod 2 × ZMod 2, c = lineActionColumns p := by
  have hc := (by decide +kernel : ∀ c : Cols, (if CentralizingInput lineSecondColumns c then
    decide (∃ p : ZMod 2 × ZMod 2, c = lineActionColumns p) else true) = true) c
  rw [ite_eq_left h] at hc
  exact of_decide_eq_true hc

/-- A square-one automorphism commuting with both common-line generators
is contained in their four-element action group. -/
theorem rankFive_elementary_line_centralizing
    (b : MulAut RankFiveElementaryKernelEight) (hb : b ^ 2 = 1)
    (h₁ : Commute rankFiveElementaryLineFirst b) (h₂ : Commute rankFiveElementaryLineSecond b) :
    b ∈ rankFiveElementaryLineAction.range := by
  have hc₁ := congrArg columns h₁.eq
  have hc₂ := congrArg columns h₂.eq
  simp only [columns_mul, first_columns] at hc₁
  simp only [columns_mul, line_second_columns] at hc₂
  obtain ⟨p, hp⟩ := line_centralizing_columns (columns b) ⟨columns_square b hb, hc₁, hc₂⟩
  exact ⟨Multiplicative.ofAdd p, columns_injective ((lineAction_columns _).trans hp.symm)⟩

private def thirdCoordinate : RankFiveElementaryKernelEight →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd x.toAdd.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The plane on which both generators of the second action act trivially. -/
@[no_expose] def rankFiveElementaryFixedPlane : Subgroup RankFiveElementaryKernelEight := thirdCoordinate.ker

/-- The marked plane is proper. -/
theorem rankFiveElementaryFixedPlane_ne_top : rankFiveElementaryFixedPlane ≠ ⊤ := by
  intro h
  have hz : Multiplicative.ofAdd (0, 0, 1) ∈ rankFiveElementaryFixedPlane := h ▸ mem_top _
  change (1 : ZMod 2) = 0 at hz
  exact one_ne_zero hz

private def PlaneFixedColumns (c : Cols) : Prop :=
  c = identityColumns ∨ ∀ v : Vec, v.2.2 = 0 ↔ applyColumns c v = v

private instance (c : Cols) : Decidable (PlaneFixedColumns c) := by
  unfold PlaneFixedColumns
  infer_instance

set_option maxRecDepth 8192 in
private theorem plane_centralizing_columns (c : Cols) (h : CentralizingInput planeSecondColumns c) :
    PlaneFixedColumns c := by
  have hc := (by decide +kernel : ∀ c : Cols, (if CentralizingInput planeSecondColumns c then
    decide (PlaneFixedColumns c) else true) = true) c
  rw [ite_eq_left h] at hc
  exact of_decide_eq_true hc

/-- Every nontrivial square-one automorphism commuting with both plane
generators fixes exactly their common plane. -/
theorem rankFive_elementary_plane_centralizing
    (b : MulAut RankFiveElementaryKernelEight) (hb : b ^ 2 = 1)
    (h₁ : Commute rankFiveElementaryLineFirst b) (h₂ : Commute rankFiveElementaryPlaneSecond b) :
    b = 1 ∨ ∀ x, x ∈ rankFiveElementaryFixedPlane ↔ b x = x := by
  have hc₁ := congrArg columns h₁.eq
  have hc₂ := congrArg columns h₂.eq
  simp only [columns_mul, first_columns] at hc₁
  simp only [columns_mul, plane_second_columns] at hc₂
  rcases plane_centralizing_columns (columns b) ⟨columns_square b hb, hc₁, hc₂⟩ with h | h
  · exact Or.inl (columns_injective (h.trans columns_one.symm))
  · right
    intro x
    change x.toAdd.2.2 = 0 ↔ b x = x
    rw [h, apply_columns, Multiplicative.toAdd.injective.eq_iff]
    rfl

private theorem card_common_line_fixed_columns :
    Fintype.card {v : Vec // applyColumns involutionColumns v = v ∧ applyColumns lineSecondColumns v = v} = 2 := by
  decide +kernel

/-- The common fixed subgroup of the marked line action has order two. -/
theorem card_rankFive_elementary_line_common_fixed :
    Nat.card {x : RankFiveElementaryKernelEight //
      rankFiveElementaryLineFirst x = x ∧ rankFiveElementaryLineSecond x = x} = 2 := by
  let e : {x : RankFiveElementaryKernelEight //
      rankFiveElementaryLineFirst x = x ∧ rankFiveElementaryLineSecond x = x} ≃
      {v : Vec // applyColumns involutionColumns v = v ∧ applyColumns lineSecondColumns v = v} :=
    Multiplicative.toAdd.subtypeEquiv (fun x => by
      rw [← first_columns, ← line_second_columns, apply_columns, apply_columns,
        Multiplicative.toAdd.injective.eq_iff, Multiplicative.toAdd.injective.eq_iff]
      rfl)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact card_common_line_fixed_columns

end Erdos1160

/-- info: 'Erdos1160.exists_rankFive_elementary_pair_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_rankFive_elementary_pair_marks

/-- info: 'Erdos1160.rankFive_elementary_line_centralizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankFive_elementary_line_centralizing

/-- info: 'Erdos1160.rankFive_elementary_plane_centralizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankFive_elementary_plane_centralizing
