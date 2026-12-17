module

public import Erdos1160.HigmanSimsActualWeightChart

import all Erdos1160.HigmanSimsStoredChartWeightAttachment

/-!
# Restricting a weighted layout to an initial segment
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {n k j j₁ j₂ d : ℕ} {base : SimsWeightChartLayout n k}

/-- The exact initial segment of labels retained at a weight cut. -/
structure SimsWeightChartTailLayout {n k : ℕ} (base : SimsWeightChartLayout n k) (cut : ℕ) where
  length : ℕ
  length_le : length ≤ n
  retained : ∀ a : Fin n, a.val < length ↔ cut ≤ base.weight a

namespace SimsWeightChartTailLayout

/-- The weight cutoff defines a unique initial segment of the labels. -/
theorem nonempty_ofCut (base : SimsWeightChartLayout n k) (cut : ℕ) :
    Nonempty (SimsWeightChartTailLayout base cut) := by
  obtain ⟨m, hm⟩ := exists_simsWeightCut_prefix base.weight base.antitone_weight cut
  refine ⟨⟨min m n, min_le_right _ _, fun a => ?_⟩⟩
  rw [lt_min_iff, hm a]
  exact ⟨And.left, fun ha => ⟨ha, a.isLt⟩⟩

/-- Take all labels whose weight is at least the cut. -/
noncomputable def ofCut (base : SimsWeightChartLayout n k) (cut : ℕ) :
    SimsWeightChartTailLayout base cut :=
  Classical.choice (nonempty_ofCut base cut)

/-- Restriction preserves the numeric labels of the initial segment. -/
def label (T : SimsWeightChartTailLayout base j) : Fin T.length ↪o Fin n :=
  OrderEmbedding.ofStrictMono (Fin.castLE T.length_le) fun _ _ h => h

@[simp]
theorem label_val (T : SimsWeightChartTailLayout base j) (a : Fin T.length) :
    (T.label a).val = a.val := rfl

theorem label_weight (T : SimsWeightChartTailLayout base j) (a : Fin T.length) :
    j ≤ base.weight (T.label a) :=
  (T.retained (T.label a)).mp a.isLt

/-- The labels hit by the prefix embedding are exactly the retained labels. -/
theorem mem_range_label (T : SimsWeightChartTailLayout base j) (a : Fin n) :
    a ∈ Set.range T.label ↔ j ≤ base.weight a := by
  constructor
  · rintro ⟨b, rfl⟩
    exact T.label_weight b
  · intro ha
    exact ⟨⟨a.val, (T.retained a).mpr ha⟩, Fin.ext rfl⟩

/-- Retained weights keep their original size. Earlier weights are empty. -/
def layerSize (_ : SimsWeightChartTailLayout base j) (d : ℕ) : ℕ :=
  if j ≤ d then base.layerSize d else 0

theorem layerSize_eq (T : SimsWeightChartTailLayout base j) (hd : j ≤ d) :
    T.layerSize d = base.layerSize d := ite_eq_left hd

theorem layerSize_eq_zero (T : SimsWeightChartTailLayout base j) (hd : ¬ j ≤ d) :
    T.layerSize d = 0 := ite_eq_right hd

/-- The local index of a retained layer is unchanged. -/
def layerCast (T : SimsWeightChartTailLayout base j) (hd : j ≤ d) :
    Fin (T.layerSize d) → Fin (base.layerSize d) :=
  Fin.cast (T.layerSize_eq hd)

/-- Locate a layer position in the retained prefix. -/
def locate (T : SimsWeightChartTailLayout base j) (d : ℕ) :
    Fin (T.layerSize d) ↪o Fin T.length :=
  if hd : j ≤ d then
    OrderEmbedding.ofStrictMono (fun p =>
      (base.locate d (T.layerCast hd p)).castLT ((T.retained _).mpr
        (by simpa only [base.locate_weight] using hd)))
      (by
        intro a b hab
        exact (base.locate d).strictMono (show T.layerCast hd a < T.layerCast hd b from hab))
  else
    OrderEmbedding.ofStrictMono (fun p => Fin.elim0 (Fin.cast (T.layerSize_eq_zero hd) p))
      (by intro a _ _; exact Fin.elim0 (Fin.cast (T.layerSize_eq_zero hd) a))

/-- A retained layer position names the same global label as before restriction. -/
theorem label_locate_eq (T : SimsWeightChartTailLayout base j) (hd : j ≤ d)
    (p : Fin (T.layerSize d)) :
    T.label (T.locate d p) = base.locate d (T.layerCast hd p) := by
  rw [locate, dite_eq_left hd]
  exact Fin.ext rfl

/-- Use the increasing labels of the initial segment as the retained layout. -/
def layout (T : SimsWeightChartTailLayout base j) (hj : k ≤ j) : SimsWeightChartLayout T.length j where
  weight a := base.weight (T.label a)
  positive := base.positive.trans_le hj
  min_weight := T.label_weight
  antitone_weight := base.antitone_weight.comp_monotone T.label.monotone
  layerSize := T.layerSize
  locate := T.locate
  locate_weight d p := by
    by_cases hd : j ≤ d
    · rw [T.label_locate_eq hd]
      exact base.locate_weight d (T.layerCast hd p)
    · exact Fin.elim0 (Fin.cast (T.layerSize_eq_zero hd) p)
  locate_cover a := by
    let b := T.label a
    have hd : j ≤ base.weight b := T.label_weight a
    obtain ⟨p, hp⟩ := base.locate_cover b
    let p' := Fin.cast (T.layerSize_eq hd).symm p
    refine ⟨p', T.label.injective ?_⟩
    change T.label (T.locate (base.weight b) p') = b
    rw [T.label_locate_eq hd]
    have he : T.layerCast hd p' = p := Fin.ext rfl
    rwa [he]

/-- A higher weight cut keeps a shorter initial segment. -/
theorem length_le_of_cut_le (T₂ : SimsWeightChartTailLayout base j₂)
    (T₁ : SimsWeightChartTailLayout base j₁) (hcut : j₁ ≤ j₂) : T₂.length ≤ T₁.length := by
  by_contra h
  have hl : T₁.length < T₂.length := Nat.lt_of_not_ge h
  let a : Fin n := ⟨T₁.length, hl.trans_le T₂.length_le⟩
  have ha : j₂ ≤ base.weight a := (T₂.retained a).mp hl
  exact (Nat.lt_irrefl T₁.length) ((T₁.retained a).mpr (hcut.trans ha))

/-- The labels at a higher cut include in the earlier tail in their fixed order. -/
def inclusion (T₂ : SimsWeightChartTailLayout base j₂)
    (T₁ : SimsWeightChartTailLayout base j₁) (hcut : j₁ ≤ j₂) : Fin T₂.length ↪o Fin T₁.length :=
  OrderEmbedding.ofStrictMono (Fin.castLE (T₂.length_le_of_cut_le T₁ hcut)) fun _ _ h => h

@[simp]
theorem label_inclusion_eq (T₂ : SimsWeightChartTailLayout base j₂)
    (T₁ : SimsWeightChartTailLayout base j₁) (hcut : j₁ ≤ j₂) (a : Fin T₂.length) :
    T₁.label (T₂.inclusion T₁ hcut a) = T₂.label a := Fin.ext rfl

/-- The nested inclusion sends a retained layer position to the same
position of that layer in the earlier tail. -/
theorem inclusion_locate_eq (T₂ : SimsWeightChartTailLayout base j₂)
    (T₁ : SimsWeightChartTailLayout base j₁) (hcut : j₁ ≤ j₂) (hd : j₂ ≤ d)
    (p : Fin (T₂.layerSize d)) :
    T₂.inclusion T₁ hcut (T₂.locate d p) =
      T₁.locate d (Fin.cast ((T₂.layerSize_eq hd).trans (T₁.layerSize_eq (hcut.trans hd)).symm) p) := by
  apply T₁.label.injective
  rw [T₂.label_inclusion_eq T₁ hcut, T₂.label_locate_eq hd, T₁.label_locate_eq (hcut.trans hd)]
  exact congrArg (base.locate d) (Fin.ext rfl)

end SimsWeightChartTailLayout

end Erdos1160.Higman
