module

public import Erdos1160.HigmanSimsActualChartBracketAssembly
public import Erdos1160.HigmanSimsWeightChartTailLayout

import all Erdos1160.HigmanSimsStoredChartWords

/-!
# Restricting one actual stored marking to higher weights
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G H A : Type*} [Group G] [Group H] [Group A]
variable {n k j : ℕ} {layout : SimsWeightChartLayout n k}

/-- Include an actual element of the retained weight subgroup into the original subgroup. -/
def simsTailSubgroupInclusion (G : Type*) [Group G] {k j : ℕ} (hj : k ≤ j) :
    simsWeightSubgroup G j →* simsWeightSubgroup G k :=
  Subgroup.inclusion (simsWeightSubgroup_antitone hj)

private theorem simsGeneratorPrefix_relIndex_cast {a b : ℕ} (h : a = b) (x : Fin b → A) (p : Fin a) :
    (generatorPrefix (x ∘ Fin.cast h) p.val).relIndex
      (generatorPrefix (x ∘ Fin.cast h) (p.val + 1)) =
    (generatorPrefix x (Fin.cast h p).val).relIndex
      (generatorPrefix x ((Fin.cast h p).val + 1)) := by
  subst b
  rfl

/-- An actual retained label is the same group element in its higher subgroup. -/
def SimsWeightChartTailLayout.restrictMark (T : SimsWeightChartTailLayout layout j) (hj : k ≤ j)
    (X : SimsActualWeightChart G layout) (a : Fin T.length) : simsWeightSubgroup G j :=
  ⟨X.mark (T.label a), simsWeightSubgroup_antitone ((T.layout hj).min_weight a)
    (X.mark_weight (T.label a))⟩

theorem SimsWeightChartTailLayout.restrictMark_weight (T : SimsWeightChartTailLayout layout j)
    (hj : k ≤ j) (X : SimsActualWeightChart G layout) (a : Fin T.length) :
    (T.restrictMark hj X a : G) ∈ simsWeightSubgroup G ((T.layout hj).weight a) :=
  X.mark_weight (T.label a)

private theorem SimsWeightChartTailLayout.restrictProjectedMarks (T : SimsWeightChartTailLayout layout j)
    (hj : k ≤ j) (X : SimsActualWeightChart G layout) (d : ℕ) (hd : j ≤ d) :
    simsWeightChartProjectedMarks (T.layout hj) (T.restrictMark hj X) (T.restrictMark_weight hj X) d =
      (simsWeightChartProjectedMarks layout X.mark X.mark_weight d) ∘ T.layerCast hd := by
  funext p
  apply congrArg (simsWeightStripMap G d (d + 1))
  apply Subtype.ext
  change (X.mark (T.label (T.locate d p)) : G) = (X.mark (layout.locate d (T.layerCast hd p)) : G)
  rw [T.label_locate_eq hd p]

/-- A tail keeps the original actual sorted lifts and exact layer indices. -/
def SimsWeightChartTailLayout.restrictActual (T : SimsWeightChartTailLayout layout j) (hj : k ≤ j)
    (X : SimsActualWeightChart G layout) : SimsActualWeightChart G (T.layout hj) where
  mark := T.restrictMark hj X
  mark_weight := T.restrictMark_weight hj X
  layer_generates d hd := by
    let marks := simsWeightChartProjectedMarks layout X.mark X.mark_weight d
    have hs : Function.Surjective (T.layerCast hd) := (finCongr (T.layerSize_eq hd)).surjective
    have h := congrArg Set.range (T.restrictProjectedMarks hj X d hd)
    have hr : Set.range (marks ∘ T.layerCast hd) = Set.range marks := by
      rw [Set.range_comp, hs.range_eq, Set.image_univ]
    exact (congrArg closure (h.trans hr)).trans (X.layer_generates d (hj.trans hd))
  radixExponent d p := if hd : j ≤ d then X.radixExponent d (T.layerCast hd p) else 0
  layer_relIndex d hd p := by
    rw [T.restrictProjectedMarks hj X d hd, dite_eq_left hd]
    exact (simsGeneratorPrefix_relIndex_cast (T.layerSize_eq hd)
      (simsWeightChartProjectedMarks layout X.mark X.mark_weight d) p).trans
      (X.layer_relIndex d (hj.trans hd) (T.layerCast hd p))

/-- The ordered exponent in a retained layer is inherited at the same local position. -/
theorem SimsWeightChartTailLayout.restrictActual_exponent (T : SimsWeightChartTailLayout layout j)
    (hj : k ≤ j) (X : SimsActualWeightChart G layout) {d : ℕ} (hd : j ≤ d)
    (p : Fin (T.layerSize d)) : (T.restrictActual hj X).radixExponent d p = X.radixExponent d (T.layerCast hd p) :=
  dite_eq_left hd

/-- Actual full prefix indices are unchanged for the labels retained in a tail. -/
theorem SimsWeightChartTailLayout.restrictActual_rawRadix [Group.IsNilpotent G]
    (T : SimsWeightChartTailLayout layout j) (hj : k ≤ j) (X : SimsActualWeightChart G layout)
    (a : Fin T.length) : (T.restrictActual hj X).rawRadix a = X.rawRadix (T.label a) := by
  let d := (T.layout hj).weight a
  have hd : j ≤ d := (T.layout hj).min_weight a
  obtain ⟨p, hp⟩ := (T.layout hj).locate_cover a
  have hp' : T.locate d p = a := hp
  calc
    _ = (T.restrictActual hj X).rawRadix (T.locate d p) := congrArg _ hp'.symm
    _ = 2 ^ (T.restrictActual hj X).radixExponent d p := (T.restrictActual hj X).rawRadix_locate d hd p
    _ = 2 ^ X.radixExponent d (T.layerCast hd p) := by rw [T.restrictActual_exponent hj X hd p]
    _ = X.rawRadix (layout.locate d (T.layerCast hd p)) := (X.rawRadix_locate d (hj.trans hd) _).symm
    _ = _ := by rw [← T.label_locate_eq hd p, hp']

/-- Restriction preserves the entire ordered exponent list of each retained layer. -/
theorem SimsWeightChartTailLayout.restrictActual_blocks (T : SimsWeightChartTailLayout layout j)
    (hj : k ≤ j) (X : SimsActualWeightChart G layout) {d : ℕ} (hd : j ≤ d) :
    List.ofFn ((T.restrictActual hj X).radixExponent d) = List.ofFn (X.radixExponent d) := by
  have he : (T.restrictActual hj X).radixExponent d = X.radixExponent d ∘ T.layerCast hd :=
    funext (T.restrictActual_exponent hj X hd)
  calc
    _ = List.ofFn (X.radixExponent d ∘ T.layerCast hd) := congrArg List.ofFn he
    _ = List.ofFn (fun i => X.radixExponent d (T.layerCast hd (Fin.cast (T.layerSize_eq hd).symm i))) :=
      List.ofFn_congr (T.layerSize_eq hd) _
    _ = _ := congrArg List.ofFn (funext fun i => congrArg (X.radixExponent d) (Fin.ext rfl))

private theorem SimsWeightChartTailLayout.eval_restrictStoredOrder (T : SimsWeightChartTailLayout layout j)
    (hj : k ≤ j) (X : SimsActualWeightChart G layout) (ord : List (Fin n)) (c : Fin n → ℕ)
    (hzero : ∀ a ∉ Set.range T.label, c a = 0) :
    simsTailSubgroupInclusion G hj
        (evalPowerWord (T.restrictActual hj X).mark
          (simsStoredCoefficientWord (simsRestrictStoredOrder T.label.toEmbedding ord) (c ∘ T.label))) =
      evalPowerWord X.mark (simsStoredCoefficientWord ord c) := by
  rw [map_evalPowerWord]
  exact simsEvalStoredWord_restrict T.label.toEmbedding X.mark
    (simsTailSubgroupInclusion G hj ∘ (T.restrictActual hj X).mark) (fun _ => rfl) ord c hzero

private theorem SimsWeightChartTailLayout.power_zero_outside (T : SimsWeightChartTailLayout layout j)
    {ord : List (Fin n)} (X : SimsStoredWeightChart G layout ord) (a : Fin T.length)
    (b : Fin n) (hb : b ∉ Set.range T.label) : X.power (T.label a) b = 0 := by
  by_contra hn
  have hbefore : b.val < (T.label a).val := X.power_support (T.label a) b hn
  have hkept : b.val < T.length := by
    have ha : (T.label a).val < T.length := by simpa only [T.label_val] using a.isLt
    exact hbefore.trans ha
  exact hb ((T.mem_range_label b).mpr ((T.retained b).mp hkept))

private theorem SimsWeightChartTailLayout.bracket_zero_outside (T : SimsWeightChartTailLayout layout j)
    {ord : List (Fin n)} (X : SimsStoredWeightChart G layout ord) (a b : Fin T.length)
    (c : Fin n) (hc : c ∉ Set.range T.label) : X.bracket (T.label a) (T.label b) c = 0 := by
  have hlt : layout.weight c < j := lt_of_not_ge fun h => hc ((T.mem_range_label c).mpr h)
  exact X.bracket_weight (T.label a) (T.label b) c
    (hlt.trans_le ((T.label_weight a).trans (Nat.le_add_right _ _)))

set_option maxHeartbeats 600000 in
/-- Restrict an actual stored chart without changing any retained entry. -/
noncomputable def SimsWeightChartTailLayout.restrictStored [Group.IsNilpotent G]
    (T : SimsWeightChartTailLayout layout j) (hj : k ≤ j) {ord : List (Fin n)}
    (X : SimsStoredWeightChart G layout ord) :
    SimsStoredWeightChart G (T.layout hj) (simsRestrictStoredOrder T.label.toEmbedding ord) where
  actual := T.restrictActual hj X.actual
  power a b := X.power (T.label a) (T.label b)
  power_support a b h := T.label.lt_iff_lt.mp (X.power_support (T.label a) (T.label b) h)
  power_realized a := by
    change (T.restrictActual hj X.actual).mark a ^ (T.restrictActual hj X.actual).rawRadix a =
      evalPowerWord (T.restrictActual hj X.actual).mark
        (simsStoredCoefficientWord (simsRestrictStoredOrder T.label.toEmbedding ord)
          (X.power (T.label a) ∘ T.label))
    let q := simsTailSubgroupInclusion G hj
    have hinj : Function.Injective q := Subgroup.inclusion_injective (simsWeightSubgroup_antitone hj)
    apply hinj
    calc
      _ = q ((T.restrictActual hj X.actual).mark a) ^ (T.restrictActual hj X.actual).rawRadix a :=
        map_pow q _ _
      _ = X.actual.mark (T.label a) ^ X.actual.rawRadix (T.label a) :=
        congrArg (fun r => X.actual.mark (T.label a) ^ r) (T.restrictActual_rawRadix hj X.actual a)
      _ = _ := (X.power_realized (T.label a)).trans (T.eval_restrictStoredOrder hj X.actual ord
        (X.power (T.label a)) (T.power_zero_outside X a)).symm
  bracket a b c := X.bracket (T.label a) (T.label b) (T.label c)
  bracket_realized a b hab := by
    change inverseFirstCommutator ((T.restrictActual hj X.actual).mark a)
      ((T.restrictActual hj X.actual).mark b) =
      evalPowerWord (T.restrictActual hj X.actual).mark
        (simsStoredCoefficientWord (simsRestrictStoredOrder T.label.toEmbedding ord)
          (X.bracket (T.label a) (T.label b) ∘ T.label))
    let q := simsTailSubgroupInclusion G hj
    have hinj : Function.Injective q := Subgroup.inclusion_injective (simsWeightSubgroup_antitone hj)
    apply hinj
    calc
      _ = inverseFirstCommutator (X.actual.mark (T.label a)) (X.actual.mark (T.label b)) :=
        simsMap_inverseFirstCommutator q _ _
      _ = _ := (X.bracket_realized (T.label a) (T.label b) (T.label.strictMono hab)).trans
        (T.eval_restrictStoredOrder hj X.actual ord
          (X.bracket (T.label a) (T.label b)) (T.bracket_zero_outside X a b)).symm
  bracket_weight a b c h := X.bracket_weight (T.label a) (T.label b) (T.label c) h

/-- The coefficient bounds are unchanged under restriction to the retained labels. -/
theorem SimsWeightChartTailLayout.restrictStored_bounded [Group.IsNilpotent G]
    (T : SimsWeightChartTailLayout layout j) (hj : k ≤ j) {ord : List (Fin n)}
    (X : SimsStoredWeightChart G layout ord)
    (hp : ∀ a b, X.power a b < X.actual.rawRadix b)
    (hb : ∀ a b c, X.bracket a b c < X.actual.rawRadix c) :
    (∀ a b, (T.restrictStored hj X).power a b < (T.restrictStored hj X).actual.rawRadix b) ∧
    ∀ a b c, (T.restrictStored hj X).bracket a b c < (T.restrictStored hj X).actual.rawRadix c := by
  constructor
  · intro a b
    change X.power (T.label a) (T.label b) < (T.restrictActual hj X.actual).rawRadix b
    rw [T.restrictActual_rawRadix hj X.actual]
    exact hp (T.label a) (T.label b)
  · intro a b c
    change X.bracket (T.label a) (T.label b) (T.label c) <
      (T.restrictActual hj X.actual).rawRadix c
    rw [T.restrictActual_rawRadix hj X.actual]
    exact hb (T.label a) (T.label b) (T.label c)

/-- Both restricted charts retain the same actual labels from the common layout. -/
def SimsWeightChartTailLayout.actualTail (T : SimsWeightChartTailLayout layout j) (hj : k ≤ j)
    (X : SimsActualWeightChart G layout) (Y : SimsActualWeightChart H layout) :
    SimsActualChartTail X Y (T.restrictActual hj X) (T.restrictActual hj Y) where
  label := T.label.toEmbedding
  first _ := rfl
  second _ := rfl
  weight _ := rfl
  covers a := (T.mem_range_label a).mpr

/-- Agreement of the recorded fields descends to every shorter cutoff in a retained tail. -/
theorem SimsStoredChartPrefix.restrict [Group.IsNilpotent G] [Group.IsNilpotent H]
    {ord : List (Fin n)} {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord}
    {cut cut' ξ : ℕ} (P : SimsStoredChartPrefix X Y cut ξ)
    (T : SimsWeightChartTailLayout layout j) (hj : k ≤ j) (hcut : cut' ≤ cut) :
    SimsStoredChartPrefix (T.restrictStored hj X) (T.restrictStored hj Y) cut' ξ where
  layer_blocks d hd hdc := by
    change List.ofFn ((T.restrictActual hj X.actual).radixExponent d) =
      List.ofFn ((T.restrictActual hj Y.actual).radixExponent d)
    rw [T.restrictActual_blocks hj X.actual hd, T.restrictActual_blocks hj Y.actual hd]
    exact P.layer_blocks d (hj.trans hd) (hdc.trans_le hcut)
  power := by
    funext a b
    change X.power (T.label a) (T.label b) = Y.power (T.label a) (T.label b)
    rw [P.power]
  bracket a b hab c hwt hprior :=
    P.bracket (T.label a) (T.label b) (T.label.strictMono hab) (T.label c) hwt hprior

end Erdos1160.Higman
