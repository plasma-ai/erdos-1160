module

public import Erdos1160.HigmanSimsDeepMetadata
public import Erdos1160.HigmanSimsFullPrefixRadices

/-!
# Actual charts with recorded layer relative orders
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G H : Type*} [Group G] [Group H]

/-- A flattened chart orders the heavier weights first and retains the
fixed sorted order within each weight. -/
structure SimsWeightChartLayout (n k : ℕ) where
  weight : Fin n → ℕ
  positive : 0 < k
  min_weight : ∀ a, k ≤ weight a
  antitone_weight : Antitone weight
  layerSize : ℕ → ℕ
  locate : ∀ j, Fin (layerSize j) ↪o Fin n
  locate_weight : ∀ j p, weight (locate j p) = j
  locate_cover : ∀ a, ∃ p, locate (weight a) p = a

/-- The lifts at a single weight, in their stored order. -/
def simsWeightChartLayerLifts {n k : ℕ} (layout : SimsWeightChartLayout n k)
    (x : Fin n → simsWeightSubgroup G k)
    (hw : ∀ a, (x a : G) ∈ simsWeightSubgroup G (layout.weight a)) (j : ℕ) :
    Fin (layout.layerSize j) → simsWeightSubgroup G j :=
  fun p => ⟨x (layout.locate j p), by
    have h := hw (layout.locate j p)
    rwa [layout.locate_weight j p] at h⟩

/-- The actual projection of the sorted layer lifts. -/
def simsWeightChartProjectedMarks {n k : ℕ} (layout : SimsWeightChartLayout n k)
    (x : Fin n → simsWeightSubgroup G k)
    (hw : ∀ a, (x a : G) ∈ simsWeightSubgroup G (layout.weight a)) (j : ℕ) :
    Fin (layout.layerSize j) → simsWeightStrip G j (j + 1) :=
  simsWeightStripMap G j (j + 1) ∘ simsWeightChartLayerLifts layout x hw j

/-- An actual marking carries the per-layer indices of the sorted lifts.
Global indices and generation of heavier kernels are derived from these fields. -/
structure SimsActualWeightChart (G : Type*) [Group G] {n k : ℕ} (layout : SimsWeightChartLayout n k) where
  mark : Fin n → simsWeightSubgroup G k
  mark_weight : ∀ a, (mark a : G) ∈ simsWeightSubgroup G (layout.weight a)
  layer_generates : ∀ j, k ≤ j →
    closure (Set.range (simsWeightChartProjectedMarks layout mark mark_weight j)) = ⊤
  radixExponent : ∀ j, Fin (layout.layerSize j) → ℕ
  layer_relIndex : ∀ j, k ≤ j → ∀ p : Fin (layout.layerSize j),
    (generatorPrefix (simsWeightChartProjectedMarks layout mark mark_weight j) p.val).relIndex
      (generatorPrefix (simsWeightChartProjectedMarks layout mark mark_weight j) (p.val + 1)) =
        2 ^ radixExponent j p

variable {n k : ℕ} {layout : SimsWeightChartLayout n k}

/-- The exact subgroup index of a step in the full marking. -/
noncomputable def SimsActualWeightChart.rawRadix (X : SimsActualWeightChart G layout) (a : Fin n) : ℕ :=
  (generatorPrefix X.mark a.val).relIndex (generatorPrefix X.mark (a.val + 1))

theorem SimsWeightChartLayout.locate_of_weight (layout : SimsWeightChartLayout n k)
    {j : ℕ} {a : Fin n} (ha : layout.weight a = j) : ∃ p, layout.locate j p = a := by
  subst j
  exact layout.locate_cover a

/-- The chosen layer generators give the actual cover by marks at that weight. -/
theorem SimsActualWeightChart.layer_cover (X : SimsActualWeightChart G layout) (j : ℕ) (hj : k ≤ j) :
    simsWeightSubgroup G j ≤ closure ((fun a => (X.mark a : G)) '' {a | layout.weight a = j}) ⊔
      simsWeightSubgroup G (j + 1) := by
  let lifts := simsWeightChartLayerLifts layout X.mark X.mark_weight j
  have hs : Set.range (fun p => (lifts p : G)) = (fun a => (X.mark a : G)) '' {a | layout.weight a = j} := by
    ext g
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨layout.locate j p, layout.locate_weight j p, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨p, rfl⟩ := layout.locate_of_weight ha
      exact ⟨p, rfl⟩
  rw [← hs]
  exact simsWeightLayer_lifts_cover lifts (X.layer_generates j hj)

/-- The individual layer covers generate the whole kernel at any higher cut. -/
theorem SimsActualWeightChart.kernel_eq [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) {cut : ℕ} (hcut : k ≤ cut) :
    closure (X.mark '' {a | cut ≤ layout.weight a}) =
      (simsWeightSubgroup G cut).comap (simsWeightSubgroup G k).subtype :=
  simsWeightedMarks_generate_kernel_in_strip hcut (layout.positive.trans_le hcut)
    X.mark layout.weight X.mark_weight (fun j hj => X.layer_cover j (hcut.trans hj))

theorem SimsActualWeightChart.generates [Group.IsNilpotent G] (X : SimsActualWeightChart G layout) :
    closure (Set.range X.mark) = ⊤ := by
  have h := X.kernel_eq (cut := k) le_rfl
  have hs : {a : Fin n | k ≤ layout.weight a} = Set.univ := Set.eq_univ_of_forall layout.min_weight
  rw [hs, Set.image_univ] at h
  apply top_unique
  intro a _
  rw [h]
  exact a.property

/-- The recorded exact layer index is the index of its full chart position. -/
theorem SimsActualWeightChart.rawRadix_locate [Group.IsNilpotent G] (X : SimsActualWeightChart G layout)
    (j : ℕ) (hj : k ≤ j) (p : Fin (layout.layerSize j)) :
    X.rawRadix (layout.locate j p) = 2 ^ X.radixExponent j p := by
  exact (simsFullPrefix_relIndex_eq_layer layout.weight layout.antitone_weight
    layout.min_weight X.mark X.mark_weight X.layer_cover (layout.locate j) (layout.locate_weight j)
    (fun _ ha => layout.locate_of_weight ha)
    (simsWeightChartProjectedMarks layout X.mark X.mark_weight j) (fun _ => rfl) p).trans
    (X.layer_relIndex j hj p)

theorem SimsActualWeightChart.rawRadix_pos [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) (a : Fin n) : 0 < X.rawRadix a := by
  obtain ⟨p, hp⟩ := layout.locate_cover a
  rw [← hp, X.rawRadix_locate (layout.weight a) (layout.min_weight a)]
  exact Nat.two_pow_pos _

/-- Common ordered exponent lists from the stored layer metadata rule out
an index mismatch at any retained position. -/
theorem SimsActualWeightChart.rawRadix_eq_of_blocks [Group.IsNilpotent G] [Group.IsNilpotent H]
    (X : SimsActualWeightChart G layout) (Y : SimsActualWeightChart H layout) {cut : ℕ}
    (hblocks : ∀ j, k ≤ j → j < cut →
      List.ofFn (X.radixExponent j) = List.ofFn (Y.radixExponent j)) :
    ∀ a, layout.weight a < cut → X.rawRadix a = Y.rawRadix a := by
  intro a ha
  obtain ⟨p, hp⟩ := layout.locate_cover a
  have he : X.radixExponent (layout.weight a) p = Y.radixExponent (layout.weight a) p :=
    congrFun (List.ofFn_injective (hblocks (layout.weight a) (layout.min_weight a) ha)) p
  rw [← hp, X.rawRadix_locate (layout.weight a) (layout.min_weight a),
    Y.rawRadix_locate (layout.weight a) (layout.min_weight a), he]

/-- The composition field of a shared deeper metadata record determines
all exponents at the paired layer positions. -/
theorem simsLayerRadixBlocks_eq_of_deepMetadata {t : ℕ} (code : SimsDeepMetadata t)
    (i : Fin code.1.length) (X : SimsActualWeightChart G layout) (Y : SimsActualWeightChart H layout)
    (j : ℕ) (hx : (code.2 i).1.blocks = List.ofFn (X.radixExponent j))
    (hy : (code.2 i).1.blocks = List.ofFn (Y.radixExponent j)) :
    List.ofFn (X.radixExponent j) = List.ofFn (Y.radixExponent j) := hx.symm.trans hy

/-- The stored power and commutator words evaluate on the actual global marks. -/
structure SimsStoredWeightChart (G : Type*) [Group G] {n k : ℕ}
    (layout : SimsWeightChartLayout n k) (ord : List (Fin n)) where
  actual : SimsActualWeightChart G layout
  power : Fin n → Fin n → ℕ
  power_support : ∀ a b, power a b ≠ 0 → b < a
  power_realized : ∀ a, actual.mark a ^ actual.rawRadix a =
    evalPowerWord actual.mark (simsStoredCoefficientWord ord (power a))
  bracket : Fin n → Fin n → Fin n → ℕ
  bracket_realized : ∀ a b, a < b → inverseFirstCommutator (actual.mark a) (actual.mark b) =
    evalPowerWord actual.mark (simsStoredCoefficientWord ord (bracket a b))
  bracket_weight : ∀ a b c, layout.weight c < layout.weight a + layout.weight b → bracket a b c = 0

/-- A common stored prefix on two actual sorted charts gives their marked
comparison through the cut. -/
theorem exists_simsWeightStripEquiv_of_actualCharts [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H] {ord : List (Fin n)} {cut ξ : ℕ}
    (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord)
    (hcut : k ≤ cut) (hdepth : cut ≤ k + ξ + 1)
    (hblocks : ∀ j, k ≤ j → j < cut →
      List.ofFn (X.actual.radixExponent j) = List.ofFn (Y.actual.radixExponent j))
    (hpower : X.power = Y.power)
    (hprior : ∀ a b, a < b → ∀ c, layout.weight a + layout.weight b ≤ layout.weight c →
      layout.weight c - (layout.weight a + layout.weight b) < ξ → X.bracket a b c = Y.bracket a b c) :
    ∃ e : simsWeightStrip G k cut ≃* simsWeightStrip H k cut, ∀ a,
      e (simsWeightStripMap G k cut (X.actual.mark a)) = simsWeightStripMap H k cut (Y.actual.mark a) := by
  have hright : ∀ a, Y.actual.mark a ^ Y.actual.rawRadix a =
      evalPowerWord Y.actual.mark (simsStoredCoefficientWord ord (X.power a)) := by
    rw [hpower]
    exact Y.power_realized
  exact exists_simsWeightStripEquiv_of_storedWords layout.positive hdepth layout.weight
    layout.antitone_weight layout.min_weight X.actual.mark Y.actual.mark X.actual.mark_weight
    Y.actual.mark_weight X.actual.generates Y.actual.generates (X.actual.kernel_eq hcut).ge
    (Y.actual.kernel_eq hcut).ge X.actual.rawRadix Y.actual.rawRadix X.actual.rawRadix_pos
    (X.actual.rawRadix_eq_of_blocks Y.actual hblocks) (fun _ => rfl) (fun _ => rfl)
    ord X.power X.power_support X.power_realized hright X.bracket Y.bracket X.bracket_realized
    Y.bracket_realized (fun a b c hc => ⟨X.bracket_weight a b c hc, Y.bracket_weight a b c hc⟩) hprior

end Erdos1160.Higman
