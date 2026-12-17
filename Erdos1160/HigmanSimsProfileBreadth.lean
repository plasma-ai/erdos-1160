module

public import Erdos1160.HigmanSimsRealizedCurrentCount

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
variable {n s ξ : ℕ} {L : SimsWeightChartLayout n 1} {ord : List (Fin n)}

/-- Maximum image order of the weight-u adjoint as its first argument runs over the core. -/
noncomputable def simsMaxAdjointOrder (K : AddSubgroup (SimsReadAddLayer G 1)) (u : ℕ) : ℕ :=
  Nat.card (simsRightHomogeneousBracket G 1 u ((Classical.choose (exists_simsReferenceMaxAdjoint K u) : K) : SimsReadAddLayer G 1)).range

theorem simsMaxAdjointOrder_eq_of_max (K : AddSubgroup (SimsReadAddLayer G 1)) (u : ℕ) (h : K)
    (hmax : ∀ k : K, Nat.card (simsRightHomogeneousBracket G 1 u (k : SimsReadAddLayer G 1)).range ≤
      Nat.card (simsRightHomogeneousBracket G 1 u (h : SimsReadAddLayer G 1)).range) :
    simsMaxAdjointOrder K u = Nat.card (simsRightHomogeneousBracket G 1 u (h : SimsReadAddLayer G 1)).range :=
  le_antisymm (hmax _) (Classical.choose_spec (exists_simsReferenceMaxAdjoint K u) h)

/-- The marked comparison transports the maximum over the entire additive core. -/
theorem SimsReferenceLayers.maxAdjointOrder_eq {S : SimsDefectSystem G H ξ}
    {X : SimsStoredWeightChart G L ord} {Y : SimsStoredWeightChart H L ord}
    (A : SimsReferenceLayers S X Y) {J : Type*} (core : J → Fin n) (hw : ∀ j, L.weight (core j) = 1) {u : ℕ} (hu : 0 < u) :
    simsMaxAdjointOrder (AddSubgroup.closure (Set.range fun j => X.actual.homogeneousMark 1 (core j) (hw j).ge)) u =
    simsMaxAdjointOrder (AddSubgroup.closure (Set.range fun j => Y.actual.homogeneousMark 1 (core j) (hw j).ge)) u := by
  let K := AddSubgroup.closure (Set.range fun j => X.actual.homogeneousMark 1 (core j) (hw j).ge)
  let M := AddSubgroup.closure (Set.range fun j => Y.actual.homogeneousMark 1 (core j) (hw j).ge)
  let e := A.addEquiv 1 Nat.zero_lt_one
  have hmap : K.map e.toAddMonoidHom = M := A.map_core core hw
  obtain ⟨h, hh⟩ := exists_simsReferenceMaxAdjoint K u
  have hm : e (h : SimsReadAddLayer G 1) ∈ M := hmap ▸ AddSubgroup.mem_map.mpr ⟨h, h.property, rfl⟩
  let m : M := ⟨_, hm⟩
  have hmax (y : M) : Nat.card (simsRightHomogeneousBracket H 1 u (y : SimsReadAddLayer H 1)).range ≤
      Nat.card (simsRightHomogeneousBracket H 1 u (m : SimsReadAddLayer H 1)).range := by
    have hy : (y : SimsReadAddLayer H 1) ∈ K.map e.toAddMonoidHom := hmap.ge y.property
    obtain ⟨z, hz, hzy⟩ := AddSubgroup.mem_map.mp hy
    change A.addEquiv 1 Nat.zero_lt_one z = (y : SimsReadAddLayer H 1) at hzy
    rw [← hzy, ← A.card_adjoint_range hu z]
    exact (hh ⟨z, hz⟩).trans_eq (A.card_adjoint_range hu h)
  exact (simsMaxAdjointOrder_eq_of_max K u h hh).trans
    ((A.card_adjoint_range hu h).trans (simsMaxAdjointOrder_eq_of_max M u m hmax).symm)

namespace SimsCurrentSites

variable (P : SimsCurrentSites L s)

abbrev markedCore (X : SimsActualWeightChart G L) :=
  AddSubgroup.closure (Set.range fun k => X.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge)

/-- The reference chart's binary breadth at weight u. -/
noncomputable def breadth (Z : SimsActualWeightChart G L) (u : ℕ) : ℕ :=
  (simsMaxAdjointOrder (P.markedCore Z) u).log2

theorem breadth_spec (Z : SimsActualWeightChart G L) {u : ℕ} (hu : 0 < u) :
    P.breadth Z u ≤ ∑ t, Z.radixExponent u t ∧ simsMaxAdjointOrder (P.markedCore Z) u = 2 ^ P.breadth Z u := by
  obtain ⟨h, hmax⟩ := exists_simsReferenceMaxAdjoint (P.markedCore Z) u
  have hord := simsMaxAdjointOrder_eq_of_max (P.markedCore Z) u h hmax
  obtain ⟨b, hb, him, _⟩ := Z.homogeneousKernel_size hu (simsRightHomogeneousBracket G 1 u (h : SimsReadAddLayer G 1))
  have he : P.breadth Z u = b := by rw [breadth, hord, him, Nat.log2_two_pow]
  exact ⟨he ▸ hb, he ▸ hord.trans him⟩

end SimsCurrentSites

namespace SimsCurrentWitness

variable {P : SimsCurrentSites L s} {Z : SimsStoredWeightChart G L (List.finRange n)}

/-- All positive graded adjoint breadths are fixed by the common leading chart data. -/
theorem breadth_eq [Group.IsNilpotent G] (W : SimsCurrentWitness P Z 1) {u : ℕ} (hu : 0 < u) :
    P.breadth W.chart.actual u = P.breadth Z.actual u := by
  obtain ⟨T, hT⟩ := exists_simsDefectSystem_of_marked_prefix W.prior
  obtain ⟨A⟩ := exists_simsReferenceLayers Nat.zero_lt_one (W.prior.allCuts_of_weight_lt cap) T (fun i hi => (hT i hi).1)
  exact congrArg Nat.log2 (A.maxAdjointOrder_eq P.mark P.weight_mark hu)

omit [Finite G] in
theorem radixExponent_eq (W : SimsCurrentWitness P Z 1) : W.chart.actual.radixExponent = Z.actual.radixExponent := by
  funext u t
  have hi : 1 ≤ u := by simpa only [L.locate_weight] using L.min_weight (L.locate u t)
  exact congrFun (List.ofFn_injective ((W.prior.allCuts_of_weight_lt cap (u + 1)).layer_blocks u hi (Nat.lt_succ_self u))) t

omit [Finite G] in
/-- The local reference for any later prefix has the same paid alphabet size as the common leading reference. -/
theorem card_inside_eq [Group.IsNilpotent G] (W : SimsCurrentWitness P Z 1) (ξ : ℕ) :
    Nat.card (SimsCurrentInside P W.chart.actual ξ) = Nat.card (SimsCurrentInside P Z.actual ξ) := by
  rw [card_simsCurrentInside, card_simsCurrentInside, W.radixExponent_eq]

/-- A bound in the common reference for every later positive-excess fiber. -/
theorem card_currentFiber_le_profile [Group.IsNilpotent G] (W : SimsCurrentWitness P Z 1) {ξ : ℕ} (hξ : 0 < ξ) :
    Nat.card (SimsRealizedCurrentFiber P W.chart ξ) ≤ Nat.card (SimsCurrentInside P Z.actual ξ) *
      (2 ^ ((∑ t, Z.actual.radixExponent (2 + ξ) t) - P.breadth Z.actual (2 + ξ))) ^ (L.layerSize 1 - s).choose 2 := by
  obtain ⟨h, b, _, hmax, him, hcount⟩ := card_simsRealizedCurrentFiber P W.chart hξ
  have hmaxOrder := simsMaxAdjointOrder_eq_of_max (P.markedCore W.chart.actual) (2 + ξ) h hmax
  have he : P.breadth W.chart.actual (2 + ξ) = b := by
    rw [SimsCurrentSites.breadth, hmaxOrder, him, Nat.log2_two_pow]
  rw [← he, W.breadth_eq (Nat.add_pos_left (by decide : 0 < 2) ξ), W.radixExponent_eq, W.card_inside_eq] at hcount
  exact hcount

end SimsCurrentWitness

end Erdos1160.Higman
