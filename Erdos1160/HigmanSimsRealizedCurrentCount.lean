module

public import Erdos1160.HigmanSimsRealizedPaidReads
public import Erdos1160.HigmanSimsDefectChargedCurrentRows
public import Erdos1160.HigmanSimsAllOrdinaryGeneration

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
attribute [local instance] simsReadLayerCommGroup

variable {R : Type*} [Group R] [Group.IsNilpotent R] {n s ξ : ℕ} {L : SimsWeightChartLayout n 1}
variable {P : SimsCurrentSites L s} {Z : SimsStoredWeightChart R L (List.finRange n)}

namespace SimsCurrentWitness

variable {W V : SimsCurrentWitness P Z ξ}

abbrev coreClosure (W : SimsCurrentWitness P Z ξ) := AddSubgroup.closure
  (Set.range fun k => W.chart.actual.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge)

theorem inside_coreRows (hi : W.inside = V.inside) (S : SimsDefectSystem W.carrier V.carrier ξ)
    (hs : ∀ i hi, SimsOneExcessPreserves hi (S.cut i hi).high W.chart V.chart) :
    V.coreClosure ≤ simsHomogeneousRowAnnihilator S.operation 1 := by
  refine S.operation_coreRows_of_paidSites ((W.commonPrefix V).allCuts_of_weight_lt cap _) hs
    P.mark P.weight_mark P.a P.b P.lt P.sel (fun j => ⟨W.second j, V.second j⟩)
    (fun z => ⟨W.third z, V.third z⟩) W.bounded V.bounded ?_ (fun k j hk _ => mixed_eq hi k j hk) (higher_eq hi)
  rintro p q hpq hp hq (⟨k, h⟩ | ⟨k, h⟩) _
  · exact first_core_eq hi k p q hpq hp hq (Or.inl h.symm)
  · exact first_core_eq hi k p q hpq hp hq (Or.inr h.symm)

omit [Group.IsNilpotent R] in
/-- The ambient core generates the bracket layers using the second unit words alone. -/
theorem core_generates (V : SimsCurrentWitness P Z ξ) :
    AddSubgroup.closure {v : SimsReadAddLayer V.carrier 2 | ∃ a ∈ V.coreClosure, ∃ b ∈ V.coreClosure,
      simsRightHomogeneousBracket V.carrier 1 1 a b = v} = ⊤ ∧
    (∀ i, 2 ≤ i → AddSubgroup.closure {v : SimsReadAddLayer V.carrier (i + 1) |
      ∃ a : SimsReadAddLayer V.carrier i, ∃ b ∈ V.coreClosure, simsRightHomogeneousBracket V.carrier i 1 a b = v} = ⊤) := by
  obtain ⟨h₂, hstep⟩ := V.chart.actual.coreBracket_generates_of_secondMarks P.mark P.weight_mark P.a P.b
    (fun j => V.chart.eq_mark_of_bracket_eq_single (P.mark.strictMono (P.lt j)) (V.second j))
  constructor
  · apply eq_top_iff.mpr
    refine (eq_top_iff.mp h₂).trans (AddSubgroup.closure_mono ?_)
    rintro v ⟨a, ha, b, hb, eq⟩
    exact ⟨a, AddSubgroup.subset_closure ha, b, AddSubgroup.subset_closure hb, eq⟩
  · intro i hi
    apply eq_top_iff.mpr
    refine (eq_top_iff.mp (hstep i hi)).trans (AddSubgroup.closure_mono ?_)
    rintro v ⟨a, b, hb, eq⟩
    exact ⟨a, b, AddSubgroup.subset_closure hb, eq⟩

end SimsCurrentWitness

namespace SimsRealizedCurrentFiber

/-- The paid code and the outside digits separate distinct realized slices. -/
theorem eq_of_paidSites (x y : SimsRealizedCurrentFiber P Z ξ) (hξ : 0 < ξ)
    (hi : (representative x).inside = (representative y).inside)
    (ho : ∀ o : P.Outside, ∀ t : Fin (L.layerSize (2 + ξ)),
      (representative x).chart.bracket (L.locate 1 o.val.1.val) (L.locate 1 o.val.2.val) (L.locate (2 + ξ) t) =
        (representative y).chart.bracket (L.locate 1 o.val.1.val) (L.locate 1 o.val.2.val) (L.locate (2 + ξ) t)) : x = y := by
  let W := representative x
  let V := representative y
  apply eq_of_rows x y
  exact (W.commonPrefix V).currentRows_eq_of_paidSites hξ SimsCurrentWitness.cap P.mark P.weight_mark P.a P.b P.lt P.sel
    (fun j => ⟨W.second j, V.second j⟩) (fun z => ⟨W.third z, V.third z⟩) W.bounded V.bounded
    (fun p q hpq hp hq _ => SimsCurrentWitness.all_first_eq hi ho p q hpq hp hq)
    (fun k j hk _ => SimsCurrentWitness.mixed_eq hi k j hk) (SimsCurrentWitness.higher_eq hi)

end SimsRealizedCurrentFiber

/-- A concrete fixed-prefix fiber of distinct bounded arrays, with its maximizing reference adjoint. -/
theorem card_simsRealizedCurrentFiber [Finite R] (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n)) (hξ : 0 < ξ) :
    let core := AddSubgroup.closure (Set.range fun k => Z.actual.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge)
    let a := ∑ t, Z.actual.radixExponent (2 + ξ) t
    ∃ h : core, ∃ b ≤ a,
      (∀ h' : core, Nat.card (simsRightHomogeneousBracket R 1 (2 + ξ) (h' : SimsReadAddLayer R 1)).range ≤
        Nat.card (simsRightHomogeneousBracket R 1 (2 + ξ) (h : SimsReadAddLayer R 1)).range) ∧
      Nat.card (simsRightHomogeneousBracket R 1 (2 + ξ) (h : SimsReadAddLayer R 1)).range = 2 ^ b ∧
      Nat.card (SimsRealizedCurrentFiber P Z ξ) ≤ Nat.card (SimsCurrentInside P Z.actual ξ) *
        (2 ^ (a - b)) ^ (L.layerSize 1 - s).choose 2 := by
  classical
  intro core a
  let W := fun x : SimsRealizedCurrentFiber P Z ξ => SimsRealizedCurrentFiber.representative x
  let p (o : P.Outside) := L.locate 1 o.val.1.val
  let q (o : P.Outside) := L.locate 1 o.val.2.val
  have hpq (o : P.Outside) : p o < q o := (L.locate 1).strictMono o.property
  obtain ⟨h, hmax, hcard⟩ := card_simsReferenceCurrentFiber (fun x => (W x).carrier) Z (fun x => (W x).chart)
    (fun x => (W x).inside) p q hpq (fun o => L.locate_weight 1 _) (fun o => L.locate_weight 1 _)
    P.mark P.weight_mark hξ (fun x => (W x).prior) (fun x o t => (W x).bounded _ _ (hpq o) _)
    (fun x y => SimsRealizedCurrentFiber.eq_of_paidSites x y hξ)
    (fun _ _ hi S hs => SimsCurrentWitness.inside_coreRows hi S hs) (fun x => (W x).core_generates)
  obtain ⟨b, hb, himage, hker⟩ := Z.actual.homogeneousKernel_size (by omega : 0 < 2 + ξ)
    (simsRightHomogeneousBracket R 1 (2 + ξ) (h : SimsReadAddLayer R 1))
  refine ⟨h, b, hb, hmax, himage, ?_⟩
  rw [hker, card_simsFirstPairOutsideCore] at hcard
  exact hcard

end Erdos1160.Higman
