module

public import Erdos1160.HigmanSimsActualLeadingKernel
public import Erdos1160.HigmanSimsProfileBreadth
import Erdos1160.HigmanSimsRightOrdinaryBracketSkew

/-!
# Counting the realized leading first and selected mixed rows
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
attribute [local instance] simsReadLayerCommGroup

variable {R : Type*} [Group R] [Group.IsNilpotent R] {n s : ℕ}
variable {L : SimsWeightChartLayout n 1} {P : SimsCurrentSites L s}
variable {Z : SimsStoredWeightChart R L (List.finRange n)}

abbrev SimsLeadingPaid (P : SimsCurrentSites L s) (Z : SimsActualWeightChart R L) :=
  (P.First → SimsCurrentDigits Z 2) × (P.Mixed → SimsCurrentDigits Z 3)

namespace SimsCurrentWitness

noncomputable def leadingPaid (W : SimsCurrentWitness P Z 0) : SimsLeadingPaid P Z.actual :=
  (W.inside.1, W.inside.2.1)

def outsideRow (W : SimsCurrentWitness P Z 0) (o : P.Outside) : Fin n → ℕ :=
  W.chart.bracket (L.locate 1 o.val.1.val) (L.locate 1 o.val.2.val)

/-- Read the ordered outside first-layer rows in the common degree-two coordinates. -/
noncomputable def leadingOutside (W : SimsCurrentWitness P Z 0) (o : P.Outside) : SimsReadAddLayer R 2 :=
  Z.actual.sliceValue 2 (List.finRange n) (W.outsideRow o)

private theorem outsideRow_lt (W : SimsCurrentWitness P Z 0) (o : P.Outside) (t : Fin (L.layerSize 2)) :
    W.outsideRow o (L.locate 2 t) < 2 ^ Z.actual.radixExponent 2 t := by
  have h := W.bounded _ _ ((L.locate 1).strictMono o.property) (L.locate 2 t)
  rw [W.chart.actual.rawRadix_eq_of_blocks Z.actual W.prior.layer_blocks _ (cap _),
    Z.actual.rawRadix_locate 2 (by decide) t] at h
  exact h

theorem leadingOutside_eq_iff [Finite R] (W V : SimsCurrentWitness P Z 0) (o : P.Outside) :
    W.leadingOutside o = V.leadingOutside o ↔ ∀ t : Fin (L.layerSize 2),
      W.chart.bracket (L.locate 1 o.val.1.val) (L.locate 1 o.val.2.val) (L.locate 2 t) =
        V.chart.bracket (L.locate 1 o.val.1.val) (L.locate 1 o.val.2.val) (L.locate 2 t) :=
  Z.actual.sliceValue_finRange_eq_iff (by decide) _ _ (W.outsideRow_lt o) (V.outsideRow_lt o)

/-- Choose one kernel for the realized paid code of the anchor witness. -/
theorem exists_leadingPaidKernel [Finite R] (V : SimsCurrentWitness P Z 0) :
    ∃ φ : SimsReadAddLayer R 2 →+ SimsReadAddLayer R 3,
      Nat.card φ.ker = 2 ^ ((∑ t, Z.actual.radixExponent 2 t) - P.breadth V.chart.actual 2) ∧
      ∀ W : SimsCurrentWitness P Z 0, W.leadingPaid = V.leadingPaid → ∀ o : P.Outside,
        φ (W.leadingOutside o - V.leadingOutside o) = 0 := by
  let pre := V.prior.allCuts_of_weight_lt cap 4
  obtain ⟨e₂, _, hslice, _⟩ := pre.exists_zeroLayerEquiv (i := 2) (by decide) (by decide)
  obtain ⟨e₃, _, _, _⟩ := pre.exists_zeroLayerEquiv (i := 3) (by decide) (by decide)
  obtain ⟨h, hmax⟩ := exists_simsReferenceMaxAdjoint (P.markedCore V.chart.actual) 2
  let f := (simsRightHomogeneousBracket V.carrier 2 1).flip (h : SimsReadAddLayer V.carrier 1)
  let g := simsRightHomogeneousBracket V.carrier 1 2 (h : SimsReadAddLayer V.carrier 1)
  have hker : f.ker = g.ker := by
    ext x
    change simsRightHomogeneousBracket V.carrier 2 1 x h = 0 ↔ g x = 0
    have hs : simsRightHomogeneousBracket V.carrier 2 1 x h = -g x :=
      simsRightHomogeneousBracket_skew V.carrier 2 1 x h
    rw [hs, neg_eq_zero]
  have horder := simsMaxAdjointOrder_eq_of_max (P.markedCore V.chart.actual) 2 h hmax
  have him : Nat.card g.range = 2 ^ P.breadth V.chart.actual 2 :=
    horder.symm.trans (P.breadth_spec V.chart.actual (by decide : 0 < 2)).2
  have hrad := List.ofFn_injective (pre.layer_blocks 2 (by decide) (by decide))
  let φ := e₃.toAddMonoidHom.comp (f.comp e₂.symm.toAddMonoidHom)
  refine ⟨φ, ?_, ?_⟩
  · have hk (x : SimsReadAddLayer V.carrier 2) : x ∈ f.ker ↔ e₂ x ∈ φ.ker := by
      change f x = 0 ↔ e₃ (f (e₂.symm (e₂ x))) = 0
      rw [e₂.symm_apply_apply, map_eq_zero_iff _ e₃.injective]
    have eq := Nat.card_congr (e₂.toEquiv.subtypeEquiv hk)
    change Nat.card f.ker = Nat.card φ.ker at eq
    rw [← eq, hker, ← hrad]
    exact card_simsAdditiveKernel_eq_two_pow_sub g (P.breadth_spec V.chart.actual (by decide : 0 < 2)).1
      (V.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0 < 2)) him
  · intro W hp o
    have hfirst := congrArg (fun c : SimsLeadingPaid P Z.actual => c.1) hp
    have hmixed := congrArg (fun c : SimsLeadingPaid P Z.actual => c.2) hp
    have hk := W.leadingOutside_mem_ker V hfirst hmixed h h.property o.property
    change f (V.chart.actual.sliceValue 2 (List.finRange n) (W.outsideRow o) -
      V.chart.actual.sliceValue 2 (List.finRange n) (V.outsideRow o)) = 0 at hk
    change e₃ (f (e₂.symm (Z.actual.sliceValue 2 _ (W.outsideRow o) -
      Z.actual.sliceValue 2 _ (V.outsideRow o)))) = 0
    rw [← hslice _ (W.outsideRow o), ← hslice _ (V.outsideRow o), ← map_sub, e₂.symm_apply_apply, hk, map_zero]

end SimsCurrentWitness

/-- Distinct leading first and selected mixed row arrays at a prescribed breadth. -/
noncomputable abbrev SimsRealizedLeadingRows (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n)) (b : ℕ) :=
  Set.range (fun W : {W : SimsCurrentWitness P Z 0 // P.breadth W.chart.actual 2 = b} =>
    (W.val.leadingPaid, W.val.leadingOutside))

theorem card_simsRealizedLeadingRows [Finite R] (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n)) (b : ℕ) :
    let h := fun u => ∑ t, Z.actual.radixExponent u t
    Nat.card (SimsRealizedLeadingRows P Z b) ≤
      (2 ^ h 2) ^ ((L.layerSize 1).choose 2 - (L.layerSize 1 - s).choose 2 - L.layerSize 2) *
      (2 ^ h 3) ^ ((simsSelectedThirdPositions P.b).card - L.layerSize 3) *
      (2 ^ (h 2 - b)) ^ (L.layerSize 1 - s).choose 2 := by
  classical
  intro h
  let M := SimsRealizedLeadingRows P Z b
  let inside (x : M) := x.val.1
  let outside (x : M) := x.val.2
  let witness (x : M) := Classical.choose x.property
  have hcode (x : M) : ((witness x).val.leadingPaid, (witness x).val.leadingOutside) = x.val :=
    Classical.choose_spec x.property
  let anchor (c : Set.range inside) := Classical.choose c.property
  have ha (c : Set.range inside) : inside (anchor c) = c.val := Classical.choose_spec c.property
  have hφ (c : Set.range inside) := (witness (anchor c)).val.exists_leadingPaidKernel
  choose φ hker hmem using hφ
  have hinj : Function.Injective (fun x : M => (inside x, outside x)) := by
    intro x y he
    exact Subtype.ext he
  have hdiff (x y : M) (hxy : inside x = inside y) (o : P.Outside) :
      φ ⟨inside x, Set.mem_range_self x⟩ (outside x o - outside y o) = 0 := by
    let c : Set.range inside := ⟨inside x, Set.mem_range_self x⟩
    have agree (z : M) (hz : inside z = c.val) :
        φ c (outside z o - outside (anchor c) o) = 0 := by
      have hp := (congrArg Prod.fst (hcode z)).trans (hz.trans (ha c).symm)
      have he := hmem c (witness z).val (hp.trans (congrArg Prod.fst (hcode (anchor c))).symm) o
      simpa only [show (witness z).val.leadingOutside = outside z from congrArg Prod.snd (hcode z),
        show (witness (anchor c)).val.leadingOutside = outside (anchor c) from congrArg Prod.snd (hcode (anchor c))] using he
    have hx := agree x rfl
    have hy := agree y hxy.symm
    change φ c _ = 0
    rw [map_sub, sub_eq_zero] at hx hy ⊢
    exact hx.trans hy.symm
  have hc := card_simsLeadingCode_le_of_fiberKernels inside outside (2 ^ (h 2 - b)) φ hinj
    (fun c => ((hker c).trans (by rw [(witness (anchor c)).property])).le) hdiff
  simpa only [SimsLeadingPaid, Nat.card_prod, Nat.card_fun, P.card_first, P.card_mixed,
    card_simsCurrentDigits Z.actual (by decide : 0 < 2), card_simsCurrentDigits Z.actual (by decide : 0 < 3),
    card_simsFirstPairOutsideCore, h] using hc

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsRealizedLeadingRows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsRealizedLeadingRows
