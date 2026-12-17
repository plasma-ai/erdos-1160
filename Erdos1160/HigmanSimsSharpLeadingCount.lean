module

public import Erdos1160.HigmanSimsActualLeadingRecovery
public import Erdos1160.HigmanSimsGradedAdjointReference

meta import Lean.Elab.Tactic.Omega

/-!
# Counting realized leading core rows with a bounded adjoint image
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
attribute [local instance] simsReadLayerCommGroup

variable {R : Type*} [Group R] [Finite R] [Group.IsNilpotent R]
variable {n s : ℕ} {L : SimsWeightChartLayout n 1}
variable {P : SimsCurrentSites L s} {Z : SimsStoredWeightChart R L (List.finRange n)}

namespace SimsCurrentWitness

variable (W : SimsCurrentWitness P Z 0)

/-- The higher core rows with their first endpoint at one specified weight. -/
noncomputable def leadingHigherRows (u : ℕ) (hu : 3 ≤ u) :
    Fin (L.layerSize u) → Fin s → SimsCurrentDigits Z.actual (u + 1) :=
  fun a k => W.digits (L.locate u a) (P.mark k)
    (P.heavy_lt_mark _ (by rw [L.locate_weight]; omega) k) (u + 1)

private theorem gradedEquiv_eq_leadingLayerEquiv (T : SimsGradedTransport W.chart Z) {u : ℕ} (hu : 0 < u) :
    T.equiv u = (W.leadingLayerEquiv u hu).toAdditive := by
  have h : (T.equiv u).toAddMonoidHom = (W.leadingLayerEquiv u hu).toAdditive.toAddMonoidHom := by
    apply AddMonoidHom.eq_of_eqOn_dense (W.chart.actual.homogeneousMarks_generate u hu)
    rintro _ ⟨a, rfl⟩
    have hp := (L.locate_weight u a).ge
    change T.equiv u (W.chart.actual.homogeneousMark u (L.locate u a) hp) =
      (W.leadingLayerEquiv u hu).toAdditive (W.chart.actual.homogeneousMark u (L.locate u a) hp)
    rw [T.map_mark u hu]
    obtain ⟨p, he⟩ := ((SimsWeightChartTailLayout.ofCut L u).mem_range_label (L.locate u a)).mpr hp
    have hp' : u ≤ L.weight ((SimsWeightChartTailLayout.ofCut L u).label p) := by
      rw [he]
      exact hp
    have hm := congrArg Additive.ofMul (W.leadingLayerEquiv_marked u hu p)
    change (W.leadingLayerEquiv u hu).toAdditive
        (W.chart.actual.homogeneousMark u ((SimsWeightChartTailLayout.ofCut L u).label p) hp') =
      Z.actual.homogeneousMark u ((SimsWeightChartTailLayout.ofCut L u).label p) hp' at hm
    simpa only [he] using hm.symm
  exact AddEquiv.ext fun x => DFunLike.congr_fun h x

private theorem exists_transportedAdjointCode (T : SimsGradedTransport W.chart Z) {u b : ℕ}
    (hu : 0 < u) (hb : P.breadth W.chart.actual u ≤ b) :
    ∃ code : Fin s → SimsBoundedGradedAdjoint R u b, ∀ k,
      (code k).val = T.bracket 1 u (Z.actual.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge) := by
  obtain ⟨code, he⟩ := W.exists_gradedAdjointCode hu hb
  refine ⟨code, ?_⟩
  intro k
  apply AddMonoidHom.ext
  intro x
  have h := he k ((T.equiv u).symm x)
  have hu' : 0 < 1 + u := by omega
  change (code k).val ((W.leadingLayerEquiv u hu).toAdditive ((T.equiv u).symm x)) =
    (W.leadingLayerEquiv (1 + u) hu').toAdditive
      ((P.gradedAdjoint W.chart.actual hu k).val ((T.equiv u).symm x)) at h
  rw [← W.gradedEquiv_eq_leadingLayerEquiv T hu, ← W.gradedEquiv_eq_leadingLayerEquiv T hu',
    AddEquiv.apply_symm_apply] at h
  rw [SimsGradedTransport.bracket, simsTransportBracket_apply,
    ← T.map_mark 1 Nat.zero_lt_one (P.mark k) (P.weight_mark k).ge, AddEquiv.symm_apply_apply]
  exact h

/-- A common transported adjoint tuple determines the higher core digits at that weight. -/
private theorem leadingHigherRows_eq_of_commonCode (V : SimsCurrentWitness P Z 0)
    (TW : SimsGradedTransport W.chart Z) (TV : SimsGradedTransport V.chart Z)
    {u : ℕ} (hu : 3 ≤ u)
    (he : ∀ k, TW.bracket 1 u (Z.actual.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge) =
      TV.bracket 1 u (Z.actual.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge)) :
    W.leadingHigherRows u hu = V.leadingHigherRows u hu := by
  funext a k t
  let p := L.locate u a
  let q := P.mark k
  have hp : L.weight p = u := L.locate_weight u a
  have hq : L.weight q = 1 := P.weight_mark k
  have hlt : p < q := P.heavy_lt_mark p (by omega) k
  let x := Z.actual.homogeneousMark u p hp.ge
  let y := Z.actual.homogeneousMark 1 q hq.ge
  have hab : TW.bracket u 1 x y = TV.bracket u 1 x y := by
    rw [TW.bracket_skew u 1 x y, TV.bracket_skew u 1 x y,
      DFunLike.congr_fun (he k) x]
  have hslice := (TW.bracket_mark_eq_slice p q hlt hp hq).symm.trans
    (hab.trans (TV.bracket_mark_eq_slice p q hlt hp hq))
  have hb (X : SimsCurrentWitness P Z 0) (i : Fin (L.layerSize (u + 1))) :
      X.chart.bracket p q (L.locate (u + 1) i) < 2 ^ Z.actual.radixExponent (u + 1) i := by
    have hbound := (X.digits p q hlt (u + 1) i).isLt
    exact hbound.trans_eq (Z.actual.rawRadix_locate (u + 1) (Nat.succ_pos u) i)
  exact Fin.ext ((Z.actual.sliceValue_finRange_eq_iff (Nat.succ_pos u) _ _ (hb W) (hb V)).mp hslice t)

end SimsCurrentWitness

/-- The different higher core rows realized at a fixed weight with an upper
bound on the adjoint image size. -/
noncomputable abbrev SimsRealizedHigherRows (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n)) (u : ℕ) (hu : 3 ≤ u) (b : ℕ) :=
  Set.range (fun W : {W : SimsCurrentWitness P Z 0 // P.breadth W.chart.actual u ≤ b} =>
    W.val.leadingHigherRows u hu)

/-- Distinct raw rows fit in the smaller of their digit alphabet and the
bounded adjoint alphabet. -/
theorem card_simsRealizedHigherRows_le (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n)) {u b : ℕ} (hu : 3 ≤ u)
    (hb : b ≤ ∑ t, Z.actual.radixExponent (u + 1) t) :
    let x := ∑ t, Z.actual.radixExponent u t
    let y := ∑ t, Z.actual.radixExponent (u + 1) t
    Nat.card (SimsRealizedHigherRows P Z u hu b) ≤ 2 ^
      min (L.layerSize u * (s * y)) (s * (b * (x + y - b + 1))) := by
  classical
  intro x y
  let M := SimsRealizedHigherRows P Z u hu b
  have hraw : Nat.card M ≤ 2 ^ (L.layerSize u * (s * y)) := by
    refine (Nat.card_le_card_of_injective (fun a : M => a.val) Subtype.val_injective).trans_eq ?_
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      card_simsCurrentDigits Z.actual (Nat.succ_pos u), ← pow_mul, ← pow_mul]
    simp only [y, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hu' : 0 < u := by omega
  let witness (a : M) := Classical.choose a.property
  have hw (a : M) : (witness a).val.leadingHigherRows u hu = a.val := Classical.choose_spec a.property
  let trans (a : M) : SimsGradedTransport (witness a).val.chart Z :=
    Classical.choice ((witness a).val.prior.exists_gradedTransport SimsCurrentWitness.cap)
  choose code hcode using fun a : M => (witness a).val.exists_transportedAdjointCode (trans a) hu' (witness a).property
  have hinj : Function.Injective code := by
    intro a b he
    apply Subtype.ext
    rw [← hw a, ← hw b]
    apply (witness a).val.leadingHigherRows_eq_of_commonCode (witness b).val (trans a) (trans b) hu
    intro k
    rw [← hcode a k, ← hcode b k, he]
  let : Finite (SimsReadAddLayer R u →+ SimsReadAddLayer R (1 + u)) :=
    Finite.of_injective (fun f : SimsReadAddLayer R u →+ SimsReadAddLayer R (1 + u) =>
      (f : SimsReadAddLayer R u → SimsReadAddLayer R (1 + u))) DFunLike.coe_injective
  have hmap : Nat.card M ≤ 2 ^ (s * (b * (x + y - b + 1))) :=
    (Nat.card_le_card_of_injective code hinj).trans (card_simsBoundedGradedAdjointTuples_le Z.actual hu' hb)
  by_cases h : L.layerSize u * (s * y) ≤ s * (b * (x + y - b + 1))
  · rwa [min_eq_left h]
  · rwa [min_eq_right (le_of_not_ge h)]

/-- Complete homogeneous slices with a prescribed breadth at every positive weight. -/
noncomputable abbrev SimsRealizedLeadingSlicesAtBreadths (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n)) (b : ℕ → ℕ) :=
  Set.range (fun W : {W : SimsCurrentWitness P Z 0 // ∀ u, 0 < u → P.breadth W.chart.actual u = b u} =>
    W.val.slice)

/-- The grading permits the better of the raw and bounded-image alphabet
at each higher weight independently. -/
theorem card_simsRealizedLeadingSlicesAtBreadths_le (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n)) (b : ℕ → ℕ) (c : ℕ)
    (hweight : ∀ p, L.weight p ≤ c)
    (hcap : ∀ u ∈ Finset.Icc 3 c, b u ≤ ∑ t, Z.actual.radixExponent (u + 1) t) :
    let h := fun u => ∑ t, Z.actual.radixExponent u t
    Nat.card (SimsRealizedLeadingSlicesAtBreadths P Z b) ≤ Nat.card (SimsRealizedLeadingRows P Z (b 2)) *
      2 ^ ∑ u ∈ Finset.Icc 3 c,
        min (L.layerSize u * (s * h (u + 1))) (s * (b u * (h u + h (u + 1) - b u + 1))) := by
  classical
  intro h
  let M := SimsRealizedLeadingSlicesAtBreadths P Z b
  let U := Finset.Icc 3 c
  let H (u : U) := SimsRealizedHigherRows P Z u.val (Finset.mem_Icc.mp u.property).1 (b u.val)
  let F := SimsRealizedLeadingRows P Z (b 2)
  let W (x : M) := Classical.choose x.property
  have hw (x : M) : (W x).val.slice = x.val := Classical.choose_spec x.property
  let first (x : M) : F :=
    ⟨((W x).val.leadingPaid, (W x).val.leadingOutside), ⟨⟨(W x).val, (W x).property 2 (by decide)⟩, rfl⟩⟩
  let higher (x : M) (u : U) : H u := by
    have hu : 3 ≤ u.val := (Finset.mem_Icc.mp u.property).1
    exact ⟨(W x).val.leadingHigherRows u.val hu,
      ⟨⟨(W x).val, ((W x).property u.val (by omega)).le⟩, rfl⟩⟩
  let encode (x : M) : F × ((u : U) → H u) := (first x, higher x)
  have hinj : Function.Injective encode := by
    intro x y he
    have hc := congrArg (fun r : F × ((u : U) → H u) => r.1.val) he
    have hout := congrArg Prod.snd hc
    have hp := congrArg Prod.fst hc
    have hhigher : (W x).val.inside.2.2 = (W y).val.inside.2.2 := by
      funext p k t
      apply Fin.ext
      let u : U := ⟨L.weight p.val, Finset.mem_Icc.mpr ⟨p.property, hweight p.val⟩⟩
      obtain ⟨a, ha⟩ := L.locate_of_weight (show L.weight p.val = u.val from rfl)
      have hh := congrArg (fun r : F × ((u : U) → H u) => (r.2 u).val a k) he
      have hu : 3 ≤ u.val := (Finset.mem_Icc.mp u.property).1
      change (W x).val.leadingHigherRows u.val hu a k = (W y).val.leadingHigherRows u.val hu a k at hh
      have hd := congrArg (fun d : SimsCurrentDigits Z.actual (u.val + 1) => (d t).val) hh
      change (W x).val.chart.bracket (L.locate u.val a) (P.mark k) (L.locate (u.val + 1) t) =
        (W y).val.chart.bracket (L.locate u.val a) (P.mark k) (L.locate (u.val + 1) t) at hd
      rw [ha] at hd
      exact hd
    have hpaid : (W x).val.inside = (W y).val.inside :=
      Prod.ext (congrArg (fun c : SimsLeadingPaid P Z.actual => c.1) hp)
        (Prod.ext (congrArg (fun c : SimsLeadingPaid P Z.actual => c.2) hp) hhigher)
    apply Subtype.ext
    rw [← hw x, ← hw y]
    funext p q hpq t
    exact Fin.ext ((W x).val.leadingBracket_eq_of_paid (W y).val hpaid hout p q hpq _ (L.locate_weight _ t))
  let cost (u : ℕ) := min (L.layerSize u * (s * h (u + 1))) (s * (b u * (h u + h (u + 1) - b u + 1)))
  calc
    _ ≤ Nat.card (F × ((u : U) → H u)) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card F * ∏ u : U, Nat.card (H u) := by rw [Nat.card_prod, Nat.card_pi]
    _ ≤ Nat.card F * ∏ u : U, 2 ^ cost u.val := by
      apply Nat.mul_le_mul_left
      exact Finset.prod_le_prod fun u _ =>
        card_simsRealizedHigherRows_le P Z (Finset.mem_Icc.mp u.property).1 (hcap u.val u.property)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort]

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsRealizedLeadingSlicesAtBreadths_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsRealizedLeadingSlicesAtBreadths_le
