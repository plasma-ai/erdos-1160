module

public import Erdos1160.HigmanSimsProfileBreadth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
attribute [local instance] simsReadLayerCommGroup

variable {G : Type*} [Group G] [Finite G] {n s : ℕ} {L : SimsWeightChartLayout n 1}
variable {P : SimsCurrentSites L s} {Z : SimsStoredWeightChart G L (List.finRange n)}

private def simsSumImageMap {B : Type*} [AddCommGroup B] (D : Fin s → AddSubgroup B) :
    ((j : Fin s) → D j) →+ B where
  toFun x := ∑ j, (x j : B)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

private theorem simsSumImageMap_single {B : Type*} [AddCommGroup B] (D : Fin s → AddSubgroup B) (k : Fin s) (z : D k) :
    simsSumImageMap D (Pi.single k z) = (z : B) := by
  classical
  change (∑ j, ((Pi.single (M := fun j => ↥(D j)) k z j : D j) : B)) = _
  rw [Finset.sum_eq_single k, Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    rfl
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- The adjoint image cannot exceed either of its two consecutive layers. -/
theorem SimsCurrentSites.breadth_le_min (P : SimsCurrentSites L s) (X : SimsActualWeightChart G L) {u : ℕ} (hu : 0 < u) :
    P.breadth X u ≤ min (∑ t, X.radixExponent u t) (∑ t, X.radixExponent (u + 1) t) := by
  obtain ⟨hb, hpow⟩ := P.breadth_spec X hu
  refine le_min hb ?_
  obtain ⟨h, hmax⟩ := exists_simsReferenceMaxAdjoint (P.markedCore X) u
  let f := simsRightHomogeneousBracket G 1 u (h : SimsReadAddLayer G 1)
  have hr : simsMaxAdjointOrder (P.markedCore X) u = Nat.card f.range := simsMaxAdjointOrder_eq_of_max _ _ h hmax
  have hc := Nat.card_le_card_of_injective (fun x : f.range => (x : SimsReadAddLayer G (1 + u))) Subtype.val_injective
  rw [← hr, hpow, Nat.add_zero, X.card_homogeneousLayer_eq_two_pow (by omega : 0 < 1 + u), Nat.add_comm 1 u] at hc
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hc

/-- If the successor has order one, the breadth at the terminal layer is zero. -/
theorem SimsCurrentSites.breadth_eq_zero_of_successor (P : SimsCurrentSites L s) (X : SimsActualWeightChart G L)
    {u : ℕ} (hu : 0 < u) (hz : (∑ t, X.radixExponent (u + 1) t) = 0) : P.breadth X u = 0 :=
  Nat.eq_zero_of_le_zero (((P.breadth_le_min X hu).trans (min_le_right _ _)).trans_eq hz)

/-- Each core mark contributes one adjoint image to the successor. -/
private theorem simsSuccessorHeight_le (P : SimsCurrentSites L s) (X : SimsActualWeightChart G L) {u : ℕ} (hu : 0 < u)
    (hgen : AddSubgroup.closure {v : SimsReadAddLayer G (u + 1) | ∃ x : SimsReadAddLayer G u, ∃ k : Fin s,
      simsRightHomogeneousBracket G u 1 x (X.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge) = v} = ⊤) :
    (∑ t, X.radixExponent (u + 1) t) ≤ s * P.breadth X u := by
  classical
  let mark (k : Fin s) := X.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge
  let f (k : Fin s) := simsRightHomogeneousBracket G 1 u (mark k)
  let D (k : Fin s) := (f k).range
  let cast := simsHomogeneousCast (SimsReadAddLayer G) (Nat.add_comm 1 u)
  let F := cast.comp (simsSumImageMap D)
  have hsurj : Function.Surjective F := by
    apply AddMonoidHom.range_eq_top.mp
    apply eq_top_iff.mpr
    rw [← hgen]
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x, k, rfl⟩
    rw [simsRightHomogeneousBracket_skew G u 1 x (mark k)]
    apply F.range.neg_mem
    let z : D k := ⟨f k x, ⟨x, rfl⟩⟩
    refine ⟨Pi.single k z, ?_⟩
    change cast (simsSumImageMap D (Pi.single k z)) = _
    rw [simsSumImageMap_single]
  obtain ⟨h, hmax⟩ := exists_simsReferenceMaxAdjoint (P.markedCore X) u
  have hord := simsMaxAdjointOrder_eq_of_max (P.markedCore X) u h hmax
  have bound (k : Fin s) : Nat.card (D k) ≤ 2 ^ P.breadth X u := by
    have hm : mark k ∈ P.markedCore X := AddSubgroup.subset_closure (Set.mem_range_self k)
    exact (hmax ⟨_, hm⟩).trans_eq (hord.symm.trans (P.breadth_spec X hu).2)
  have hpow : 2 ^ (∑ t, X.radixExponent (u + 1) t) ≤ 2 ^ (s * P.breadth X u) := calc
    _ = Nat.card (SimsReadAddLayer G (u + 1)) := (X.card_homogeneousLayer_eq_two_pow (Nat.succ_pos u)).symm
    _ ≤ Nat.card ((k : Fin s) → D k) := Nat.card_le_card_of_surjective F hsurj
    _ = ∏ k, Nat.card (D k) := Nat.card_pi
    _ ≤ ∏ _ : Fin s, 2 ^ P.breadth X u := Finset.prod_le_prod fun k _ => bound k
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hpow

/-- Every nonempty leading profile satisfies the successor breadth inequality. -/
theorem SimsCurrentWitness.successorHeight_le [Group.IsNilpotent G] (W : SimsCurrentWitness P Z 1)
    {u : ℕ} (hu : 0 < u) : (∑ t, Z.actual.radixExponent (u + 1) t) ≤ s * P.breadth Z.actual u := by
  rw [← W.radixExponent_eq, ← W.breadth_eq hu]
  apply simsSuccessorHeight_le P W.chart.actual hu
  obtain ⟨h₂, hstep⟩ := W.chart.actual.coreBracket_generates_of_secondMarks P.mark P.weight_mark P.a P.b
    (fun j => W.chart.eq_mark_of_bracket_eq_single (P.mark.strictMono (P.lt j)) (W.second j))
  apply eq_top_iff.mpr
  by_cases h : u = 1
  · subst u
    refine (eq_top_iff.mp h₂).trans (AddSubgroup.closure_mono ?_)
    rintro v ⟨x, _, y, ⟨k, rfl⟩, he⟩
    exact ⟨x, k, he⟩
  · refine (eq_top_iff.mp (hstep u (by omega))).trans (AddSubgroup.closure_mono ?_)
    rintro v ⟨x, y, ⟨k, rfl⟩, he⟩
    exact ⟨x, k, he⟩

end Erdos1160.Higman
