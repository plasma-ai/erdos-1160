module

public import Erdos1160.HigmanSimsTransportedLeadingBrackets
public import Erdos1160.HigmanSimsOrdinaryRowRead
public import Erdos1160.HigmanSimsRightOrdinaryBracketSkew
import Erdos1160.HigmanSimsActualShiftedDefectChart

meta import Lean.Elab.Tactic.Omega

/-!
# Transporting the ordinary bracket to common marked layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H]
variable {n cut : ℕ} {L : SimsWeightChartLayout n 1} {ord : List (Fin n)}

/-- Common additive layers obtained from the radix blocks and power rows. -/
structure SimsGradedTransport (X : SimsStoredWeightChart G L ord) (Y : SimsStoredWeightChart H L ord) where
  equiv : ∀ i, SimsReadAddLayer G i ≃+ SimsReadAddLayer H i
  radix_eq : ∀ i, 0 < i → X.actual.radixExponent i = Y.actual.radixExponent i
  map_mark : ∀ i, 0 < i → ∀ p hp, equiv i (X.actual.homogeneousMark i p hp) = Y.actual.homogeneousMark i p hp
  map_slice : ∀ i, 0 < i → ∀ l r, equiv i (X.actual.sliceValue i l r) = Y.actual.sliceValue i l r

private theorem subsingleton_zeroLayer (G : Type*) [Group G] : Subsingleton (SimsReadAddLayer G 0) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨u, hu⟩ := simsWeightStripMap_surjective G 0 1 x.toMul
  apply Additive.toMul.injective
  rw [← hu]
  exact Subtype.ext ((QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_top (u : G)))

private noncomputable def zeroLayerEquiv (G H : Type*) [Group G] [Group H] :
    SimsReadAddLayer G 0 ≃+ SimsReadAddLayer H 0 := by
  letI := subsingleton_zeroLayer G
  letI := subsingleton_zeroLayer H
  letI := uniqueOfSubsingleton (0 : SimsReadAddLayer G 0)
  letI := uniqueOfSubsingleton (0 : SimsReadAddLayer H 0)
  exact AddEquiv.ofUnique

theorem SimsStoredChartPrefix.exists_gradedTransport [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H]
    {X : SimsStoredWeightChart G L ord} {Y : SimsStoredWeightChart H L ord}
    (P : SimsStoredChartPrefix X Y cut 0) (hcut : ∀ p, L.weight p < cut) :
    Nonempty (SimsGradedTransport X Y) := by
  have hex (i : ℕ) (hi : 0 < i) := (P.allCuts_of_weight_lt hcut (i + 1)).exists_zeroLayerEquiv hi le_rfl
  choose e hm hs _ using hex
  let E : ∀ i, SimsReadAddLayer G i ≃+ SimsReadAddLayer H i
    | 0 => zeroLayerEquiv G H
    | i + 1 => e (i + 1) (Nat.succ_pos i)
  refine ⟨⟨E, ?_, ?_, ?_⟩⟩
  · intro i hi
    exact List.ofFn_injective ((P.allCuts_of_weight_lt hcut (i + 1)).layer_blocks i hi (Nat.lt_succ_self i))
  · rintro (_ | i) hi
    · exact (Nat.lt_irrefl 0 hi).elim
    · exact hm _ hi
  · rintro (_ | i) hi
    · exact (Nat.lt_irrefl 0 hi).elim
    · exact hs _ hi

namespace SimsGradedTransport

variable {X : SimsStoredWeightChart G L ord} {Y : SimsStoredWeightChart H L ord} (T : SimsGradedTransport X Y)

noncomputable def bracket : SimsHomogeneousOperation (SimsReadAddLayer H) 0 := fun i j =>
  simsTransportBracket (T.equiv i) (T.equiv j) (T.equiv (i + j)) (simsRightHomogeneousBracket G i j)

private theorem map_cast {a b : ℕ} (h : a = b) (v : SimsReadAddLayer G a) :
    T.equiv b (simsHomogeneousCast (SimsReadAddLayer G) h v) =
      simsHomogeneousCast (SimsReadAddLayer H) h (T.equiv a v) := by
  subst b
  rfl

theorem bracket_skew : SimsHomogeneousSkew T.bracket := by
  intro i j x y
  simpa only [bracket, simsTransportBracket_apply, map_neg, map_cast, Nat.add_zero] using
    congrArg (T.equiv (i + j)) (simsRightHomogeneousBracket_skew G i j ((T.equiv i).symm x) ((T.equiv j).symm y))

theorem bracket_jacobi {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (x : SimsReadAddLayer H i) (y : SimsReadAddLayer H j) (z : SimsReadAddLayer H k) :
    T.bracket (i + j) k (T.bracket i j x y) z +
      simsHomogeneousCast (SimsReadAddLayer H) (by omega : j + k + i = i + j + k)
        (T.bracket (j + k) i (T.bracket j k y z) x) +
      simsHomogeneousCast (SimsReadAddLayer H) (by omega : k + i + j = i + j + k)
        (T.bracket (k + i) j (T.bracket k i z x) y) = 0 := by
  simpa only [bracket, simsTransportBracket_apply, AddEquiv.symm_apply_apply, map_add, map_zero, map_cast] using
    congrArg (T.equiv (i + j + k)) (simsRightHomogeneousBracket_jacobi hi hj hk
      ((T.equiv i).symm x) ((T.equiv j).symm y) ((T.equiv k).symm z))

/-- Evaluate the transported source bracket on the target's ordered marks. -/
theorem bracket_mark_eq_slice {i j : ℕ} (p q : Fin n) (hpq : p < q)
    (hp : L.weight p = i) (hq : L.weight q = j) :
    T.bracket i j (Y.actual.homogeneousMark i p hp.ge) (Y.actual.homogeneousMark j q hq.ge) =
      Y.actual.sliceValue (i + j) ord (X.bracket p q) := by
  have hi := (L.min_weight p).trans_eq hp
  have hj := (L.min_weight q).trans_eq hq
  rw [bracket, simsTransportBracket_apply, ← T.map_mark i hi p hp.ge, ← T.map_mark j hj q hq.ge,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, X.homogeneousBracket_eq_sliceValue p q hpq hp hq,
    T.map_slice (i + j) (Nat.add_pos_left hi j)]

section

variable {X : SimsStoredWeightChart G L (List.finRange n)} {Y : SimsStoredWeightChart H L (List.finRange n)}
variable (T : SimsGradedTransport X Y)

/-- Agreement of bracket values on two ordered marks recovers their bounded leading digits. -/
theorem bracket_mark_eq_iff_digits [Finite H] {i j : ℕ} (p q : Fin n) (hpq : p < q)
    (hp : L.weight p = i) (hq : L.weight q = j)
    (hx : ∀ t, X.bracket p q (L.locate (i + j) t) < 2 ^ X.actual.radixExponent (i + j) t)
    (hy : ∀ t, Y.bracket p q (L.locate (i + j) t) < 2 ^ Y.actual.radixExponent (i + j) t) :
    T.bracket i j (Y.actual.homogeneousMark i p hp.ge) (Y.actual.homogeneousMark j q hq.ge) =
      simsRightHomogeneousBracket H i j (Y.actual.homogeneousMark i p hp.ge) (Y.actual.homogeneousMark j q hq.ge) ↔
      ∀ t, X.bracket p q (L.locate (i + j) t) = Y.bracket p q (L.locate (i + j) t) := by
  rw [T.bracket_mark_eq_slice p q hpq hp hq, Y.homogeneousBracket_eq_sliceValue p q hpq hp hq]
  have hpos := Nat.add_pos_left ((L.min_weight p).trans_eq hp) j
  exact Y.actual.sliceValue_finRange_eq_iff hpos _ _ (T.radix_eq _ hpos ▸ hx) hy

/-- Recover the stored digits at the exact output weight from the usual bounds on the whole row. -/
theorem leadingRow_eq_of_bracket_mark_eq [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {i j : ℕ} (p q : Fin n) (hpq : p < q) (hp : L.weight p = i) (hq : L.weight q = j)
    (hx : ∀ t, X.bracket p q t < X.actual.rawRadix t)
    (hy : ∀ t, Y.bracket p q t < Y.actual.rawRadix t)
    (he : T.bracket i j (Y.actual.homogeneousMark i p hp.ge) (Y.actual.homogeneousMark j q hq.ge) =
      simsRightHomogeneousBracket H i j (Y.actual.homogeneousMark i p hp.ge) (Y.actual.homogeneousMark j q hq.ge))
    (t : Fin n) (ht : L.weight t = i + j) : X.bracket p q t = Y.bracket p q t := by
  have hpos := Nat.add_pos_left ((L.min_weight p).trans_eq hp) j
  obtain ⟨u, rfl⟩ := L.locate_of_weight ht
  apply (T.bracket_mark_eq_iff_digits p q hpq hp hq _ _).mp he u
  · intro v
    exact (hx _).trans_eq (X.actual.rawRadix_locate (i + j) hpos v)
  · intro v
    exact (hy _).trans_eq (Y.actual.rawRadix_locate (i + j) hpos v)

end

end SimsGradedTransport

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsGradedTransport.bracket_jacobi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsGradedTransport.bracket_jacobi
