module

public import Erdos1160.HigmanSimsPrescribedChart
public import Erdos1160.HigmanSimsPowerRowParity
import Erdos1160.HigmanSimsSuccessorRadixEncoding
import Erdos1160.PrimeRelativeMarkedEquiv

/-!
# Frattini bases and total height of a prescribed Sims chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped BigOperators

attribute [local instance] simsReadLayerCommGroup

variable {G : Type*} [Group G] [Finite G]

/-- In the given marking order, the actual positive-weight marks project to a
basis in binary coordinates for the Frattini quotient of their ordinary layer. -/
theorem SimsPrescribedChart.exists_frattiniBasis {S : SimsPrescribedFirstSecond G}
    (C : SimsPrescribedChart S) (hG : IsPGroup 2 G) (i : ℕ) :
    let A := SimsReadLayer G (i + 1)
    let V := Fin (Group.rank A) → ZMod 2
    ∃ (e : (A ⧸ frattini A) ≃* Multiplicative V)
      (B : Module.Basis (Fin (C.layout.layerSize (i + 1))) (ZMod 2) V),
      let π := (e.toMonoidHom.comp (QuotientGroup.mk' (frattini A))).toAdditive
      ∀ j, π (C.chart.actual.homogeneousMark (i + 1) (C.layout.locate (i + 1) j)
        (C.layout.locate_weight (i + 1) j).ge) = B j := by
  classical
  intro A V
  let X := C.chart.actual
  let x := simsWeightChartProjectedMarks C.layout X.mark X.mark_weight (i + 1)
  have hA : IsPGroup 2 A := (hG.to_subgroup _).of_surjective (simsWeightStripMap G (i + 1) (i + 2))
    (simsWeightStripMap_surjective G (i + 1) (i + 2))
  have hr : C.layout.layerSize (i + 1) = Group.rank A :=
    (C.layer_rank i).trans (Group.rank_congr (simsWeightFactorEquivStrip G (i + 1)))
  obtain ⟨piv, e, he⟩ := exists_simsFrattiniPivots_of_generating_tuple hA x (X.layer_generates _ (Nat.succ_pos i))
  let σ := Equiv.ofBijective piv ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨piv.injective, by simpa only [Fintype.card_fin] using hr.symm⟩)
  let B := (Pi.basisFun (ZMod 2) (Fin (Group.rank A))).reindex σ
  refine ⟨e, B, fun j => ?_⟩
  obtain ⟨k, rfl⟩ := σ.surjective j
  simp only [B, Module.Basis.reindex_apply, σ.symm_apply_apply, Pi.basisFun_apply]
  change Multiplicative.toAdd (e (QuotientGroup.mk' (frattini A) (x (piv k)))) = _
  rw [he]
  ext j
  by_cases hj : j = k <;> simp [hj]

/-- The original stored power digits within every positive layer are even. -/
theorem SimsPrescribedChart.sameLayerPower_even {S : SimsPrescribedFirstSecond G}
    (C : SimsPrescribedChart S) (hG : IsPGroup 2 G) (i : ℕ) (p q : Fin (C.layout.layerSize (i + 1))) :
    Even (C.chart.power (C.layout.locate (i + 1) p) (C.layout.locate (i + 1) q)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨e, B, he⟩ := C.exists_frattiniBasis hG i
  exact C.chart.sameLayerPower_even _ B he p q (C.radix_pos i p)

variable {n : ℕ} {L : SimsWeightChartLayout n 1}

/-- All relative-index heights of a full chart add to the binary exponent
of the group order. The upper weight bound may exceed the last marked layer. -/
theorem SimsActualWeightChart.card_eq_two_pow_sum_heights [Group.IsNilpotent G]
    (X : SimsActualWeightChart G L) (c : ℕ) (hc : ∀ p, L.weight p ≤ c) :
    Nat.card G = 2 ^ (∑ i ∈ Finset.Icc 1 c, ∑ j, X.radixExponent i j) := by
  classical
  have hcard := card_eq_prod_of_generatorPrefix_relIndex X.mark X.rawRadix X.generates (fun _ => rfl)
  have hr : Nat.card G = ∏ p, X.rawRadix p :=
    (Nat.card_congr (Subgroup.topEquiv (G := G)).symm.toEquiv).trans hcard
  have hmaps (p : Fin n) (_ : p ∈ Finset.univ) : L.weight p ∈ Finset.Icc 1 c :=
    Finset.mem_Icc.mpr ⟨L.min_weight p, hc p⟩
  rw [hr, ← Finset.prod_fiberwise_of_maps_to hmaps X.rawRadix, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.prod_pow_eq_pow_sum]
  symm
  apply Finset.prod_bij (fun j _ => L.locate i j)
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.locate_weight i j⟩
  · intro j _ k _ h
    exact (L.locate i).injective h
  · intro p hp
    obtain ⟨j, hj⟩ := L.locate_of_weight (Finset.mem_filter.mp hp).2
    exact ⟨j, Finset.mem_univ _, hj⟩
  · intro j _
    exact (X.rawRadix_locate i (Finset.mem_Icc.mp hi).1 j).symm

/-- With the order specified as a power of two, its exponent is the sum of the
layer heights at the same cutoff used by the profile. -/
theorem SimsActualWeightChart.sum_heights_eq_of_card [Group.IsNilpotent G]
    (X : SimsActualWeightChart G L) {m c : ℕ} (hcard : Nat.card G = 2 ^ m) (hc : ∀ p, L.weight p ≤ c) :
    (∑ i ∈ Finset.Icc 1 c, ∑ j, X.radixExponent i j) = m :=
  Nat.pow_right_injective Nat.prime_two.one_lt ((X.card_eq_two_pow_sum_heights c hc).symm.trans hcard)

/-- The total height up to the largest marked weight is the binary logarithm
of the group order, also for the trivial group. -/
theorem SimsActualWeightChart.sum_heights_eq_log2 [Group.IsNilpotent G]
    (X : SimsActualWeightChart G L) :
    (∑ i ∈ Finset.Icc 1 (Finset.univ.sup L.weight), ∑ j, X.radixExponent i j) = (Nat.card G).log2 := by
  rw [X.card_eq_two_pow_sum_heights _ (fun p => Finset.le_sup (f := L.weight) (Finset.mem_univ p)),
    Nat.log2_two_pow]

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsPrescribedChart.sameLayerPower_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsPrescribedChart.sameLayerPower_even

/--
info: 'Erdos1160.Higman.SimsActualWeightChart.sum_heights_eq_log2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsActualWeightChart.sum_heights_eq_log2
