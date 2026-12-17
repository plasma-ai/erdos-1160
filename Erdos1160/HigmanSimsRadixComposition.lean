module

public import Erdos1160.HigmanSimsPrescribedNumerics
public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Compositions of the group-order exponent in global marking order
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {G : Type*} [Group G] [Finite G] {n m : ℕ} {L : SimsWeightChartLayout n 1}

/-- Exactly one positive block for each position of the global marking. -/
abbrev SimsRadixComposition (n m : ℕ) := {c : Composition m // c.length = n}

/-- Read a positive relative-index exponent at its ordinary layer position. -/
def SimsRadixComposition.decode (c : SimsRadixComposition n m) (L : SimsWeightChartLayout n 1)
    (i : ℕ) (j : Fin (L.layerSize i)) : ℕ :=
  c.val.blocksFun (Fin.cast c.property.symm (L.locate i j))

/-- The logarithms of the raw indices in flattened marking order have the same
total as the layer heights. -/
theorem SimsActualWeightChart.sum_rawRadix_log2 [Group.IsNilpotent G]
    (X : SimsActualWeightChart G L) (hcard : Nat.card G = 2 ^ m) :
    (∑ p, (X.rawRadix p).log2) = m := by
  classical
  let c := Finset.univ.sup L.weight
  have hc (p : Fin n) : L.weight p ≤ c := Finset.le_sup (f := L.weight) (Finset.mem_univ p)
  have hm (p : Fin n) (_ : p ∈ Finset.univ) : L.weight p ∈ Finset.Icc 1 c :=
    Finset.mem_Icc.mpr ⟨L.min_weight p, hc p⟩
  rw [← X.sum_heights_eq_of_card hcard hc, ← Finset.sum_fiberwise_of_maps_to hm (fun p => (X.rawRadix p).log2)]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  apply Finset.sum_bij (fun j _ => L.locate i j)
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.locate_weight i j⟩
  · intro j _ k _ h
    exact (L.locate i).injective h
  · intro p hp
    obtain ⟨j, hj⟩ := L.locate_of_weight (Finset.mem_filter.mp hp).2
    exact ⟨j, Finset.mem_univ _, hj⟩
  · intro j _
    rw [X.rawRadix_locate i (Finset.mem_Icc.mp hi).1 j, Nat.log2_two_pow]

/-- Positive layer exponents of a group of order (2^m) give one composition
of (m) in the original global order, with no data stored for empty layers. -/
noncomputable def SimsActualWeightChart.radixComposition [Group.IsNilpotent G]
    (X : SimsActualWeightChart G L) (hcard : Nat.card G = 2 ^ m)
    (hpos : ∀ i j, 0 < X.radixExponent (i + 1) j) : SimsRadixComposition n m := by
  let r (p : Fin n) := (X.rawRadix p).log2
  have hr (p : Fin n) : 0 < r p := by
    have hi : 0 < L.weight p := L.min_weight p
    obtain ⟨d, hw⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨t, ht⟩ := L.locate_of_weight hw
    change 0 < (X.rawRadix p).log2
    rw [← ht, X.rawRadix_locate _ (Nat.succ_pos d), Nat.log2_two_pow]
    exact hpos d t
  let c : Composition m := ⟨List.ofFn r, fun {_} h => (List.forall_mem_ofFn_iff.mpr hr) _ h,
    (List.sum_ofFn (f := r)).trans (X.sum_rawRadix_log2 hcard)⟩
  exact ⟨c, List.length_ofFn⟩

/-- The blocks read the raw relative indices in the global marking order. -/
theorem SimsActualWeightChart.radixComposition_blocks [Group.IsNilpotent G]
    (X : SimsActualWeightChart G L) (hcard : Nat.card G = 2 ^ m)
    (hpos : ∀ i j, 0 < X.radixExponent (i + 1) j) :
    (X.radixComposition hcard hpos).val.blocks = List.ofFn (fun p => (X.rawRadix p).log2) := rfl

/-- The composition recovers every layer exponent at the same fixed layout. -/
theorem SimsActualWeightChart.decode_radixComposition [Group.IsNilpotent G]
    (X : SimsActualWeightChart G L) (hcard : Nat.card G = 2 ^ m)
    (hpos : ∀ i j, 0 < X.radixExponent (i + 1) j) :
    (X.radixComposition hcard hpos).decode L = X.radixExponent := by
  funext i j
  have hi := (L.min_weight (L.locate i j)).trans_eq (L.locate_weight i j)
  change (List.ofFn fun p => (X.rawRadix p).log2)[(L.locate i j).val] = _
  simp only [List.getElem_ofFn]
  rw [X.rawRadix_locate i hi j, Nat.log2_two_pow]

/-- Every prescribed chart supplies a fixed-length composition that decodes to
its entire radix profile. -/
theorem SimsPrescribedChart.exists_radixComposition {S : SimsPrescribedFirstSecond G}
    (C : SimsPrescribedChart S) (hcard : Nat.card G = 2 ^ m) :
    ∃ c : SimsRadixComposition C.size m, c.decode C.layout = C.chart.actual.radixExponent := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := (IsPGroup.of_card hcard).isNilpotent
  exact ⟨C.chart.actual.radixComposition hcard C.radix_pos,
    C.chart.actual.decode_radixComposition hcard C.radix_pos⟩

/-- Fixed-length codes fit within the full composition alphabet. -/
theorem card_simsRadixComposition_le (n m : ℕ) :
    Nat.card (SimsRadixComposition n m) ≤ 2 ^ (m - 1) :=
  (Nat.card_le_card_of_injective Subtype.val (Subtype.val_injective (p := fun c : Composition m => c.length = n))).trans_eq
    (by rw [Nat.card_eq_fintype_card, composition_card])

/-- A family of decoded profiles is finite even though an unrestricted profile
has a natural-valued coordinate at each marked position. -/
theorem finite_simsRadixProfiles (L : SimsWeightChartLayout n 1)
    (M : Set ((i : ℕ) → Fin (L.layerSize i) → ℕ))
    (hM : ∀ r ∈ M, ∃ c : SimsRadixComposition n m, c.decode L = r) : M.Finite :=
  (Set.finite_range (fun c : SimsRadixComposition n m => c.decode L)).subset (fun r hr => hM r hr)

/-- The number of distinct profiles on a fixed layout is bounded by the
number of compositions of the group-order exponent. -/
theorem card_simsRadixProfiles_le (L : SimsWeightChartLayout n 1)
    (M : Set ((i : ℕ) → Fin (L.layerSize i) → ℕ))
    (hM : ∀ r ∈ M, ∃ c : SimsRadixComposition n m, c.decode L = r) :
    Nat.card M ≤ 2 ^ (m - 1) := by
  classical
  choose c hc using fun r : M => hM r.val r.property
  have hinj : Function.Injective c := by
    intro r s h
    apply Subtype.ext
    exact (hc r).symm.trans ((congrArg (fun a : SimsRadixComposition n m => a.decode L)
      h).trans (hc s))
  exact (Nat.card_le_card_of_injective c hinj).trans (card_simsRadixComposition_le n m)

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsPrescribedChart.exists_radixComposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsPrescribedChart.exists_radixComposition

/--
info: 'Erdos1160.Higman.card_simsRadixProfiles_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsRadixProfiles_le
