module

public import Erdos1160.HigmanSimsBreadthAlphabet
public import Erdos1160.HigmanSimsCurrentSiteCount
public import Erdos1160.HigmanSimsLayoutEncoding
public import Erdos1160.HigmanSimsRadixComposition

import Mathlib.Algebra.BigOperators.Ring.Finset

meta import Lean.Elab.Tactic.Omega

/-!
# The finite layout, radix, site, and breadth data of Sims profiles
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {n k : ℕ}

/-- The sorted layer positions partition the flattened marks. -/
theorem SimsWeightChartLayout.sum_over_layers {A : Type*} [AddCommMonoid A]
    (L : SimsWeightChartLayout n k) {T : Finset ℕ}
    (hT : ∀ p, L.weight p ∈ T) (f : Fin n → A) :
    (∑ i ∈ T, ∑ j, f (L.locate i j)) = ∑ p, f p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun p _ => hT p) f]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_bij (fun j _ => L.locate i j)
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.locate_weight i j⟩
  · intro j _ l _ h
    exact (L.locate i).injective h
  · intro p hp
    obtain ⟨j, hj⟩ := L.locate_of_weight (Finset.mem_filter.mp hp).2
    exact ⟨j, Finset.mem_univ _, hj⟩
  · intro j _
    rfl

abbrev SimsRankLayout (n d c : ℕ) :=
  {L : {L : SimsWeightChartLayout n 1 // ∀ p, L.weight p ≤ c} // L.val.layerSize 1 = d}

def simsRadixProfileHeight {m d c : ℕ} (z : Composition m)
    (L : SimsRankLayout z.length d c) (i : ℕ) : ℕ :=
  ∑ j, SimsRadixComposition.decode ⟨z, rfl⟩ L.val.val i j

/-- The composition length determines the number of marks. The remaining
choices are the bounded layout, core size, defining sites, and breadths. -/
abbrev SimsOuterProfile (m d c : ℕ) :=
  Σ z : Composition m, Σ L : SimsRankLayout z.length d c,
    Σ s : Fin (d + 1), SimsCurrentSites L.val.val s.val ×
      SimsBreadthAlphabet (simsRadixProfileHeight z L) c

private theorem card_simsSigma_le {I : Type*} [Fintype I] {F : I → Type*}
    [∀ i, Finite (F i)] {M : ℕ} (hM : ∀ i, Nat.card (F i) ≤ M) :
    Nat.card ((i : I) × F i) ≤ Nat.card I * M := by
  classical
  rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := I)]
  exact (Finset.sum_le_sum fun i _ => hM i).trans_eq (by simp)

theorem sum_simsRadixProfileHeight {m d c : ℕ} (z : Composition m)
    (L : SimsRankLayout z.length d c) :
    (∑ i ∈ Finset.Icc 1 c, simsRadixProfileHeight z L i) = m := by
  change (∑ i ∈ Finset.Icc 1 c, ∑ j, z.blocksFun (L.val.val.locate i j)) = m
  rw [L.val.val.sum_over_layers
    (fun p => Finset.mem_Icc.mpr ⟨L.val.val.min_weight p, L.val.property p⟩), z.sum_blocksFun]

private theorem simsFirstThreeLayerSize_le {n d c : ℕ} (L : SimsRankLayout n d c)
    (hc : 3 ≤ c) :
    d + L.val.val.layerSize 2 + L.val.val.layerSize 3 ≤ n := by
  have hs : (∑ i ∈ Finset.Icc 1 c, L.val.val.layerSize i) = n := by
    simpa using L.val.val.sum_over_layers
      (fun p => Finset.mem_Icc.mpr ⟨L.val.val.min_weight p, L.val.property p⟩)
      (fun _ => 1 : Fin n → ℕ)
  have hsub : Finset.Icc 1 3 ⊆ Finset.Icc 1 c := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hc⟩
  have h := (Finset.sum_le_sum_of_subset hsub (f := L.val.val.layerSize)).trans_eq hs
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
  simpa [L.property, Nat.add_assoc] using h

private theorem card_simsOuterProfile_of_radices_le {m d c : ℕ}
    (z : Composition m) (hm : 0 < m) (hc : 3 ≤ c) :
    Nat.card (Σ L : SimsRankLayout z.length d c, Σ s : Fin (d + 1),
      SimsCurrentSites L.val.val s.val × SimsBreadthAlphabet (simsRadixProfileHeight z L) c) ≤
      2 ^ (m + c) * ((d + 1) * (m ^ (d + 2 * (m - d)) * 2 ^ m)) := by
  classical
  let : Fintype (SimsRankLayout z.length d c) := Fintype.ofFinite _
  apply (card_simsSigma_le _).trans
  · apply Nat.mul_le_mul_right
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      ((card_simsWeightChartLayouts_le c).trans
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right z.length_le c)))
  · intro L
    refine (card_simsSigma_le (M := m ^ (d + 2 * (m - d)) * 2 ^ m) (fun s => ?_)).trans_eq ?_
    · rw [Nat.card_prod]
      apply Nat.mul_le_mul
      · have hs := simsFirstThreeLayerSize_le L hc
        have hlen := z.length_le
        have hpos := s.isLt
        refine (card_simsCurrentSites_le_pow hlen).trans (Nat.pow_le_pow_right hm ?_)
        omega
      · exact (card_simsBreadthAlphabet_le _ _).trans_eq
          (congrArg (fun e => 2 ^ e) (sum_simsRadixProfileHeight z L))
    · rw [Nat.card_fin]

/-- The outer profile costs one radix composition, one bounded layout, the
defining sites, and at most one bit per unit of height for the breadths. -/
theorem card_simsOuterProfile_le {m d c : ℕ} (hm : 0 < m) (hc : 3 ≤ c) :
    Nat.card (SimsOuterProfile m d c) ≤
      2 ^ (m - 1) * (2 ^ (m + c) * ((d + 1) * (m ^ (d + 2 * (m - d)) * 2 ^ m))) := by
  classical
  refine (card_simsSigma_le (fun z => card_simsOuterProfile_of_radices_le z hm hc)).trans_eq ?_
  rw [Nat.card_eq_fintype_card (α := Composition m), composition_card]

end Erdos1160.Higman
