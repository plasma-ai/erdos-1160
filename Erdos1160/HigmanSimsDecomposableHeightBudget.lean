module

public import Erdos1160.HigmanSimsDecomposableUnion
import Erdos1160.HigmanSimsPositiveExcessCost
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The decomposable Sims bracket bound by total higher-layer height
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} (P : SimsOuterProfile m d c)

private theorem height_above_cutoff {t : ℕ} (ht : c < t) : P.height t = 0 := by
  let : IsEmpty (Fin (P.layout.layerSize t)) := ⟨fun j => by
    have h := P.2.1.val.property (P.layout.locate t j)
    rw [P.layout.locate_weight] at h
    omega⟩
  exact Finset.sum_of_isEmpty _

private theorem shifted_height_le (t l : ℕ) :
    (∑ j ∈ Finset.range l, P.height (t + j)) ≤ ∑ i ∈ Finset.Icc t c, P.height i := by
  classical
  let S := (Finset.range l).filter fun j => t + j ≤ c
  calc
    _ = ∑ j ∈ S, P.height (t + j) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hn
      exact height_above_cutoff P (by simpa [S, hj] using hn)
    _ = ∑ i ∈ S.image (fun j => t + j), P.height i := by
      symm
      apply Finset.sum_image
      intro a _ b _ hab
      exact Nat.add_left_cancel hab
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      rintro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp hj).2⟩

private theorem height_add_shifted_le (t l : ℕ) :
    P.height t + (∑ j ∈ Finset.range l, P.height (t + (j + 1))) ≤
      ∑ i ∈ Finset.Icc t c, P.height i := by
  have h := shifted_height_le P t (l + 1)
  rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm] at h
  exact h

/-- Binary first and second layers leave exactly the displayed higher height,
including when the cutoff is below either of those layers. -/
theorem SimsOuterProfile.sum_height_ge_three (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    (∑ i ∈ Finset.Icc 3 c, P.height i) = m - d - P.layout.layerSize 2 := by
  have hlow (i : ℕ) (hi : ∀ j, P.radixExponent i j = 1) :
      P.height i = P.layout.layerSize i := by
    change (∑ j, P.radixExponent i j) = _
    simp [hi]
  have hsum := sum_simsRadixProfileHeight P.1 P.2.1
  change (∑ i ∈ Finset.Icc 1 c, P.height i) = m at hsum
  have split (i : ℕ) : (∑ j ∈ Finset.Icc i c, P.height j) =
      P.height i + ∑ j ∈ Finset.Icc (i + 1) c, P.height j := by
    by_cases hi : i ≤ c
    · rw [← Finset.insert_Icc_add_one_left_eq_Icc hi, Finset.sum_insert (by simp)]
    · rw [Finset.Icc_eq_empty_of_lt (by omega : c < i), Finset.Icc_eq_empty_of_lt (by omega : c < i + 1),
        Finset.sum_empty, height_above_cutoff P (by omega), Nat.zero_add]
  rw [split 1, split 2, hlow 1 h₁, hlow 2 h₂, P.2.1.property] at hsum
  change d + (P.layout.layerSize 2 + (∑ i ∈ Finset.Icc 3 c, P.height i)) = m at hsum
  omega

/-- Twice the strict upper triangle of higher-layer products fits in the square
of their total height. -/
theorem simsHigherHeightPairs_le_half (h : ℕ → ℕ) (c : ℕ) :
    (∑ i ∈ Finset.Icc 3 c, h i * ∑ j ∈ Finset.Ioc i c, h j) ≤
      (∑ i ∈ Finset.Icc 3 c, h i) ^ 2 / 2 := by
  classical
  let I := Finset.Icc 3 c
  let f (i j : ℕ) := if i < j then h i * h j else 0
  have he : (∑ i ∈ I, h i * ∑ j ∈ Finset.Ioc i c, h j) = ∑ i ∈ I, ∑ j ∈ I, f i j := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi₃ := (Finset.mem_Icc.mp hi).1
    have hf : I.filter (fun j => i < j) = Finset.Ioc i c := by
      ext j
      simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [Finset.mul_sum, ← hf, Finset.sum_filter]
  have hswap : (∑ i ∈ I, ∑ j ∈ I, f i j) = ∑ i ∈ I, ∑ j ∈ I, f j i := Finset.sum_comm
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  change (∑ i ∈ I, h i * ∑ j ∈ Finset.Ioc i c, h j) * 2 ≤ (∑ i ∈ I, h i) ^ 2
  rw [he, Nat.mul_two]
  conv_lhs => lhs; rw [hswap]
  rw [← Finset.sum_add_distrib, pow_two, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [f, hij, Nat.not_lt.mpr hij.le]
  · simp [f]
  · simp [f, hji, Nat.not_lt.mpr hji.le, Nat.mul_comm]

variable {P} {G : Type*} [Group G] [Finite G] (W : P.Witness G)

/-- Reindexing all leading and positive-excess rows bounds the higher charge by
the strict upper triangle of the layer heights. -/
theorem SimsOuterProfile.Witness.decomposableBracketExponent_le_heightPairs (q : ℕ)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let r := P.layout.layerSize 2
    let H := m - d - r
    let s := P.coreSize
    let D := d.choose 2
    W.decomposableBracketExponent q ≤ (r - q) * D + r ^ 2 + 2 * d * q +
      H * (D - r) + s * r * H + s * ∑ i ∈ Finset.Icc 3 c, P.height i * ∑ j ∈ Finset.Ioc i c, P.height j := by
  classical
  intro r H s D
  let I := Finset.Icc 3 c
  let J := Finset.range (c - 2)
  let F := Nat.card P.sites.Mixed
  let w := fun p : SimsCurrentSites.Higher P.layout => P.layout.weight p.val
  have hH : (∑ i ∈ I, P.height i) = H := P.sum_height_ge_three h₁ h₂
  have hF : F ≤ s * r := by
    rw [show F = _ from P.sites.card_mixed]
    refine (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans ?_)
    rw [Fintype.card_fin, Nat.mul_comm]
  have hfirst : (∑ j ∈ J, P.height (2 + (j + 1))) ≤ H := by
    simpa only [show ∀ j : ℕ, 2 + (j + 1) = 3 + j by omega] using (shifted_height_le P 3 (c - 2)).trans_eq hH
  have hmixed : P.height 3 + (∑ j ∈ J, P.height (3 + (j + 1))) ≤ H :=
    (height_add_shifted_le P 3 (c - 2)).trans_eq hH
  have hrow (i : ℕ) : P.height (i + 1) + (∑ j ∈ J, P.height (i + 1 + (j + 1))) ≤
      ∑ t ∈ Finset.Ioc i c, P.height t := by
    simpa only [Finset.Icc_add_one_left_eq_Ioc] using height_add_shifted_le P (i + 1) (c - 2)
  have hhigher :
      (∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1) * s) +
        (∑ j ∈ J, ∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1 + (j + 1)) * s) ≤
        s * ∑ i ∈ I, P.height i * ∑ t ∈ Finset.Ioc i c, P.height t := by
    rw [Finset.sum_comm (s := J), ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ p : SimsCurrentSites.Higher P.layout, (∑ t ∈ Finset.Ioc (w p) c, P.height t) * s := by
        apply Finset.sum_le_sum
        intro p _
        rw [← Finset.sum_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (hrow (w p))
      _ = ∑ i ∈ I, P.layout.layerSize i * ((∑ t ∈ Finset.Ioc i c, P.height t) * s) :=
        SimsCurrentSites.sum_higher_by_weight c P.2.1.val.property (fun i => (∑ t ∈ Finset.Ioc i c, P.height t) * s)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hsize : P.layout.layerSize i ≤ P.height i := calc
          _ = ∑ _j : Fin (P.layout.layerSize i), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun j _ => P.1.one_le_blocksFun (P.layout.locate i j)
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_le_mul_right ((∑ t ∈ Finset.Ioc i c, P.height t) * s) hsize
  have hx (j : ℕ) : P.sites.positiveExcessCost W.chart.actual (j + 1) ≤
      P.height (2 + (j + 1)) * (D - r) + (P.height (3 + (j + 1)) * F +
        ∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1 + (j + 1)) * s) := by
    have he := P.sites.positiveExcessCost_add_credit W.chart.actual (j + 1)
    dsimp only at he
    rw [W.radix, P.2.1.property, ← P.sites.card_mixed] at he
    exact (Nat.le_add_right _ _).trans_eq he
  have hxsum := Finset.sum_le_sum (s := J) (fun j _ => hx j)
  simp only [Finset.sum_add_distrib] at hxsum
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hxsum
  have hlead : P.sites.leadingTailCost P.radixExponent =
      P.height 3 * F + ∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1) * s := by
    dsimp only [F]
    rw [P.sites.card_mixed]
    rfl
  have hA := Nat.mul_le_mul_right (D - r) hfirst
  have hB := Nat.mul_le_mul hmixed hF
  rw [Nat.add_mul, Nat.mul_comm H] at hB
  unfold decomposableBracketExponent
  dsimp only
  rw [P.2.1.property, hlead]
  change r ^ 2 + 2 * d * q + (r - q) * D + _ ≤ _
  dsimp only [I, J] at hhigher hxsum hA hB
  omega

/-- The higher pairs cost at most the core size times half the square of the
total higher height. The first-table parameter can be set to the core size
minus two. -/
theorem SimsOuterProfile.Witness.decomposableBracketExponent_le_height (q : ℕ)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let r := P.layout.layerSize 2
    let H := m - d - r
    let s := P.coreSize
    let D := d.choose 2
    W.decomposableBracketExponent q ≤ (r - q) * D + r ^ 2 + 2 * d * q +
      H * (D - r) + s * r * H + s * (H ^ 2 / 2) := by
  intro r H s D
  apply (W.decomposableBracketExponent_le_heightPairs q h₁ h₂).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  dsimp only [H, r]
  rw [← P.sum_height_ge_three h₁ h₂]
  exact simsHigherHeightPairs_le_half P.height c

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.decomposableBracketExponent_le_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.decomposableBracketExponent_le_height
