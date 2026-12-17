module

public import Erdos1160.OddPlaneProjection

/-! # Inner products of multiplicity differences -/

@[expose] public section

open Finset
open scoped IsMulCommutative Classical

namespace Erdos1160.OddPlane

variable {A G : Type} [Group A] [Fintype A] [IsMulCommutative A] [Group G] [Fintype G]

omit [IsMulCommutative A] in
set_option maxHeartbeats 1800000 in
private theorem gram (hA : Nat.card A = 25) (i j k : Irr A)
    (hi : i ≠ Irr.one) (hj : j ≠ Irr.one) (hk : k ≠ Irr.one)
    (hik : i ≠ k) (he : ∀ x, k x = starRingEnd ℂ (i x)) :
    ∑ x : A, (2 - starRingEnd ℂ (i x) - i x) * (1 - j x) =
      25 * (2 + if j = i ∨ j = k then 1 else 0) := by
  have hsum (l : Irr A) (hl : l ≠ Irr.one) : ∑ x, l x = 0 := by
    simpa [hl] using orthogonal hA l Irr.one
  have hstar (x : A) : starRingEnd ℂ (k x) = i x := by rw [he]; simp
  have h1 : ∑ x, j x * k x = if j = i then (25 : ℂ) else 0 := by
    simp_rw [he]
    exact orthogonal hA j i
  have h2 : ∑ x, j x * i x = if j = k then (25 : ℂ) else 0 := by
    simpa only [hstar] using orthogonal hA j k
  have h (x : A) : (2 - starRingEnd ℂ (i x) - i x) * (1 - j x) =
      2 - k x - i x - 2 * j x + j x * k x + j x * i x := by
    rw [he]
    ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2,
    hsum i hi, hsum k hk, hsum j hj, sum_const, card_univ, ← Nat.card_eq_fintype_card, hA]
  by_cases hji : j = i
  · subst j
    norm_num [hik]
  · by_cases hjk : j = k <;> norm_num [hji, hjk, hik.symm]

set_option maxHeartbeats 1800000 in
theorem rows (hA : Nat.card A = 25) (f : A →* G) (hf : Fusion f)
    (m : Irr G → Irr A → ℕ)
    (hm : ∀ χ i, 25 * (m χ i : ℂ) = ∑ x : A, χ (f x) * starRingEnd ℂ (i x))
    (i : Irr A) (hi : i ≠ Irr.one) :
    let b (j : Irr A) (χ : Irr G) := (m χ Irr.one : ℤ) - m χ j
    b i Irr.one = 1 ∧ (∑ χ, (χ.degreeNat : ℤ) * b i χ) = 0 ∧
      ∀ j k : Irr A, j ≠ Irr.one → k ≠ Irr.one → i ≠ k →
        (∀ x, k x = starRingEnd ℂ (i x)) →
          ∑ χ, b i χ * b j χ = 2 + if j = i ∨ j = k then 1 else 0 := by
  let b (j : Irr A) (χ : Irr G) := (m χ Irr.one : ℤ) - m χ j
  change b i Irr.one = 1 ∧ _
  refine ⟨?_, ?_, ?_⟩
  · have hv (j : Irr A) : 25 * (m Irr.one j : ℂ) = if Irr.one = j then (25 : ℂ) else 0 := by
      rw [hm]
      simpa only [Irr.one_apply] using orthogonal hA Irr.one j
    have h0 := hv Irr.one
    have h1 := hv i
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right hi.symm] at h1
    have h : (m Irr.one Irr.one : ℂ) - (m Irr.one i : ℂ) = 1 := by
      linear_combination h0 / 25 - h1 / 25
    unfold b
    exact_mod_cast h
  · have h := projection hA f hf m hm i 1
    simp only [map_one, Irr.degreeNat_spec, map_natCast, value_one hA,
      show (2 : ℂ) - 1 - 1 = 0 by norm_num] at h
    simp_rw [mul_comm (↑(Irr.degreeNat _) : ℤ)]
    exact_mod_cast h
  · intro j k hj hk hik he
    have conj (χ : Irr G) :
        25 * (b j χ : ℂ) = ∑ x, starRingEnd ℂ (χ (f x)) * (1 - j x) := by
      have h := congrArg (starRingEnd ℂ) (difference_expansion f m hm j χ)
      have h25 : starRingEnd ℂ (25 : ℂ) = 25 := map_natCast (starRingEnd ℂ) 25
      rw [map_mul, h25] at h
      simpa [b, map_sum] using h
    have dot : ∑ χ, (b i χ : ℂ) * (b j χ : ℂ) = 2 + if j = i ∨ j = k then 1 else 0 := by
      apply mul_left_cancel₀ (by norm_num : (25 : ℂ) ≠ 0)
      rw [mul_sum, ← gram hA i j k hi hj hk hik he]
      have hp (x : A) : ∑ χ, (b i χ : ℂ) * starRingEnd ℂ (χ (f x)) =
          2 - starRingEnd ℂ (i x) - i x := projection hA f hf m hm i x
      simp_rw [mul_left_comm (25 : ℂ) (↑(b i _) : ℂ), conj, mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul, hp]
    change ∑ χ, b i χ * b j χ = _
    split_ifs with h <;> simp only [h, ↓reduceIte] at dot <;> exact_mod_cast dot

end Erdos1160.OddPlane
