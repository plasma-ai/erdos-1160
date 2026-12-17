module

public import Erdos1160.CharacterRowDifferences

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Exceptional characters in rows of constant pairwise inner product

A common vector and one signed coordinate suffice to describe every row.
The exceptional coordinates have a common degree and a common entry in
the base vector.
-/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [DecidableEq α] [Nonempty α] in
private theorem base_differences (b : ι → α → ℤ) (i₀ : ι) (t : ℕ)
    (hnorm : ∀ i, ∑ z, b i z ^ 2 = (t : ℤ) + 1)
    (hpair : ∀ i j, b i ≠ b j → ∑ z, b i z * b j z = (t : ℤ)) :
    (∀ i, b i ≠ b i₀ → ∑ z, (b i z - b i₀ z) ^ 2 = 2) ∧
    (∀ i j, b i ≠ b i₀ → b j ≠ b i₀ →
      0 < ∑ z, (b i z - b i₀ z) * (b j z - b i₀ z)) := by
  have hdiff (i j : ι) (h : b i ≠ b j) : ∑ z, (b i z - b j z) ^ 2 = 2 := by
    simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, hnorm, hpair i j h]
    ring
  refine ⟨fun i => hdiff i i₀, fun i j hi hj => ?_⟩
  by_cases he : b i = b j
  · rw [he]
    simp_rw [← sq, hdiff j i₀ hj]
    decide
  simp_rw [sub_mul, mul_sub, ← sq, sum_sub_distrib, hpair i j he, hpair i i₀ hi,
    hpair i₀ j (Ne.symm hj), hnorm]
  omega

private theorem row_shape (d : α → ℕ) (hd : ∀ z, 0 < d z)
    (b : ι → α → ℤ) (i₀ : ι) (t : ℕ)
    (hnorm : ∀ i, ∑ z, b i z ^ 2 = (t : ℤ) + 1)
    (hpair : ∀ i j, b i ≠ b j → ∑ z, b i z * b j z = (t : ℤ))
    (hweight : ∀ i, ∑ z, (d z : ℤ) * b i z = 0)
    (e : α) (he : ∀ i, b i e = 1) :
    ∃ (v : α → ℤ) (s : ℤ) (y : ι → α), (s = 1 ∨ s = -1) ∧ v e = 1 ∧
      (∀ i, y i ≠ e) ∧ ∀ i z, b i z = v z + if y i = z then s else 0 := by
  classical
  by_cases h : ∀ i, b i = b i₀
  · have hx : ∃ x, x ≠ e := by
      by_contra! h'
      have hw := hweight i₀
      rw [sum_eq_single_of_mem e (mem_univ _) (fun x _ hx => False.elim (hx (h' x))),
        he, mul_one] at hw
      have := hd e
      omega
    obtain ⟨x, hx⟩ := hx
    exact ⟨fun z => b i₀ z - if x = z then 1 else 0, 1, fun _ => x, Or.inl rfl,
      by simp [hx, he], fun _ => hx, fun i z => by rw [h i, sub_add_cancel]⟩
  push Not at h
  obtain ⟨j, hj⟩ := h
  let I := {i : ι // b i ≠ b i₀}
  let u (i : I) (z : α) := b i.val z - b i₀ z
  obtain ⟨hn, hc⟩ := base_differences b i₀ t hnorm hpair
  have hw (i : I) : ∑ z, (d z : ℤ) * u i z = 0 := by
    simp only [u, mul_sub, sum_sub_distrib, hweight, sub_self]
  obtain ⟨x, s, hs, hu⟩ := signed_family d hd u (fun i => hn _ i.property) hw
    (fun i l => hc _ _ i.property l.property)
  choose f hxf hf using hu
  have hx : x ≠ e := by
    intro heq
    have hh := hf ⟨j, hj⟩ e
    simp only [u, he, sub_self, heq, ite_true, ite_eq_right
      (show f ⟨j, hj⟩ ≠ e from heq ▸ (hxf ⟨j, hj⟩).symm)] at hh
    omega
  let y (i : ι) := if h : b i ≠ b i₀ then f ⟨i, h⟩ else x
  refine ⟨fun z => b i₀ z + if x = z then s else 0, -s, y, by omega,
    by simp [he, hx], ?_, ?_⟩
  · intro i
    unfold y
    split
    · next h =>
      intro h'
      have hh := hf ⟨i, h⟩ e
      simp [u, he, hx, h'] at hh
      omega
    · exact hx
  · intro i z
    unfold y
    split
    · next h =>
      dsimp only
      have hh := hf ⟨i, h⟩ z
      unfold u at hh
      simp only [mul_sub, mul_ite, mul_one, mul_zero] at hh
      split_ifs at * <;> omega
    · next h =>
      dsimp only
      rw [not_not.mp h]
      split_ifs <;> omega

/-- Exceptional entries have a common value before the signed unit is
added. Their degrees also coincide. -/
theorem exceptional_coordinates (d : α → ℕ) (hd : ∀ z, 0 < d z)
    (b : ι → α → ℤ) (i₀ : ι) (t : ℕ)
    (hnorm : ∀ i, ∑ z, b i z ^ 2 = (t : ℤ) + 1)
    (hpair : ∀ i j, b i ≠ b j → ∑ z, b i z * b j z = (t : ℤ))
    (hweight : ∀ i, ∑ z, (d z : ℤ) * b i z = 0)
    (e : α) (he : ∀ i, b i e = 1) :
    ∃ (v : α → ℤ) (s : ℤ) (y : ι → α), (s = 1 ∨ s = -1) ∧ v e = 1 ∧
      (∀ i, y i ≠ e) ∧ (∀ i z, b i z = v z + if y i = z then s else 0) ∧
      (∀ i j, y i = y j ↔ b i = b j) ∧ (∀ i, d (y i) = d (y i₀)) ∧
      (∀ i, v (y i) = v (y i₀)) ∧
      (∑ z, v z ^ 2) + 2 * s * v (y i₀) = t ∧
      (∑ z, (d z : ℤ) * v z) + (d (y i₀) : ℤ) * s = 0 := by
  obtain ⟨v, s, y, hs, hve, hy, hb⟩ := row_shape d hd b i₀ t hnorm hpair hweight e he
  have hdeg (i : ι) : (∑ z, (d z : ℤ) * v z) + (d (y i) : ℤ) * s = 0 := by
    simpa only [hb, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq, mem_univ,
      ite_true] using hweight i
  have hsquare (i : ι) : (∑ z, v z ^ 2) + 2 * s * v (y i) = t := by
    have hn := hnorm i
    have hsum (z : α) : b i z ^ 2 = v z ^ 2 + if y i = z then 2 * s * v z + 1 else 0 := by
      rw [hb]
      split
      · rcases hs with rfl | rfl <;> ring
      · ring
    simp only [hsum, sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at hn
    omega
  refine ⟨v, s, y, hs, hve, hy, hb, ?_, ?_, ?_, hsquare i₀, hdeg i₀⟩
  · intro i j
    constructor
    · intro h
      funext z
      rw [hb, hb, h]
    · intro h
      by_contra hne
      have hh := congrFun h (y i)
      simp [hb, Ne.symm hne] at hh
      omega
  · intro i
    have h := hdeg i
    have h₀ := hdeg i₀
    rcases hs with rfl | rfl <;> simp only [mul_one, mul_neg_one] at h h₀ <;> omega
  · intro i
    have h := hsquare i
    have h₀ := hsquare i₀
    rcases hs with rfl | rfl <;> norm_num at h h₀ <;> omega

end Erdos1160.CharacterRows
