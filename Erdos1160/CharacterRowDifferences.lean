module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic

import Mathlib.Tactic

/-!
# Integral character rows with constant pairwise inner product

Differences of distinct rows have squared norm two and degree-weighted sum
zero. They are differences of two unit vectors. Relative to one fixed row
all nonzero differences have a common positive or common negative position.
-/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

private theorem signed_pair {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℕ) (hd : ∀ x, 0 < d x) (u : α → ℤ)
    (hnorm : ∑ x, u x ^ 2 = 2) (hweight : ∑ x, (d x : ℤ) * u x = 0) :
    ∃ a b, a ≠ b ∧
      ∀ x, u x = (if a = x then 1 else 0) - (if b = x then 1 else 0) := by
  classical
  have hval (x : α) : u x = -1 ∨ u x = 0 ∨ u x = 1 := by
    have hx : u x ^ 2 ≤ 2 :=
      (single_le_sum (fun i _ => sq_nonneg (u i)) (mem_univ x)).trans_eq hnorm
    have hlo : -1 ≤ u x := by
      by_contra! h
      have : u x ≤ -2 := by omega
      nlinarith [sq_nonneg (u x + 2)]
    have hhi : u x ≤ 1 := by
      by_contra! h
      have : 2 ≤ u x := by omega
      nlinarith [sq_nonneg (u x - 2)]
    omega
  let S := univ.filter fun x => u x ≠ 0
  have hcard : S.card = 2 := by
    have h : (S.card : ℤ) = 2 := calc
      _ = ∑ x, (if u x ≠ 0 then (1 : ℤ) else 0) := by rw [← Finset.sum_filter]; simp [S]
      _ = ∑ x, u x ^ 2 := by
        refine sum_congr rfl fun x _ => ?_
        rcases hval x with hx | hx | hx <;> simp [hx]
      _ = 2 := hnorm
    exact_mod_cast h
  obtain ⟨a, b, hab, hS⟩ := card_eq_two.mp hcard
  have hmem (x : α) : u x ≠ 0 ↔ x = a ∨ x = b := by
    have h : x ∈ S ↔ x = a ∨ x = b := by rw [hS]; simp
    simpa [S] using h
  have habsum : (d a : ℤ) * u a + (d b : ℤ) * u b = 0 := by
    have h := sum_subset (s₁ := S) (s₂ := univ) (f := fun x => (d x : ℤ) * u x)
      (subset_univ S) (fun x _ hx => by
        have hu : u x = 0 := by simpa [S] using hx
        simp [hu])
    rw [hS, sum_pair hab] at h
    exact h.trans hweight
  have ha := hval a
  have hb := hval b
  have ha0 := (hmem a).mpr (Or.inl rfl)
  have hb0 := (hmem b).mpr (Or.inr rfl)
  have hda := hd a
  have hdb := hd b
  have hpair : (u a = 1 ∧ u b = -1 ∧ d b = d a) ∨
      (u b = 1 ∧ u a = -1 ∧ d a = d b) := by
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      simp [ha, hb] at habsum ⊢ <;> omega
  rcases hpair with ⟨ha, hb, _⟩ | ⟨hb, ha, he⟩
  · refine ⟨a, b, hab, fun x => ?_⟩
    by_cases hxa : x = a
    · subst x; simp [ha, hab.symm]
    by_cases hxb : x = b
    · subst x; simp [hb, hab]
    have hx : u x = 0 := by simpa [hxa, hxb] using not_congr (hmem x)
    simp [hx, Ne.symm hxa, Ne.symm hxb]
  · refine ⟨b, a, hab.symm, fun x => ?_⟩
    by_cases hxa : x = a
    · subst x; simp [ha, hab.symm]
    by_cases hxb : x = b
    · subst x; simp [hb, hab]
    have hx : u x = 0 := by simpa [hxa, hxb] using not_congr (hmem x)
    simp [hx, Ne.symm hxa, Ne.symm hxb]

variable {α ι : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private theorem common_coordinate (a b : ι → α)
    (h : ∀ i j, a i = a j ∨ b i = b j) :
    (∀ i j, a i = a j) ∨ (∀ i j, b i = b j) := by
  by_cases ha : ∀ i j, a i = a j
  · exact Or.inl ha
  push Not at ha
  obtain ⟨u, v, huv⟩ := ha
  have h₀ := (h u v).resolve_left huv
  have hb (i : ι) : b i = b u := by
    rcases h i u with hui | hui
    · exact ((h i v).resolve_left (fun hi => huv (hui.symm.trans hi))).trans h₀.symm
    exact hui
  exact Or.inr fun i j => (hb i).trans (hb j).symm

/-- A family of nonzero differences has a common signed coordinate. -/
theorem signed_family [Nonempty α] (d : α → ℕ) (hd : ∀ x, 0 < d x) (u : ι → α → ℤ)
    (hnorm : ∀ i, ∑ x, u i x ^ 2 = 2)
    (hweight : ∀ i, ∑ x, (d x : ℤ) * u i x = 0)
    (hdot : ∀ i j, 0 < ∑ x, u i x * u j x) :
    ∃ x : α, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ i, ∃ y, x ≠ y ∧ ∀ z,
        u i z = s * ((if x = z then 1 else 0) - (if y = z then 1 else 0)) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨Classical.arbitrary α, 1, Or.inl rfl, fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨i₀⟩ := h
    choose a b hab hu using fun i => signed_pair d hd (u i) (hnorm i) (hweight i)
    have hor (i j : ι) : a i = a j ∨ b i = b j := by
      by_contra! hf
      apply (not_lt_of_ge _ (hdot i j))
      refine sum_nonpos fun z _ => ?_
      rw [hu, hu]
      split_ifs <;> norm_num <;> grind
    rcases common_coordinate a b hor with ha | hb
    · refine ⟨a i₀, 1, Or.inl rfl, fun i => ⟨b i, ha i₀ i ▸ hab i, fun z => ?_⟩⟩
      rw [hu, ha i₀ i, one_mul]
    · refine ⟨b i₀, -1, Or.inr rfl, fun i => ⟨a i, hb i₀ i ▸ (hab i).symm, fun z => ?_⟩⟩
      rw [hu, hb i₀ i]
      ring

end Erdos1160.CharacterRows
