module

public import Erdos1160.CharacterDegreeEdges
import Mathlib.Data.Nat.Factors

import Mathlib.Tactic

/-!
# Character-degree arithmetic for order 5472

Each of the six columns has three signed nontrivial degrees summing to
minus one. Each row has a single sign. The residues modulo nineteen force
two positive entries of degree four in every column, while each of these
rows occurs in exactly five columns.
-/

@[expose] public section

open Finset

namespace Erdos1160

private def signedDegrees5472 : Finset ℤ := {4, 16, 32, 48, -3, -6, -9, -12, -18, -72}

private theorem signed_degree5472 (d : Fin 74) (k : Fin 7) (hd : 2 ≤ d.val)
    (hdvd : d.val ∣ 5472) (hk : 0 < k.val) :
    ((19 : ℤ) ∣ d.val + 3 * (k.val : ℤ) → (d.val : ℤ) ∈ signedDegrees5472) ∧
    ((19 : ℤ) ∣ d.val - 3 * (k.val : ℤ) → -(d.val : ℤ) ∈ signedDegrees5472) := by
  revert d k
  decide +kernel

/-- No integer restriction table with the order-5472 degrees has the
norms, distances, and residues for six length-three fusion orbits. -/
theorem false_of_order5472_signed_rows {X : Type*} [Fintype X]
    (d : X → ℕ) (hd : ∀ x, 2 ≤ d x ∧ d x ≤ 73 ∧ d x ∣ 5472)
    (w : Fin 6 → X → ℤ) (hnorm : ∀ i, ∑ x, w i x ^ 2 = 3)
    (hdist : ∀ i j, ∑ x, (w i x - w j x) ^ 2 ≤ 2)
    (hweight : ∀ i, ∑ x, (d x : ℤ) * w i x = -1)
    (hcong : ∀ x, (19 : ℤ) ∣ (d x : ℤ) + 3 * ∑ i, w i x) : False := by
  classical
  let A (i : Fin 6) := univ.filter fun x => w i x ≠ 0
  let K (x : X) := univ.filter fun i => w i x ≠ 0
  let v (i : Fin 6) (x : X) := (d x : ℤ) * w i x
  let hit (i : Fin 6) (x : X) : ℕ := if v i x = 4 then 1 else 0
  have hval (i) (x) : w i x = -1 ∨ w i x = 0 ∨ w i x = 1 := by
    have hh := (single_le_sum (fun j _ => sq_nonneg (w i j)) (mem_univ x)).trans_eq (hnorm i)
    have hlo : -1 ≤ w i x := by
      by_contra! h
      have he : w i x ≤ -2 := by omega
      nlinarith [sq_nonneg (w i x + 2)]
    have hhi : w i x ≤ 1 := by
      by_contra! h
      have he : 2 ≤ w i x := by omega
      nlinarith [sq_nonneg (w i x - 2)]
    omega
  have hsame (i j x) (hi : w i x ≠ 0) (hj : w j x ≠ 0) : w i x = w j x := by
    have hh := (single_le_sum (fun z _ => sq_nonneg (w i z - w j z)) (mem_univ x)).trans (hdist i j)
    rcases hval i x with a | a | a <;> rcases hval j x with b | b | b <;> simp_all
  have hsize (x) : (K x).card ≤ 6 := (card_le_card (filter_subset _ _)).trans_eq (by simp)
  have hsum (i x) (hi : w i x ≠ 0) : ∑ j, w j x = (K x).card * w i x := by
    calc
      _ = ∑ j ∈ K x, w j x := (sum_subset (filter_subset _ _) (by
        intro j _ hj; simpa [K] using hj)).symm
      _ = ∑ _j ∈ K x, w i x := sum_congr rfl fun j hj => (hsame i j x hi ((mem_filter.mp hj).2)).symm
      _ = _ := by simp
  have hspec (i x) (hi : w i x ≠ 0) : v i x ∈ signedDegrees5472 := by
    have hk : 0 < (K x).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hh := hcong x
    rw [hsum i x hi] at hh
    have hc := signed_degree5472 ⟨d x, by have := (hd x).2.1; omega⟩
      ⟨(K x).card, by have := hsize x; omega⟩ (hd x).1 (hd x).2.2 hk
    rcases hval i x with h | h | h
    · simpa [v, h] using hc.2 (by simpa [h, sub_eq_add_neg] using hh)
    · contradiction
    · simpa [v, h] using hc.1 (by simpa [h] using hh)
  have hcount (i) : (A i).card = 3 := by
    have h1 : ((A i).card : ℤ) = ∑ x, w i x ^ 2 := by
      calc
        _ = ∑ x, (if w i x ≠ 0 then (1 : ℤ) else 0) := by rw [← sum_filter]; simp [A]
        _ = _ := sum_congr rfl fun x _ => by rcases hval i x with h | h | h <;> simp [h]
    exact_mod_cast h1.trans (hnorm i)
  have hcode : ∀ a ∈ signedDegrees5472, ∀ b ∈ signedDegrees5472, ∀ c ∈ signedDegrees5472,
      a + b + c = -1 →
        (if a = 4 then 1 else 0) + (if b = 4 then 1 else 0) + (if c = 4 then 1 else 0) = (2 : ℕ) := by
    decide +kernel
  have hcol (i) : ∑ x, hit i x = 2 := by
    obtain ⟨x, y, z, hxy, hxz, hyz, hA⟩ := card_eq_three.mp (hcount i)
    have hx : x ∈ A i := hA.symm ▸ by simp
    have hy : y ∈ A i := hA.symm ▸ by simp
    have hz : z ∈ A i := hA.symm ▸ by simp
    have h1 : ∑ x ∈ A i, v i x = -1 := by
      exact (sum_subset (filter_subset _ _) (by
        intro j _ hj
        have hh : w i j = 0 := by simpa [A] using hj
        simp [v, hh])).trans (hweight i)
    have h2 : ∑ x, hit i x = ∑ x ∈ A i, hit i x := (sum_subset (filter_subset _ _) (by
      intro j _ hj
      have hh : w i j = 0 := by simpa [A] using hj
      simp [hit, v, hh])).symm
    rw [h2, hA]
    rw [hA] at h1
    simp only [sum_insert (show x ∉ ({y, z} : Finset X) by simp [hxy, hxz]), sum_pair hyz] at h1 ⊢
    exact (Nat.add_assoc ..) ▸ hcode _ (hspec i x (mem_filter.mp hx).2) _ (hspec i y (mem_filter.mp hy).2)
      _ (hspec i z (mem_filter.mp hz).2) (by dsimp only [v] at h1 ⊢; omega)
  have hrow (x) : 5 ∣ ∑ i, hit i x := by
    by_cases hex : ∃ i, v i x = 4
    · obtain ⟨i, he⟩ := hex
      have hw : w i x = 1 := by
        have hmin := (hd x).1
        rcases hval i x with h | h | h <;> simp_all [v]; omega
      have hd4 : d x = 4 := by
        simp [v, hw] at he
        omega
      have hn0 : w i x ≠ 0 := by omega
      have hmod := hcong x
      rw [hsum i x hn0, hw, mul_one, hd4] at hmod
      have hk := hsize x
      have hk5 : (K x).card = 5 := by omega
      have hh : ∀ j, hit j x = if w j x ≠ 0 then 1 else 0 := by
        intro j
        by_cases hj : w j x = 0
        · simp [hit, v, hj]
        · have h1 := (hsame i j x hn0 hj).symm.trans hw
          simp [hit, v, hd4, h1]
      simp_rw [hh]
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      change 5 ∣ (K x).card
      rw [hk5]
    · have hh : ∀ i, hit i x = 0 := fun i => by simp [hit, not_exists.mp hex i]
      simp [hh]
  have ht : 5 ∣ ∑ i : Fin 6, ∑ x, hit i x := by
    rw [sum_comm]
    exact dvd_sum fun x _ => hrow x
  simp_rw [hcol] at ht
  simp at ht

end Erdos1160
