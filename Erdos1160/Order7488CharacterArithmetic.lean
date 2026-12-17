module

public import Erdos1160.CharacterDegreeEdges
import Mathlib.Data.Nat.Factors

import Mathlib.Tactic

/-!
# Character-degree arithmetic for order 7488

Each of the three columns has four signed nontrivial degrees summing to
minus one. The residues modulo thirteen exclude every such quadruple.
-/

@[expose] public section

open Finset

namespace Erdos1160

private def signedDegrees7488 : Finset ℤ := {-64, -12, -8, -4, 9, 18, 48}

private theorem signed_degree7488 (d : Fin 87) (k : Fin 4) (hd : 2 ≤ d.val)
    (hdvd : d.val ∣ 7488) (hk : 0 < k.val) :
    ((13 : ℤ) ∣ d.val + 4 * (k.val : ℤ) → (d.val : ℤ) ∈ signedDegrees7488) ∧
    ((13 : ℤ) ∣ d.val - 4 * (k.val : ℤ) → -(d.val : ℤ) ∈ signedDegrees7488) := by
  revert d k
  decide +kernel

/-- No integer restriction table with the order-7488 degrees has the
norms, distances, and residues for three length-four fusion orbits. -/
theorem false_of_order7488_signed_rows {X : Type*} [Fintype X]
    (d : X → ℕ) (hd : ∀ x, 2 ≤ d x ∧ d x ≤ 86 ∧ d x ∣ 7488)
    (w : Fin 3 → X → ℤ) (hnorm : ∀ i, ∑ x, w i x ^ 2 = 4)
    (hdist : ∀ i j, ∑ x, (w i x - w j x) ^ 2 ≤ 2)
    (hweight : ∀ i, ∑ x, (d x : ℤ) * w i x = -1)
    (hcong : ∀ x, (13 : ℤ) ∣ (d x : ℤ) + 4 * ∑ i, w i x) : False := by
  classical
  let A (i : Fin 3) := univ.filter fun x => w i x ≠ 0
  let K (x : X) := univ.filter fun i => w i x ≠ 0
  let v (i : Fin 3) (x : X) := (d x : ℤ) * w i x
  have hval (i) (x) : w i x = -1 ∨ w i x = 0 ∨ w i x = 1 := by
    have hh := (single_le_sum (fun j _ => sq_nonneg (w i j)) (mem_univ x)).trans_eq (hnorm i)
    have hbounds : -2 ≤ w i x ∧ w i x ≤ 2 := by
      constructor
      · by_contra! h
        have h3 : w i x ≤ -3 := by omega
        nlinarith [sq_nonneg (w i x + 3)]
      · by_contra! h
        have h3 : 3 ≤ w i x := by omega
        nlinarith [sq_nonneg (w i x - 3)]
    by_contra! h
    have hab : w i x = -2 ∨ w i x = 2 := by omega
    have hs : w i x ^ 2 = 4 := by rcases hab with h | h <;> rw [h] <;> decide
    have htotal := hnorm i
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun x => w i x ^ 2) x, hs] at htotal
    have hz (y : X) (hne : y ≠ x) : w i y = 0 := by
      have hh := single_le_sum (fun j _ => sq_nonneg (w i (j : {y : X // y ≠ x})))
        (mem_univ (⟨y, hne⟩ : {y : X // y ≠ x}))
      have he : w i y ^ 2 ≤ 0 := by
        change w i y ^ 2 ≤ ∑ j : {y : X // y ≠ x}, w i j.val ^ 2 at hh
        omega
      exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))
    have he : ∑ y, (d y : ℤ) * w i y = (d x : ℤ) * w i x :=
      sum_eq_single x (fun y _ hy => by rw [hz y hy, mul_zero]) (by simp)
    have hw := he.symm.trans (hweight i)
    rcases hab with h | h <;> rw [h] at hw <;> omega
  have hsame (i j x) (hi : w i x ≠ 0) (hj : w j x ≠ 0) : w i x = w j x := by
    have hh := (single_le_sum (fun z _ => sq_nonneg (w i z - w j z)) (mem_univ x)).trans (hdist i j)
    rcases hval i x with a | a | a <;> rcases hval j x with b | b | b <;> simp_all
  have hsize (x) : (K x).card ≤ 3 := (card_le_card (filter_subset _ _)).trans_eq (by simp)
  have hsum (i x) (hi : w i x ≠ 0) : ∑ j, w j x = (K x).card * w i x := by
    calc
      _ = ∑ j ∈ K x, w j x := (sum_subset (filter_subset _ _) (by
        intro j _ hj; simpa [K] using hj)).symm
      _ = ∑ _j ∈ K x, w i x := sum_congr rfl fun j hj => (hsame i j x hi ((mem_filter.mp hj).2)).symm
      _ = _ := by simp
  have hspec (i x) (hi : w i x ≠ 0) : v i x ∈ signedDegrees7488 := by
    have hk : 0 < (K x).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hh := hcong x
    rw [hsum i x hi] at hh
    have hc := signed_degree7488 ⟨d x, by have := (hd x).2.1; omega⟩
      ⟨(K x).card, by have := hsize x; omega⟩ (hd x).1 (hd x).2.2 hk
    rcases hval i x with h | h | h
    · simpa [v, h] using hc.2 (by simpa [h, sub_eq_add_neg] using hh)
    · contradiction
    · simpa [v, h] using hc.1 (by simpa [h] using hh)
  have hcount (i) : (A i).card = 4 := by
    have h1 : ((A i).card : ℤ) = ∑ x, w i x ^ 2 := by
      calc
        _ = ∑ x, (if w i x ≠ 0 then (1 : ℤ) else 0) := by rw [← sum_filter]; simp [A]
        _ = _ := sum_congr rfl fun x _ => by rcases hval i x with h | h | h <;> simp [h]
    exact_mod_cast h1.trans (hnorm i)
  have hcode : ∀ a ∈ signedDegrees7488, ∀ b ∈ signedDegrees7488,
      ∀ c ∈ signedDegrees7488, ∀ e ∈ signedDegrees7488, a + (b + (c + e)) ≠ -1 := by
    decide +kernel
  let i : Fin 3 := 0
  obtain ⟨x, y, z, t, hxy, hxz, hxt, hyz, hyt, hzt, hA⟩ := card_eq_four.mp (hcount i)
  have hx : x ∈ A i := hA.symm ▸ by simp
  have hy : y ∈ A i := hA.symm ▸ by simp
  have hz : z ∈ A i := hA.symm ▸ by simp
  have ht : t ∈ A i := hA.symm ▸ by simp
  have h1 : ∑ x ∈ A i, v i x = -1 := by
    exact (sum_subset (filter_subset _ _) (by
      intro j _ hj
      have hh : w i j = 0 := by simpa [A] using hj
      simp [v, hh])).trans (hweight i)
  rw [hA] at h1
  simp only [sum_insert (show x ∉ ({y, z, t} : Finset X) by simp [hxy, hxz, hxt]),
    sum_insert (show y ∉ ({z, t} : Finset X) by simp [hyz, hyt]), sum_pair hzt] at h1
  exact hcode _ (hspec i x (mem_filter.mp hx).2) _ (hspec i y (mem_filter.mp hy).2)
    _ (hspec i z (mem_filter.mp hz).2) _ (hspec i t (mem_filter.mp ht).2) h1

end Erdos1160
