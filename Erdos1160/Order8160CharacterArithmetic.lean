module

public import Erdos1160.CharacterDegreeEdges
import Mathlib.Data.Nat.Factors

import Mathlib.Tactic

/-!
# Character-degree arithmetic for order 8160

In each column the signed degrees are three positive fives and one negative
sixteen. Degree-five rows occur three times. Degree-sixteen rows have no
fixed vectors on the cyclic subgroup. At an inverting involution, the sum
of the four character columns therefore contradicts divisibility by three.
-/

@[expose] public section

open Finset

namespace Erdos1160

private def signedDegrees8160 : Finset ℤ := {-80, -16, -12, -8, -4, 5, 30, 60}

private theorem signed_degree8160 (d : Fin 91) (k : Fin 5) (hd : 2 ≤ d.val)
    (hdvd : d.val ∣ 8160) (hk : 0 < k.val) :
    ((17 : ℤ) ∣ d.val + 4 * (k.val : ℤ) → (d.val : ℤ) ∈ signedDegrees8160) ∧
    ((17 : ℤ) ∣ d.val - 4 * (k.val : ℤ) → -(d.val : ℤ) ∈ signedDegrees8160) := by
  revert d k
  decide +kernel

/-- No integer restriction table with the order-8160 degrees has the
norms, distances, and residues for four length-four fusion orbits. -/
theorem false_of_order8160_signed_rows {X : Type*} [Fintype X]
    (d : X → ℕ) (hd : ∀ x, 2 ≤ d x ∧ d x ≤ 90 ∧ d x ∣ 8160)
    (w : Fin 4 → X → ℤ) (hnorm : ∀ i, ∑ x, w i x ^ 2 = 4)
    (hdist : ∀ i j, ∑ x, (w i x - w j x) ^ 2 ≤ 2)
    (hweight : ∀ i, ∑ x, (d x : ℤ) * w i x = -1)
    (hcong : ∀ x, (17 : ℤ) ∣ (d x : ℤ) + 4 * ∑ i, w i x)
    (b : X → ℤ) (htrace : ∀ i, ∑ x, b x * w i x = -1)
    (hvan : ∀ x, (d x : ℤ) + 4 * ∑ i, w i x = 0 → b x = 0) : False := by
  classical
  let A (i : Fin 4) := univ.filter fun x => w i x ≠ 0
  let K (x : X) := univ.filter fun i => w i x ≠ 0
  let v (i : Fin 4) (x : X) := (d x : ℤ) * w i x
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
  have hsize (x) : (K x).card ≤ 4 := (card_le_card (filter_subset _ _)).trans_eq (by simp)
  have hsum (i x) (hi : w i x ≠ 0) : ∑ j, w j x = (K x).card * w i x := by
    calc
      _ = ∑ j ∈ K x, w j x := (sum_subset (filter_subset _ _) (by
        intro j _ hj; simpa [K] using hj)).symm
      _ = ∑ _j ∈ K x, w i x := sum_congr rfl fun j hj => (hsame i j x hi ((mem_filter.mp hj).2)).symm
      _ = _ := by simp
  have hspec (i x) (hi : w i x ≠ 0) : v i x ∈ signedDegrees8160 := by
    have hk : 0 < (K x).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hh := hcong x
    rw [hsum i x hi] at hh
    have hc := signed_degree8160 ⟨d x, by have := (hd x).2.1; omega⟩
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
  have hcode : ∀ a ∈ signedDegrees8160, ∀ b ∈ signedDegrees8160, ∀ c ∈ signedDegrees8160,
      ∀ e ∈ signedDegrees8160, a + (b + (c + e)) = -1 → a = 5 ∨ a = -16 := by decide +kernel
  have hallowed (i x) (hx : w i x ≠ 0) : v i x = 5 ∨ v i x = -16 := by
    obtain ⟨a, c, e, f, hac, hae, haf, hce, hcf, hef, hA⟩ := card_eq_four.mp (hcount i)
    have ha : a ∈ A i := hA.symm ▸ by simp
    have hc : c ∈ A i := hA.symm ▸ by simp
    have he : e ∈ A i := hA.symm ▸ by simp
    have hf : f ∈ A i := hA.symm ▸ by simp
    have h1 : ∑ j ∈ A i, v i j = -1 := (sum_subset (filter_subset _ _) (by
      intro j _ hj
      have hh : w i j = 0 := by simpa [A] using hj
      simp [v, hh])).trans (hweight i)
    rw [hA] at h1
    simp only [sum_insert (show a ∉ ({c, e, f} : Finset X) by simp [hac, hae, haf]),
      sum_insert (show c ∉ ({e, f} : Finset X) by simp [hce, hcf]), sum_pair hef] at h1
    have hmem : x ∈ A i := mem_filter.mpr ⟨mem_univ _, hx⟩
    rw [hA] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    have za := hspec i a (mem_filter.mp ha).2
    have zc := hspec i c (mem_filter.mp hc).2
    have ze := hspec i e (mem_filter.mp he).2
    have zf := hspec i f (mem_filter.mp hf).2
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hcode _ za _ zc _ ze _ zf h1
    · exact hcode _ zc _ za _ ze _ zf (by omega)
    · exact hcode _ ze _ za _ zc _ zf (by omega)
    · exact hcode _ zf _ za _ zc _ ze (by omega)
  have hrow (x) : (3 : ℤ) ∣ b x * ∑ i, w i x := by
    by_cases hex : ∃ i, w i x ≠ 0
    · obtain ⟨i, hi⟩ := hex
      have hh := hcong x
      have hk := hsize x
      have hw := hsum i x hi
      have hz := hallowed i x hi
      change (d x : ℤ) * w i x = 5 ∨ (d x : ℤ) * w i x = -16 at hz
      rcases hval i x with h | h | h
      · simp only [h, mul_neg, mul_one] at hz hw
        have hd16 : d x = 16 := by omega
        have he : (d x : ℤ) + 4 * ∑ i, w i x = 0 := by omega
        simp [hvan x he]
      · contradiction
      · simp only [h, mul_one] at hz hw
        have he : ∑ i, w i x = 3 := by omega
        rw [he]
        exact dvd_mul_left _ _
    · push Not at hex
      simp [hex]
  have hs : (3 : ℤ) ∣ ∑ x, b x * ∑ i, w i x := dvd_sum fun x _ => hrow x
  simp_rw [mul_sum] at hs
  rw [sum_comm] at hs
  simp_rw [htrace] at hs
  norm_num at hs

end Erdos1160
