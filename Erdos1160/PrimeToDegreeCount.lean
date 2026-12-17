module

public import Erdos1160.PrimeFusionElement
public import Erdos1160.PrimeFusionTransform

import all Erdos1160.ExceptionalFusion
import all Erdos1160.PrimeDegreeBasics

/-!
# Nonprincipal characters of degree prime to a self-centralizing Sylow order

A character of degree prime to the Sylow order must occur in a difference
row. Every occurrence repeats over an entire multiplier orbit.
-/

@[expose] public section

open Finset Subgroup Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]

local notation "R" => ZMod p
local notation "I" => {a : ZMod p // a ≠ 0}

/-- At most `p - 1` nonprincipal characters have degree prime to `p`. -/
theorem nonprincipal_prime_to_degree_bound (P : Sylow p G) (hP : Nat.card P = p)
    (hC : Nat.card (centralizer (P : Set G)) = p)
    (S : Finset (Irr G)) (hne : Irr.one ∉ S) (hcop : ∀ z ∈ S, ¬ p ∣ z.degreeNat) :
    S.card ≤ p - 1 := by
  classical
  obtain ⟨x, _, hx, U, hU, hone, _, hcent, hfus⟩ := prime_sylow_multipliers P hP
  let T (χ : Irr G) (a : R) := χ (x ^ a.val)
  have hpow : x ^ p = 1 := hx ▸ pow_orderOf_eq_one x
  choose m hm using fun χ : Irr G => exists_trace_restriction χ x hpow
  have hdegree (χ : Irr G) : χ.degreeNat = ∑ j, m χ j := by
    have h := hm χ 0
    simp only [ZMod.val_zero, pow_zero, phase_zero_right, mul_one, Irr.degreeNat_spec] at h
    exact_mod_cast h
  have hcol (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∑ χ, T χ a * starRingEnd ℂ (T χ b) =
        ∑ v ∈ U, if a = v * b then (p : ℂ) else 0 := by
    have h := Irr.second_orthogonality (x ^ a.val) (x ^ b.val)
    rw [hcent a ha, hC] at h
    have he : IsConj (x ^ a.val) (x ^ b.val) ↔ ∃ v ∈ U, a = v * b :=
      isConj_comm.trans (hfus b a hb ha)
    simp only [he] at h
    exact h.trans (column_sum U hb)
  let b (i : I) (z : Irr G) := (m z 0 : ℤ) - m z i.val
  have hdot (i j : I) : ∑ x, b i x * b j x =
      (U.card : ℤ) + if j.val ∈ U.image (i.val * ·) then 1 else 0 :=
    fusion_difference_dot U hU T m hm hcol i.property j.property
  have hnorm (i : I) : ∑ x, b i x ^ 2 = (U.card : ℤ) + 1 := by
    have hi : i.val ∈ U.image (i.val * ·) := mem_image.mpr ⟨1, hone, mul_one _⟩
    simpa only [sq, ite_eq_left hi] using hdot i i
  have hpair (i j : I) (hne : b i ≠ b j) : ∑ x, b i x * b j x = (U.card : ℤ) := by
    by_cases h : j.val ∈ U.image (i.val * ·)
    · have hzero : ∑ x, (b i x - b j x) ^ 2 = 0 := by
        simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, hnorm, hdot,
          ite_eq_left h]
        ring
      apply False.elim ∘ hne
      funext x
      have hx := (single_le_sum (fun z _ => sq_nonneg (b i z - b j z))
        (mem_univ x)).trans_eq hzero
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _)))
    simp [hdot, h]
  have he (i : I) : b i Irr.one = 1 := by
    have h := difference_coefficient (T Irr.one) (m Irr.one) (hm Irr.one) i.val
    have he (a : R) : T Irr.one a = 1 := Irr.one_apply _
    simp [he, difference, sum_sub_distrib, sum_phase, i.property, ZMod.card] at h
    have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have h' := mul_left_cancel₀ hp₀ ((mul_one (p : ℂ)).trans h)
    unfold b
    exact_mod_cast h'.symm
  have hupper (i : I) : ∑ z ∈ S, b i z ^ 2 ≤ (U.card : ℤ) := by
    have h := (sum_le_univ_sum_of_nonneg (s := insert Irr.one S)
      (fun z => sq_nonneg (b i z))).trans_eq (hnorm i)
    rw [sum_insert hne, he] at h
    omega
  have hlow (z : Irr G) (hz : z ∈ S) : (U.card : ℤ) ≤ ∑ i, b i z ^ 2 := by
    have h : ∃ i, b i z ≠ 0 := by
      by_contra! hzero
      have heq (j : R) : m z j = m z 0 := by
        by_cases hj : j = 0
        · rw [hj]
        have hh : (m z 0 : ℤ) - m z j = 0 := hzero ⟨j, hj⟩
        omega
      apply hcop z hz
      rw [hdegree]
      simp [heq, ZMod.card]
    obtain ⟨i, hi⟩ := h
    let A := univ.filter fun j : I => j.val ∈ U.image (i.val * ·)
    have heq (j : I) (hj : j ∈ A) : b i = b j := by
      by_contra hne'
      have hh := hdot i j
      rw [hpair i j hne', ite_eq_left (mem_filter.mp hj).2] at hh
      omega
    calc
      _ = ∑ _ ∈ A, (1 : ℤ) := by
        rw [sum_const, nsmul_eq_mul, mul_one, show A.card = U.card from frequency_count U hU i]
      _ ≤ ∑ j ∈ A, b j z ^ 2 := sum_le_sum fun j hj => by
        rw [← heq j hj]
        have := sq_pos_of_ne_zero hi
        omega
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun j => sq_nonneg (b j z)
  have hI : Fintype.card I = p - 1 := by
    rw [Fintype.card_subtype_compl (fun a : R => a = 0), ZMod.card]
    simp
  have hh := (sum_le_sum hlow).trans (sum_comm.trans_le (sum_le_sum (fun i _ => hupper i)))
  simp only [sum_const, card_univ, hI, nsmul_eq_mul] at hh
  exact_mod_cast le_of_mul_le_mul_right hh
    (show 0 < (U.card : ℤ) by exact_mod_cast card_pos.mpr ⟨1, hone⟩)

end Erdos1160.CharacterRows
