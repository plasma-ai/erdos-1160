module

public import Erdos1160.CommonMoments
public import Erdos1160.SmallDegree

/-! # The single character row when all nonidentity powers are conjugate -/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

theorem MomentRows.single {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ} {e : α}
    {n p t : ℕ} {A : Finset ℕ} (rows : MomentRows d e n p t)
    (ht : 0 < t) (hp : p = t + 1) (he : d e = 1)
    (hA : ∀ w : α → ℤ, (∑ z ∈ univ.erase e, w z ^ 2) = (t : ℤ) →
      (∀ z, (p : ℤ) ∣ (d z : ℤ) - w z) →
      (∑ z ∈ univ.erase e, (d z : ℤ) * w z) = -1 →
      ∀ z, z ≠ e → d z ∈ A) :
    degreeSearch n p t (fun _ => true) (degreePairs A p t) t 0 t (-1) [] = true := by
  obtain ⟨u, hu, hpu, hu₂, hkeep, j, hj, htj, f, hfe, hfs, hf, v, s, h, D, E, V, hs, hve, hne, hkt,
    hE, hn, hw, ht₁, ht₂, hr⟩ := rows
  have hcard : E.card = 1 := Nat.eq_of_mul_eq_mul_right ht (by rw [one_mul, hkt, hp]; omega)
  obtain ⟨x, rfl⟩ := card_eq_one.mp hcard
  have hx : x ≠ e := fun h => hne (h ▸ mem_singleton_self x)
  obtain ⟨rfl, rfl, rfl⟩ := hE x (mem_singleton_self _)
  let w (z : α) := v z + if x = z then s else 0
  let S := univ.erase e
  have hm : ∑ z ∈ S, w z ^ 2 = (t : ℤ) := by
    have hsq (z : α) : w z ^ 2 = v z ^ 2 + if x = z then 2 * s * v z + 1 else 0 := by
      unfold w
      split
      · rcases hs with rfl | rfl <;> ring
      · ring
    simp only [hsq, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ite_eq_right hx, S,
      sum_erase_eq_sub (mem_univ e), hve]
    linarith
  have hres (z : α) : (p : ℤ) ∣ (d z : ℤ) - w z := by
    have hh := hr z
    by_cases heq : z = x
    · subst z
      simp only [mem_singleton, ite_true] at hh
      have hdiv : (p : ℤ) ∣ v x + s - (v x - t * s) := by
        refine ⟨s, ?_⟩
        rw [hp]
        push_cast
        ring
      simp only [w, ite_true]
      exact (show (d x : ℤ) - (v x - t * s) - (v x + s - (v x - t * s)) =
        (d x : ℤ) - (v x + s) by ring) ▸ dvd_sub hh hdiv
    · simpa only [mem_singleton, ite_eq_right heq, w, ite_eq_right (Ne.symm heq),
        sub_zero, add_zero] using hh
  have hsum (F : α → ℤ) (W : ℤ) (h : (∑ z, F z * v z) + F x * s = W) :
      ∑ z ∈ S, F z * w z = W - F e := by
    simp only [w, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq,
      mem_univ, ite_true, ite_eq_right hx, S, sum_erase_eq_sub (mem_univ e), hve]
    linarith
  have hd := hsum (fun z => (d z : ℤ)) 0 hw
  rw [he, Nat.cast_one, zero_sub] at hd
  have hL := hsum f 0 ht₁
  rw [hfe, zero_sub] at hL
  have hZ := hsum (fun z => momentWeight n (d z) (f z)) _ ht₂
  rw [he, hfe, show momentWeight n 1 1 = (n : ℤ) by simp [momentWeight]] at hZ
  have hB : ∑ z ∈ S, f z ^ 2 = ((n / u : ℕ) : ℤ) - 1 := by
    simp only [S, sum_erase_eq_sub (mem_univ e), hfs, hfe, one_pow]
  rw [← hd]
  conv_lhs => arg 8; rw [← hm]
  refine degreeSearch_of_sums w d f hu hpu hu₂ hkeep hj htj S
    (fun z hz => hA w hm hres hd z (mem_erase.mp hz).1) (fun z _ => hres z)
    (fun z hz => hf z (mem_erase.mp hz).1) hm.le hB.le ?_
  intro B h
  rw [hL, hZ, traceSearch, decide_eq_true_eq]
  exact ⟨by omega, sub_self _, sub_self _⟩

private theorem small_22464 {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] [DecidableEq (Irr G)]
    (hG : Nat.card G = 22464) (hns : ¬ Group.IsSolvable G)
    (v : Irr G → ℤ) (hm : (∑ z ∈ univ.erase Irr.one, v z ^ 2) = 12)
    (hr : ∀ z : Irr G, (13 : ℤ) ∣ (z.degreeNat : ℤ) - v z)
    (z : Irr G) (hz : z ≠ Irr.one) : z.degreeNat ∈ (degreeTable 22464).erase 3 := by
  classical
  have hd := degree_mem hG (by decide) hns
  refine mem_erase.mpr ⟨fun he => ?_, hd z hz⟩
  have hsmall (i : Irr G) (hi : i ≠ Irr.one) (hl : i.degreeNat < 3 ^ 2) :
      3 ∣ i.degreeNat ∨ 3 ∣ i.degreeNat := by
    have hs := (single_le_sum (fun j _ => sq_nonneg (v j))
      (mem_erase.mpr ⟨hi, mem_univ _⟩)).trans_eq hm
    have hb := mem_coefficientRange (t := 12) (b := v i) (by norm_num; exact hs)
    rw [coefficientRange, mem_Icc, show Nat.sqrt 12 = 3 by decide +kernel] at hb
    have hh := hr i
    have h₃ := (degree_bounds hns (by rw [hG]; decide) i hi).1
    omega
  obtain ⟨x, y, hh⟩ := degree_split z he hsmall
  omega

private theorem residue_22464 :
    ∀ d ∈ degreeTable 22464, d ≠ 64 → ∀ b ∈ coefficientRange 12,
      (13 : ℤ) ∣ (d : ℤ) - b → (3 : ℤ) ∣ (d : ℤ) * b := by
  decide +kernel

/-- The degree sum modulo three forces degree 64. Its square leaves too
little of the group order for a representation of degree 144. -/
theorem degree_22464 {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] [DecidableEq (Irr G)]
    (hG : Nat.card G = 22464) (hns : ¬ Group.IsSolvable G)
    (v : Irr G → ℤ) (hm : (∑ z ∈ univ.erase Irr.one, v z ^ 2) = 12)
    (hr : ∀ z : Irr G, (13 : ℤ) ∣ (z.degreeNat : ℤ) - v z)
    (hw : (∑ z ∈ univ.erase Irr.one, (z.degreeNat : ℤ) * v z) = -1)
    (z : Irr G) (hz : z ≠ Irr.one) : z.degreeNat ∈ ((degreeTable 22464).erase 3).erase 144 := by
  refine mem_erase.mpr ⟨fun h => ?_, small_22464 hG hns v hm hr z hz⟩
  have hne (i : Irr G) : i.degreeNat ≠ 64 := by
    intro hi
    have hiz : i ≠ z := by intro he; subst i; omega
    have hle := single_le_sum (fun j _ => Nat.zero_le (Irr.degreeNat j ^ 2))
      (mem_erase.mpr ⟨hiz, mem_univ _⟩)
    have hsum := sum_erase_add _ (fun j : Irr G => j.degreeNat ^ 2) (mem_univ z)
    rw [degree_sum hG, h] at hsum
    rw [hi] at hle
    omega
  have hdiv : (3 : ℤ) ∣ ∑ i ∈ univ.erase Irr.one, (i.degreeNat : ℤ) * v i := by
    apply Finset.dvd_sum
    intro i hi
    have hs := (single_le_sum (fun j _ => sq_nonneg (v j)) hi).trans_eq hm
    exact residue_22464 _ (degree_mem hG (by decide) hns i (mem_erase.mp hi).1)
      (hne i) _ (mem_coefficientRange (by norm_num; exact hs)) (hr i)
  rw [hw] at hdiv
  omega

end Erdos1160.CharacterRows
