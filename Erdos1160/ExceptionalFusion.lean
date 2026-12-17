module

public import Erdos1160.ExceptionalCharacterRows
public import Erdos1160.PrimeFusionTransform

/-!
# The multiplicities of exceptional character entries

Each distinct difference row occurs once for each multiplier. Summing
the differences over all nonzero frequencies gives the fixed dimension
modulo the prime, including the contribution from the exceptional rows.
-/

@[expose] public section

open Finset Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {α : Type*} [Fintype α]

local notation "R" => ZMod p
local notation "I" => {a : ZMod p // a ≠ 0}

private theorem frequency_count (U : Finset R) (hU : (0 : R) ∉ U)
    (i : I) : #{j : I | j.val ∈ U.image (i.val * ·)} = U.card := by
  let S := univ.filter fun j : I => j.val ∈ U.image (i.val * ·)
  have he : S.image Subtype.val = U.image (i.val * ·) := by
    ext a
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    · intro h
      have ha : a ≠ 0 := by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp h
        exact mul_ne_zero i.property (fun h => hU (h ▸ hv))
      exact mem_image.mpr ⟨⟨a, ha⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have h := congrArg Finset.card he
  rw [card_image_of_injective _ Subtype.val_injective,
    card_image_of_injective _ (mul_right_injective₀ i.property)] at h
  exact h

omit [Fintype α] in
private theorem frequency_residue (m : R → ℕ) (y : I → α) [DecidableEq α] (z : α) (v s : ℤ)
    (h : ∀ i : I, (m 0 : ℤ) - m i.val = v + if y i = z then s else 0) :
    (p : ℤ) ∣ ((∑ j, m j : ℕ) : ℤ) - (v - (#{i | y i = z} : ℤ) * s) := by
  have hi : Fintype.card I = p - 1 := by
    rw [Fintype.card_subtype_compl (fun a : R => a = 0), ZMod.card]
    simp
  have he (i : I) : (m i.val : ℤ) = (m 0 : ℤ) - v - if y i = z then s else 0 := by
    have := h i
    omega
  refine ⟨(m 0 : ℤ) - v, ?_⟩
  rw [Nat.cast_sum, Fintype.sum_eq_add_sum_subtype_ne _ (0 : R)]
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, hi, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  ring

/-- Signed exceptional coordinates of averaged character columns. -/
theorem exceptional_fusion [Nonempty α] (U : Finset R) (hU : (0 : R) ∉ U)
    (hone : (1 : R) ∈ U)
    (T : α → R → ℂ) (m : α → R → ℕ) (d : α → ℕ) (hd : ∀ x, 0 < d x)
    (hexp : ∀ x a, T x a = ∑ j, (m x j : ℂ) * phase j a)
    (hcol : ∀ a b, a ≠ 0 → b ≠ 0 → ∑ x, T x a * starRingEnd ℂ (T x b) =
      ∑ v ∈ U, if a = v * b then (p : ℂ) else 0)
    (hid : ∀ a, a ≠ 0 → ∑ x, (d x : ℂ) * T x a = 0)
    (e : α) (he : ∀ a, T e a = 1) [DecidableEq α] :
    ∃ (v : α → ℤ) (s h : ℤ) (D : ℕ) (E : Finset α),
      (s = 1 ∨ s = -1) ∧ v e = 1 ∧ e ∉ E ∧ E.card * U.card = p - 1 ∧
      (∀ z ∈ E, d z = D ∧ v z = h) ∧
      (∑ z, v z ^ 2) + 2 * s * h = U.card ∧
      (∑ z, (d z : ℤ) * v z) + (D : ℤ) * s = 0 ∧
      ∀ z, (p : ℤ) ∣ ((∑ j, m z j : ℕ) : ℤ) - (v z - if z ∈ E then U.card * s else 0) := by
  classical
  let b (i : I) (z : α) := (m z 0 : ℤ) - m z i.val
  have hdot (i j : I) : ∑ x, b i x * b j x =
      (U.card : ℤ) + if j.val ∈ U.image (i.val * ·) then 1 else 0 :=
    fusion_difference_dot U hU T m hexp hcol i.property j.property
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
  have hweight (i : I) : ∑ x, (d x : ℤ) * b i x = 0 := by
    have hw := weight_of_identity_column T (fun z => (d z : ℂ)) hid (-i.val)
    have hv (z : α) := difference_coefficient (T z) (m z) (hexp z) i.val
    simp_rw [hv, ← mul_assoc, mul_comm _ (p : ℂ), mul_assoc, ← mul_sum] at hw
    have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have h := (mul_eq_zero.mp hw).resolve_left hp₀
    unfold b
    exact_mod_cast h
  have he' (i : I) : b i e = 1 := by
    have h := difference_coefficient (T e) (m e) (hexp e) i.val
    simp [he, difference, sum_sub_distrib, sum_phase, i.property, ZMod.card] at h
    have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have h' := mul_left_cancel₀ hp₀ ((mul_one (p : ℂ)).trans h)
    unfold b
    exact_mod_cast h'.symm
  let i₀ : I := ⟨1, one_ne_zero⟩
  obtain ⟨v, s, y, hs, hve, hy, hb, heq, hd', hv, hn, hw⟩ :=
    exceptional_coordinates d hd b i₀ U.card hnorm hpair hweight e he'
  let E := univ.image y
  have hcount (z : α) (hz : z ∈ E) : #{i | y i = z} = U.card := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    refine Eq.trans (congrArg card ?_) (frequency_count U hU i)
    ext j
    simp only [mem_filter, mem_univ, true_and, heq]
    rw [eq_comm]
    constructor
    · intro h
      have h' := hdot i j
      rw [← h] at h'
      simp_rw [← sq, hnorm] at h'
      by_contra hne
      rw [ite_eq_right hne] at h'
      omega
    · intro h
      by_contra hne
      have h' := hdot i j
      rw [ite_eq_left h, hpair i j hne] at h'
      omega
  refine ⟨v, s, v (y i₀), d (y i₀), E, hs, hve, ?_, ?_, ?_, hn, hw, ?_⟩
  · intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    exact hy i hi
  · have h := card_eq_sum_card_image y univ
    rw [card_univ, Fintype.card_subtype_compl (fun a : R => a = 0), ZMod.card,
      sum_congr rfl hcount, sum_const, smul_eq_mul] at h
    simpa using h.symm
  · intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact ⟨hd' i, hv i⟩
  · intro z
    have h := frequency_residue (m z) y z (v z) s (fun i => hb i z)
    by_cases hz : z ∈ E
    · simpa only [hcount z hz, ite_eq_left hz] using h
    · have hz' : ∀ i, y i ≠ z := fun i hi => hz (mem_image.mpr ⟨i, mem_univ _, hi⟩)
      simpa [hz', hz] using h

end Erdos1160.CharacterRows
