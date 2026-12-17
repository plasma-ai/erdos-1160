module

public import Erdos1160.CharacterRowCriterion
public import Erdos1160.ExceptionalCharacterRows
public import Erdos1160.OddPlaneRows
public import Erdos1160.PrimeDegreeBasics
import all Erdos1160.CharacterRowCriterion

/-!
# Character obstruction at order 28800

The 24 nonprincipal characters of a Sylow five-subgroup give
twelve different rows. Their exceptional coordinates have a common
degree. Their multiplicities give congruences modulo 25.
-/

@[expose] public section

open Finset Erdos1160.CharacterRows
open scoped IsMulCommutative Classical

namespace Erdos1160.OddPlane

variable {A G : Type} [Group A] [Fintype A] [IsMulCommutative A] [Group G] [Fintype G]

local notation "I" => {i : Irr A // i ≠ Irr.one}

omit [IsMulCommutative A] in
private theorem degree_residue (hcard : Fintype.card I = 24)
    (m : Irr A → ℕ) (y : I → Irr G) (χ : Irr G) (v s : ℤ)
    (h : ∀ i : I, (m Irr.one : ℤ) - m i.val = v + if y i = χ then s else 0) :
    (25 : ℤ) ∣ ((∑ j, m j : ℕ) : ℤ) - (v - (#{i | y i = χ} : ℤ) * s) := by
  have he (i : I) : (m i.val : ℤ) = (m Irr.one : ℤ) - v - if y i = χ then s else 0 := by
    have := h i
    omega
  refine ⟨(m Irr.one : ℤ) - v, ?_⟩
  rw [Nat.cast_sum, Fintype.sum_eq_add_sum_subtype_ne _ (Irr.one : Irr A)]
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, hcard,
    nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

private theorem failed_search : exceptionalSearch 28800 25 2 1 12 1 0 = false := by
  decide +kernel

theorem impossible [IsSimpleGroup G] (hG : Nat.card G = 28800)
    (hns : ¬ Group.IsSolvable G) (hA : Nat.card A = 25) (f : A →* G) (hf : Fusion f) : False := by
  classical
  obtain ⟨m, hm, hd⟩ := restriction hA f
  obtain ⟨τ, hτ, hinv, hfix⟩ := dual_pairs hA
  have hcard : Fintype.card I = 24 := by
    rw [Fintype.card_subtype_compl (fun i : Irr A => i = Irr.one), card_irr hA]
    simp
  let T (i : I) : I := ⟨τ i.val, fun he => i.property (hinv.injective
    (he.trans ((hfix _).mpr rfl).symm))⟩
  have hne (i : I) : T i ≠ i := fun he =>
    i.property ((hfix i.val).mp (congrArg Subtype.val he))
  let b (i : I) (χ : Irr G) := (m χ Irr.one : ℤ) - m χ i.val
  have hdot (i j : I) : ∑ χ, b i χ * b j χ = 2 + if j = i ∨ j = T i then 1 else 0 := by
    have h := (rows hA f hf m hm i.val i.property).2.2 j.val (T i).val
      j.property (T i).property (fun he => hne i (Subtype.ext he.symm)) (hτ _)
    simpa only [b, Subtype.val_inj] using h
  have hnorm (i : I) : ∑ χ, b i χ ^ 2 = (↑(2 : ℕ) : ℤ) + 1 := by
    simpa [sq] using hdot i i
  have heq (i j : I) : b i = b j ↔ j = i ∨ j = T i := by
    constructor
    · intro h
      have h' := hdot i j
      rw [← h] at h'
      simp_rw [← sq, hnorm] at h'
      split at h'
      · assumption
      · norm_num at h'
    · intro h
      have hzero : ∑ χ, (b i χ - b j χ) ^ 2 = 0 := by
        simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, hnorm, hdot,
          ite_eq_left h]
        norm_num
      funext χ
      have hz := (single_le_sum (fun z _ => sq_nonneg (b i z - b j z))
        (mem_univ χ)).trans_eq hzero
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
  have hpair (i j : I) (hn : b i ≠ b j) : ∑ χ, b i χ * b j χ = (↑(2 : ℕ) : ℤ) := by
    rw [hdot, ite_eq_right (mt (heq i j).mpr hn), add_zero]
    norm_num
  have hweight (i : I) : ∑ χ, (χ.degreeNat : ℤ) * b i χ = 0 :=
    (rows hA f hf m hm i.val i.property).2.1
  have hone (i : I) : b i Irr.one = 1 := (rows hA f hf m hm i.val i.property).1
  let : Nonempty (Irr G) := ⟨Irr.one⟩
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨v, s, y, hs, hve, hy, hb, hyb, hdeg, hv, hn, hw⟩ :=
    exceptional_coordinates Irr.degreeNat Irr.degreeNat_pos b i₀ 2 hnorm hpair hweight Irr.one hone
  let E := univ.image y
  have hcount (χ : Irr G) (hχ : χ ∈ E) : #{i | y i = χ} = 2 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hχ
    have he : univ.filter (fun j => y j = y i) = {i, T i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [eq_comm, hyb, heq]
    rw [he, card_pair (hne i).symm]
  have hE : E.card = 12 := by
    have h := card_eq_sum_card_image y univ
    rw [card_univ, hcard, sum_congr rfl hcount, sum_const, smul_eq_mul] at h
    change 24 = E.card * 2 at h
    omega
  have h1 : (Irr.one : Irr G).degreeNat = 1 := by
    have h := (Irr.one : Irr G).degreeNat_spec
    rw [Irr.one_apply] at h
    exact_mod_cast h.symm
  have hd' (χ : Irr G) (hχ : χ ≠ Irr.one) : χ.degreeNat ∈ degreeTable 28800 :=
    mem_degreeTable (by decide) (hG ▸ degree_bounds hns (by rw [hG]; decide) χ hχ)
  have hds : ∑ χ : Irr G, χ.degreeNat ^ 2 = 28800 := by
    have h := Irr.sum_sq_degree (G := G)
    simp only [Irr.degreeNat_spec, hG] at h
    exact_mod_cast h
  have hfalse : exceptionalSearch 28800 25 2 1 E.card 1 0 = true := by
    refine multiple_row_search Irr.degreeNat Irr.one h1 hd' hds v s (v (y i₀)) (y i₀).degreeNat
      1 E hs hve ?_ (by omega) (Or.inr (one_dvd _)) ?_ hn hw ?_
    · intro h
      obtain ⟨i, _, hi⟩ := mem_image.mp h
      exact hy i hi
    · intro χ hχ
      obtain ⟨i, _, rfl⟩ := mem_image.mp hχ
      exact ⟨hdeg i, hv i⟩
    · intro χ _
      refine Or.inr ⟨?_, Or.inl rfl, χ.degreeNat_pos.ne'⟩
      have h := degree_residue hcard (m χ) y χ (v χ) s (fun i => hb i χ)
      rw [hd] at h
      by_cases hχ : χ ∈ E
      · simpa only [hcount χ hχ, ite_eq_left hχ, Nat.cast_ofNat] using h
      · have hne' : ∀ i, y i ≠ χ := fun i hi => hχ (mem_image.mpr ⟨i, mem_univ _, hi⟩)
        simpa [hne', hχ] using h
  rw [hE, failed_search] at hfalse
  contradiction

end Erdos1160.OddPlane
