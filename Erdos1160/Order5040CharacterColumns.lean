module

public import Erdos1160.CharacterClassSquareMoment
public import Erdos1160.FusedPrimeCharacterValues
public import Erdos1160.InvolutionCharacterCongruence

@[expose] public section

open Finset

namespace Erdos1160.Order5040

/-- Integer columns at a fused seven-element and an involution. -/
theorem character_columns {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 5040) (hns : ¬ Group.IsSolvable G) (x t : G)
    (hx : orderOf x = 7) (ht : orderOf t = 2)
    (hf : ∀ a : ZMod 7, a ≠ 0 → IsConj x (x ^ a.val))
    (hxC : Nat.card (Subgroup.centralizer ({x} : Set G)) = 7)
    (hpair : MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
      (ConjClasses.mk x) = 7) :
    ∃ w b : Irr G → ℤ, w Irr.one = 1 ∧ b Irr.one = 1 ∧
      (∀ χ, (χ.degreeNat : ℤ) ≡ w χ [ZMOD 7]) ∧
      (∀ χ, (χ.degreeNat : ℤ) ≡ b χ [ZMOD 4]) ∧
      (∀ χ : Irr G, χ ≠ Irr.one → -(χ.degreeNat : ℤ) < b χ ∧ b χ < χ.degreeNat) ∧
      (∀ χ : Irr G, χ ≠ Irr.one → 2 ≤ χ.degreeNat ∧ χ.degreeNat ≤ 70 ∧ χ.degreeNat ∣ 5040) ∧
      (∑ χ, w χ ^ 2) = 7 ∧ (∑ χ : Irr G, (χ.degreeNat : ℤ) * w χ) = 0 ∧
      (∑ χ, w χ * b χ) = 0 ∧ (∑ χ, b χ ^ 2) = Nat.card (Subgroup.centralizer ({t} : Set G)) ∧
      (∑ χ, w χ * b χ ^ 2 * ((5040 / χ.degreeNat : ℕ) : ℤ)) =
        7 * (Nat.card (Subgroup.centralizer ({t} : Set G)) : ℤ) ^ 2 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hxp : x ^ 7 = 1 := hx ▸ pow_orderOf_eq_one x
  have htp : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  choose m hm using fun χ : Irr G => exists_degree_sub_mul_of_prime_power_fusion χ x hxp hf
  let w (χ : Irr G) : ℤ := (χ.degreeNat : ℤ) - 7 * m χ
  have hw (χ : Irr G) : χ x = (w χ : ℂ) := by simpa [w, Irr.degreeNat_spec] using hm χ
  choose b hb hm₄ hlo hhi using fun χ : Irr G => involution_character_value hns χ t htp
  have hstrict (χ : Irr G) (hn : χ ≠ Irr.one) :
      -(χ.degreeNat : ℤ) < b χ ∧ b χ < χ.degreeNat := by
    have hne := nonprincipal_norm_ne_degree hns hn (show t ≠ 1 by rintro rfl; simp at ht)
    rw [hb] at hne
    constructor
    · refine lt_of_le_of_ne (hlo χ) fun he => hne ?_
      rw [← he]
      simp
    · refine lt_of_le_of_ne (hhi χ) fun he => hne ?_
      rw [he]
      simp
  have hds : ∑ χ : Irr G, χ.degreeNat ^ 2 = 5040 := by
    have h := Irr.sum_sq_degree (G := G)
    simp only [Irr.degreeNat_spec, hG] at h
    exact_mod_cast h
  have hout (χ : Irr G) (hn : χ ≠ Irr.one) :
      2 ≤ χ.degreeNat ∧ χ.degreeNat ≤ 70 ∧ χ.degreeNat ∣ 5040 := by
    obtain ⟨hl, hu⟩ := hstrict χ hn
    have hmod := Int.modEq_iff_dvd.mp (hm₄ χ)
    have hp := χ.degreeNat_pos
    refine ⟨by omega, ?_, ?_⟩
    · have hle := (single_le_sum (fun j _ => Nat.zero_le ((Irr.degreeNat j) ^ 2))
        (mem_univ χ)).trans_eq hds
      by_contra! h
      have hsq := Nat.pow_le_pow_left (show 71 ≤ χ.degreeNat by omega) 2
      omega
    · obtain ⟨d, hd, hdiv⟩ := χ.exists_degree_dvd_card
      have hh : χ.degreeNat = d := by exact_mod_cast χ.degreeNat_spec.symm.trans hd
      rwa [hh, ← hG]
  refine ⟨w, b, ?_, ?_, fun χ => Int.modEq_iff_dvd.mpr ⟨-(m χ : ℤ), by dsimp [w]; ring⟩,
    hm₄, hstrict, hout, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (hw Irr.one).symm.trans (Irr.one_apply _)
    exact_mod_cast h
  · have h := (hb Irr.one).symm.trans (Irr.one_apply _)
    exact_mod_cast h
  · have h := Irr.second_orthogonality x x
    simp only [hw, map_intCast, IsConj.refl, ite_true, hxC, ← sq] at h
    exact_mod_cast h
  · have h := Irr.second_orthogonality (1 : G) x
    have he : x ≠ 1 := by rintro rfl; simp at hx
    simp only [Irr.degreeNat_spec, hw, map_intCast, isConj_one_right, ite_eq_right he] at h
    exact_mod_cast h
  · have h := Irr.second_orthogonality x t
    have he : ¬ IsConj x t := by
      intro h
      obtain ⟨u, hu⟩ := isConj_iff.mp h
      have ho := (MulAut.conj u).orderOf_eq x
      change orderOf (u * x * u⁻¹) = _ at ho
      rw [hu, hx, ht] at ho
      contradiction
    simp only [hw, hb, map_intCast, ite_eq_right he] at h
    exact_mod_cast h
  · have h := Irr.second_orthogonality t t
    simp only [hb, map_intCast, IsConj.refl, ite_true, ← sq] at h
    exact_mod_cast h
  · simpa only [hG, hpair, Nat.cast_ofNat] using character_class_square_moment x t w b hw hb

end Erdos1160.Order5040

/-- info: 'Erdos1160.Order5040.character_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order5040.character_columns
