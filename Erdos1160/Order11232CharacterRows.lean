module

public import Erdos1160.Order3120CharacterMoments
public import Erdos1160.InvolutionCharacterCongruence

public section

open Finset Subgroup

namespace Erdos1160.Order11232

/-- The two six-element fusion orbits supply integral character columns.
An involution excludes degrees one and two for every nonprincipal character. -/
theorem character_rows {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 11232) (hns : ¬ Group.IsSolvable G) (x : G) (horder : orderOf x = 13)
    (hcent : ∀ a : ZMod 13, a ≠ 0 → Nat.card (centralizer ({x ^ a.val} : Set G)) = 13)
    (hfusion : ∀ a b : ZMod 13, a ≠ 0 → b ≠ 0 → (IsConj (x ^ a.val) (x ^ b.val) ↔ a ^ 6 = b ^ 6)) :
    ∃ w u : Irr G → ℤ,
      (Irr.one.degreeNat (G := G) = 1 ∧ w Irr.one = 2 ∧ u Irr.one = 0) ∧
      (∀ χ : Irr G, χ ≠ Irr.one → 3 ≤ χ.degreeNat ∧ χ.degreeNat ≤ 105 ∧ χ.degreeNat ∣ 11232) ∧
      (∀ χ, (13 : ℤ) ∣ 2 * (χ.degreeNat : ℤ) - w χ) ∧
      (∀ χ, (2 : ℤ) ∣ w χ - u χ) ∧
      (∑ χ, w χ ^ 2) = 26 ∧ (∑ χ, u χ ^ 2) = 2 ∧
      (∑ χ, w χ * (χ.degreeNat : ℤ)) = 0 ∧ (∑ χ, u χ * (χ.degreeNat : ℤ)) = 0 := by
  classical
  obtain ⟨a,b,c,hdegree,_,hww,huu,hdw,hdu⟩ := Order3120.character_rows x horder hcent hfusion
  let w (χ : Irr G) : ℤ := 2*(a χ : ℤ)-b χ-c χ
  let u (χ : Irr G) : ℤ := (b χ : ℤ)-c χ
  have h1 : (Irr.one : Irr G).degreeNat = 1 := by
    have h : ((Irr.one : Irr G).degreeNat : ℂ) = 1 := by rw [← Irr.degreeNat_spec]; exact Irr.one_apply _
    exact_mod_cast h
  have hprincipal := hdegree Irr.one
  rw [h1] at hprincipal
  refine ⟨w,u,⟨h1,by dsimp [w]; omega,by dsimp [u]; omega⟩,?_,?_,?_,hww,huu,?_,?_⟩
  · intro χ hχ
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ (by decide : 2 ∣ 11232))
    have htp : t^2=1 := ht ▸ pow_orderOf_eq_one t
    obtain ⟨v,hv,hmod,hlo,hhi⟩ := involution_character_value hns χ t htp
    have hne := nonprincipal_norm_ne_degree hns hχ (show t ≠ 1 by rintro rfl; simp at ht)
    rw [hv] at hne
    have hlow := lt_of_le_of_ne hlo (fun he => hne (by rw [← he]; simp))
    have hhigh := lt_of_le_of_ne hhi (fun he => hne (by rw [he]; simp))
    have hm := Int.modEq_iff_dvd.mp hmod
    have hds : ∑ ψ : Irr G, ψ.degreeNat ^ 2 = 11232 := by
      have h := Irr.sum_sq_degree (G := G)
      simp only [Irr.degreeNat_spec,hG] at h
      exact_mod_cast h
    refine ⟨by omega,?_,?_⟩
    · have hle := (single_le_sum (fun ψ _ => Nat.zero_le ((Irr.degreeNat ψ)^2)) (mem_univ χ)).trans_eq hds
      by_contra! h
      have hh := Nat.pow_le_pow_left (show 106 ≤ χ.degreeNat by omega) 2
      omega
    · obtain ⟨d,hd,hdiv⟩ := χ.exists_degree_dvd_card
      have hh : χ.degreeNat = d := by exact_mod_cast χ.degreeNat_spec.symm.trans hd
      rwa [hh,← hG]
  · intro χ
    refine ⟨(b χ : ℤ)+c χ,?_⟩
    rw [hdegree]
    dsimp only [w]
    push_cast
    ring
  · intro χ
    exact ⟨(a χ : ℤ)-b χ,by dsimp only [w,u]; ring⟩
  · simpa only [w,mul_comm] using hdw
  · simpa only [u,mul_comm] using hdu

end Erdos1160.Order11232

/-- info: 'Erdos1160.Order11232.character_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order11232.character_rows
