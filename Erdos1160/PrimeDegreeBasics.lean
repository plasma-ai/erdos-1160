module

public import Erdos1160.InvolutionCharacterCongruence
public import Mathlib.Algebra.Field.ZMod

/-! # Nonprincipal degrees and multiplier columns -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.CharacterRows

variable {G : Type} [Group G] [Fintype G]

/-- Nonprincipal characters in a nonsolvable simple group of even order
have degree at least three. -/
theorem degree_bounds [IsSimpleGroup G] (hns : ¬ Group.IsSolvable G) (h₂ : 2 ∣ Nat.card G)
    (χ : Irr G) (hχ : χ ≠ Irr.one) :
    3 ≤ χ.degreeNat ∧ χ.degreeNat ^ 2 ≤ Nat.card G ∧ χ.degreeNat ∣ Nat.card G := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 h₂
  have htp : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  obtain ⟨v, hv, hmod, hlo, hhi⟩ := involution_character_value hns χ t htp
  have hne := nonprincipal_norm_ne_degree hns hχ (show t ≠ 1 by rintro rfl; simp at ht)
  rw [hv] at hne
  have hlow := lt_of_le_of_ne hlo (fun he => hne (by rw [← he]; simp))
  have hhigh := lt_of_le_of_ne hhi (fun he => hne (by rw [he]; simp))
  have hm := Int.modEq_iff_dvd.mp hmod
  have hds : ∑ ψ : Irr G, ψ.degreeNat ^ 2 = Nat.card G := by
    have h := Irr.sum_sq_degree (G := G)
    simp only [Irr.degreeNat_spec] at h
    exact_mod_cast h
  obtain ⟨d, hd, hdiv⟩ := χ.exists_degree_dvd_card
  have hh : χ.degreeNat = d := by exact_mod_cast χ.degreeNat_spec.symm.trans hd
  exact ⟨by omega, (single_le_sum (fun ψ _ => Nat.zero_le ((Irr.degreeNat ψ) ^ 2))
    (mem_univ χ)).trans_eq hds, hh.symm ▸ hdiv⟩

variable {p : ℕ} [Fact p.Prime]

local notation "R" => ZMod p

private theorem column_sum (U : Finset R) {a b : R} (hb : b ≠ 0) :
    (if ∃ v ∈ U, a = v * b then (p : ℂ) else 0) =
      ∑ v ∈ U, if a = v * b then (p : ℂ) else 0 := by
  have hi : Set.InjOn (· * b) (U : Set R) := fun _ _ _ _ h => mul_right_cancel₀ hb h
  rw [← sum_image hi (f := fun x => if a = x then (p : ℂ) else 0)]
  simp [mem_image, eq_comm]

end Erdos1160.CharacterRows
