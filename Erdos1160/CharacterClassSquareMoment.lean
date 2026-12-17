module

public import Erdos1160.CharacterClassMultiplication
public import Erdos1160.External.Burnside.Burnside
public import Erdos1160.External.Burnside.CharacterArith

@[expose] public section

open Finset

namespace Erdos1160

/-- Integer character values give an integral form of the class square formula. -/
theorem character_class_square_moment {G : Type*} [Group G] [Fintype G]
    (x t : G) (w b : Irr G → ℤ) (hw : ∀ χ, χ x = (w χ : ℂ))
    (hb : ∀ χ, χ t = (b χ : ℂ)) :
    ∑ χ, w χ * b χ ^ 2 * ((Nat.card G / χ.degreeNat : ℕ) : ℤ) =
      (MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
        (ConjClasses.mk x) : ℤ) * (Nat.card (Subgroup.centralizer ({t} : Set G)) : ℤ) ^ 2 := by
  classical
  let n := Nat.card G
  let c := Nat.card (Subgroup.centralizer ({t} : Set G))
  let a := Nat.card (ConjClasses.mk t).carrier
  let k := MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hac : (a : ℂ) * c = n := by exact_mod_cast ConjClasses.nat_card_carrier_mul_card_centralizer t
  have hout (χ : Irr G) (g : G) : χ (ConjClasses.mk g).out = χ g :=
    χ.toClassFunction.apply_eq_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk g).out_eq)
  have h := classMulCoeff_character_formula (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x)
  simp_rw [hout, hb, hw, map_intCast, Irr.degreeNat_spec] at h
  let F (χ : Irr G) : ℂ := (b χ : ℂ) * b χ * w χ / χ.degreeNat
  change (n : ℂ) * k = (a : ℂ) * a * ∑ χ, F χ at h
  have hscale : (n : ℂ) * ∑ χ, F χ = (k : ℂ) * c ^ 2 := by
    apply mul_left_cancel₀ hn
    calc
      (n : ℂ) * ((n : ℂ) * ∑ χ, F χ) = ((a : ℂ) * a * ∑ χ, F χ) * (c : ℂ) ^ 2 := by
        rw [← hac]
        ring
      _ = (n : ℂ) * ((k : ℂ) * c ^ 2) := by rw [← h]; ring
  have hrow (χ : Irr G) : (n : ℂ) * F χ =
      ((w χ : ℂ) * b χ ^ 2 * ((n / χ.degreeNat : ℕ) : ℂ)) := by
    obtain ⟨d, hd, hdvd⟩ := Irr.exists_degree_dvd_card χ
    have hed : χ.degreeNat = d := by exact_mod_cast χ.degreeNat_spec.symm.trans hd
    have hdiv : (↑(n / χ.degreeNat) : ℂ) * χ.degreeNat = n := by
      exact_mod_cast Nat.div_mul_cancel (hed ▸ hdvd : χ.degreeNat ∣ n)
    have hne : (χ.degreeNat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.degreeNat_pos.ne'
    dsimp [F]
    field_simp
    linear_combination (b χ : ℂ) ^ 2 * w χ * hdiv.symm
  rw [Finset.mul_sum] at hscale
  simp_rw [hrow] at hscale
  change ∑ χ, w χ * b χ ^ 2 * ((n / χ.degreeNat : ℕ) : ℤ) = (k : ℤ) * c ^ 2
  apply Int.cast_injective (α := ℂ)
  push_cast
  exact hscale

end Erdos1160

/-- info: 'Erdos1160.character_class_square_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.character_class_square_moment
