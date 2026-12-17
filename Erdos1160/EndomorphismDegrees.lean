module

public import Erdos1160.PrimeDegreeBasics

/-!
# Degree restrictions from the endomorphism representation

For an irreducible character of degree d, the number d² - 1 is a sum
of degrees of nonprincipal irreducible characters with repetitions allowed.
-/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

variable {G : Type} [Group G] [Fintype G]

private theorem character_multiplicity {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (χ : Irr G) :
    ∃ m : ℕ, ClassFunction.cfInner ρ.classFunction χ.toClassFunction = (m : ℂ) := by
  classical
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨N, _, hN⟩ := χ.exists_simple'
  let σ := Representation.ofModule' (k := ℂ) (G := G) N
  refine ⟨Module.finrank ℂ (Representation.IntertwiningMap σ ρ), ?_⟩
  rw [ClassFunction.cfInner_def, Fintype.card_eq_nat_card, hN]
  refine Eq.trans ?_ (Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ ρ)
  congr 1
  apply sum_congr rfl
  intro g _
  rw [Representation.classFunction_apply, MonoidAlgebra.moduleCharacter_eq_ofModule'_character,
    Representation.char_inv]

/-- The endomorphism representation has one copy of the trivial representation. -/
theorem endomorphism_degrees (χ : Irr G) :
    ∃ m : Irr G → ℕ, m Irr.one = 1 ∧ ∑ ψ, m ψ * ψ.degreeNat = χ.degreeNat ^ 2 := by
  classical
  obtain ⟨N, _, hN⟩ := χ.exists_simple'
  let σ := Representation.ofModule' (k := ℂ) (G := G) N
  let ρ := Representation.linHom σ σ
  choose m hm using character_multiplicity (G := G) (V := ↥N →ₗ[ℂ] ↥N) ρ
  have hχ (g : G) : σ.character g = χ g := by
    change σ.character g = χ.toClassFunction g
    rw [hN, MonoidAlgebra.moduleCharacter_eq_ofModule'_character]
  let F := Representation.classFunction (G := G) (V := ↥N →ₗ[ℂ] ↥N) ρ
  have hf (g : G) : F g = χ g * starRingEnd ℂ (χ g) := by
    unfold F
    rw [Representation.classFunction_apply, Representation.char_linHom,
      Representation.char_inv, hχ, mul_comm]
  change ∀ ψ, ClassFunction.cfInner F ψ.toClassFunction = (m ψ : ℂ) at hm
  refine ⟨m, ?_, ?_⟩
  · have h : (m Irr.one : ℂ) = 1 := by
      have he := Irr.cfInner_eq χ χ
      rw [ite_eq_left rfl] at he
      rw [← hm, ← he]
      rw [ClassFunction.cfInner_def, ClassFunction.cfInner_def]
      congr 1
      apply sum_congr rfl
      intro g _
      rw [hf]
      change χ g * _ * starRingEnd ℂ ((Irr.one : Irr G) g) = χ g * _
      rw [Irr.one_apply, map_one, mul_one]
      rfl
    exact_mod_cast h
  · have h := congrArg (fun f : ClassFunction G => f 1)
      (ClassFunction.eq_sum_cfInner_smul F)
    simp only [hf, ClassFunction.sum_apply, ClassFunction.smul_apply, hm, smul_eq_mul,
      Irr.coe_apply, Irr.degreeNat_spec, map_natCast] at h
    rw [sq]
    exact_mod_cast h.symm

end Erdos1160.CharacterRows
