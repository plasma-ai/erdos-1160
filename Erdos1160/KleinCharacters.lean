module

public import Erdos1160.EndomorphismDegrees
public import Erdos1160.KleinDegrees
import all Erdos1160.EndomorphismDegrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conjugation and inner products on the involution section -/

@[expose] public section

open Finset Erdos1160.CharacterRows

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G]

theorem conjugate_character (χ : Irr G) :
    ∃ ψ : Irr G, ∀ g : G, ψ g = starRingEnd ℂ (χ g) := by
  classical
  obtain ⟨N, _, hN⟩ := χ.exists_simple'
  let σ := Representation.ofModule' (k := ℂ) (G := G) N
  let F := σ.dual.classFunction
  have hf (g : G) : F g = starRingEnd ℂ (χ g) := by
    unfold F
    rw [Representation.classFunction_apply, Representation.char_dual, Representation.char_inv]
    change starRingEnd ℂ (σ.character g) = starRingEnd ℂ (χ.toClassFunction g)
    rw [hN, MonoidAlgebra.moduleCharacter_eq_ofModule'_character]
  choose m hm using character_multiplicity σ.dual
  change ∀ ψ, ClassFunction.cfInner F ψ.toClassFunction = (m ψ : ℂ) at hm
  have hn : ClassFunction.cfInner F F = 1 := by
    have h := Irr.cfInner_eq χ χ
    rw [ite_eq_left rfl] at h
    rw [← h]
    rw [ClassFunction.cfInner_def, ClassFunction.cfInner_def]
    congr 1
    apply sum_congr rfl
    intro g _
    rw [hf, starRingEnd_self_apply, mul_comm]
    rfl
  have hs : ∑ ψ, m ψ * m ψ = 1 := by
    conv_lhs at hn => arg 2; rw [ClassFunction.eq_sum_cfInner_smul F]
    rw [ClassFunction.cfInner_sum_right] at hn
    simp only [ClassFunction.cfInner_smul_right, hm, map_natCast] at hn
    exact_mod_cast hn
  obtain ⟨ψ, hψ⟩ : ∃ ψ, m ψ ≠ 0 := by
    by_contra! h
    simp [h] at hs
  have he : m ψ = 1 := by
    have h := (single_le_sum (f := fun i => m i * m i) (fun i _ => Nat.zero_le _)
      (mem_univ ψ)).trans_eq hs
    have hp := Nat.pos_of_ne_zero hψ
    nlinarith
  have hz (x : Irr G) (hx : x ≠ ψ) : m x = 0 := by
    have h := (sum_le_sum_of_subset (f := fun i => m i * m i)
      (subset_univ ({x, ψ} : Finset (Irr G)))).trans_eq hs
    rw [sum_pair hx, he] at h
    nlinarith
  refine ⟨ψ, fun g => ?_⟩
  rw [← hf, ClassFunction.eq_sum_cfInner_smul F, ClassFunction.sum_apply, sum_eq_single ψ]
  · simp [hm, he]
  · intro x _ hx
    simp [hm, hz x hx]
  · simp

theorem product_integral (b : Irr G → ℤ) (χ ψ : Irr G) :
    ∃ z : ℤ, ∑ g : G, starRingEnd ℂ (χ g) * ψ g * starRingEnd ℂ (column b g) =
      (Nat.card G : ℂ) * z := by
  classical
  obtain ⟨N, _, hN⟩ := χ.exists_simple'
  obtain ⟨M, _, hM⟩ := ψ.exists_simple'
  let σ := Representation.ofModule' (k := ℂ) (G := G) N
  let τ := Representation.ofModule' (k := ℂ) (G := G) M
  let ρ := Representation.linHom σ τ
  choose m hm using character_multiplicity (G := G) (V := ↥N →ₗ[ℂ] ↥M) ρ
  let F := Representation.classFunction (G := G) (V := ↥N →ₗ[ℂ] ↥M) ρ
  have hf (g : G) : starRingEnd ℂ (χ g) * ψ g = F g := by
    change starRingEnd ℂ (χ.toClassFunction g) * ψ.toClassFunction g = _
    unfold F
    rw [Representation.classFunction_apply, Representation.char_linHom, Representation.char_inv,
      hN, hM, MonoidAlgebra.moduleCharacter_eq_ofModule'_character,
      MonoidAlgebra.moduleCharacter_eq_ofModule'_character]
  change ∀ η, ClassFunction.cfInner F η.toClassFunction = (m η : ℂ) at hm
  refine ⟨∑ η, (m η : ℤ) * b η, ?_⟩
  simp_rw [hf]
  rw [ClassFunction.eq_sum_cfInner_smul F]
  simp only [ClassFunction.sum_apply, ClassFunction.smul_apply, hm, smul_eq_mul,
    Irr.coe_apply, sum_mul, mul_assoc, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro η _
  rw [← mul_sum, column_sum]
  ring

end Erdos1160.Klein
