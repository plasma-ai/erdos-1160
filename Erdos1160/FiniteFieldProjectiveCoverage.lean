module

public import Erdos1160.FiniteFieldProjectiveCatalogue

import Mathlib.Algebra.CharP.Algebra

/-!
# Coverage of projective representations over arbitrary finite fields
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

/-- An isomorphism of fields induces an isomorphism of projective groups in every dimension. -/
noncomputable def projectiveSpecialLinearEquivOfFieldEquiv (r : ℕ)
    {F K : Type*} [Field F] [Field K] (e : F ≃+* K) : PSL(r+1, F) ≃* PSL(r+1, K) := by
  let forward : SL(r+1, F) →* SL(r+1, K) := Matrix.SpecialLinearGroup.map e.toRingHom
  let backward : SL(r+1, K) →* SL(r+1, F) := Matrix.SpecialLinearGroup.map e.symm.toRingHom
  let t : SL(r+1, F) ≃* SL(r+1, K) :=
    { forward with
      invFun := backward
      left_inv := fun A => by
        apply Subtype.ext
        ext i j
        exact e.symm_apply_apply (A i j)
      right_inv := fun A => by
        apply Subtype.ext
        ext i j
        exact e.apply_symm_apply (A i j) }
  exact QuotientGroup.congr _ _ t (Subgroup.map_center_eq t)

/-- Representations over any finite field give entries in the canonical catalogue. -/
theorem hasSmallFieldProjectiveRepresentation_of_injective (E : FiniteGrp.{0}) (F : Type*) [Field F] [Finite F]
    (r : ℕ) (hF : Nat.card F ≤ Nat.card E) (hr : r < Nat.card E) (hT : Nat.card PSL(r+1, F) ≤ (Nat.card E)^2)
    (f : E →* PSL(r+1, F)) (hf : Function.Injective f) : HasSmallFieldProjectiveRepresentation E := by
  classical
  let := Fintype.ofFinite F
  have hp : IsPrimePow (Nat.card F) := by rw [Nat.card_eq_fintype_card]; exact FiniteField.isPrimePow_card F
  let q := Nat.card F - 2
  have hq : q+2 = Nat.card F := Nat.sub_add_cancel hp.two_le
  have hprime : IsPrimePow (q+2) := hq ▸ hp
  let K := projectiveCoefficientField q
  let := Fintype.ofFinite K
  have hcard : Nat.card K = Nat.card F := (card_projectiveCoefficientField hprime).trans hq
  let e := FiniteField.ringEquivOfCardEq
    (show Fintype.card F = Fintype.card K by simpa only [← Nat.card_eq_fintype_card] using hcard.symm)
  let u := projectiveSpecialLinearEquivOfFieldEquiv r e
  exact ⟨q, r, hprime, hq ▸ hF, hr, (Nat.card_congr u.toEquiv) ▸ hT, u.toMonoidHom.comp f, u.injective.comp hf⟩

/-- Every finite field with at least four elements supplies its natural rank-two simple group. -/
theorem hasSmallFieldProjectiveRepresentation_psl_two (F : Type) [Field F] [Finite F] (hF : 4 ≤ Nat.card F) :
    HasSmallFieldProjectiveRepresentation (FiniteGrp.of PSL(2, F)) := by
  let q := Nat.card F
  let d := Nat.card PSL(2, F)
  have hcard := card_projective_linear_two_mul_denominator F
  change d*(1+q%2) = q*(q^2-1) at hcard
  have hq : 4 ≤ q := hF
  have hp : 16 ≤ q^2 := Nat.pow_le_pow_left hq 2
  have hlo := Nat.mul_le_mul_left q (show 2 ≤ q^2-1 by omega)
  have hhi := Nat.mul_le_mul_left d (show 1+q%2 ≤ 2 by omega)
  have hle : q ≤ d := by omega
  refine hasSmallFieldProjectiveRepresentation_of_injective _ F 1 hle (by change 1 < d; omega) ?_
    (MonoidHom.id PSL(2, F)) Function.injective_id
  · change d ≤ d^2
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left d (show 1 ≤ d by omega)

/-- A proper extension field of prime characteristic cannot be any residue ring over the integers. -/
theorem galoisField_not_ringEquiv_zmod {p e : ℕ} [hp : Fact p.Prime] (he : 2 ≤ e) (n : ℕ) :
    ¬ Nonempty (GaloisField p e ≃+* ZMod n) := by
  rintro ⟨u⟩
  have hc : CharP (ZMod n) p := charP_of_injective_ringHom (f := u.toRingHom) u.injective p
  have hchar : p = n := CharP.eq (ZMod n) hc (ZMod.charP n)
  have hcard := Nat.card_congr u.toEquiv
  rw [Nat.card_zmod, GaloisField.card p e (by omega)] at hcard
  have hlt := Nat.pow_lt_pow_right hp.out.one_lt (show 1 < e by omega)
  rw [pow_one] at hlt
  omega

/-- The catalogue has simple groups of unbounded order over proper extension fields. -/
theorem exists_large_simple_square_field_projective (B : ℕ) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, B < p ∧
      let S := FiniteGrp.of PSL(2, GaloisField p 2)
      B < Nat.card S ∧ IsSimpleGroup S ∧ HasSmallFieldProjectiveRepresentation S ∧
        ∀ n, ¬ Nonempty (GaloisField p 2 ≃+* ZMod n) := by
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max (B+1) 5)
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p 2
  have hF : Nat.card F = p^2 := GaloisField.card p 2 (by decide)
  have hple : p ≤ p^2 := Nat.le_self_pow (by decide) p
  have hf : 4 ≤ Nat.card F := by omega
  let S := FiniteGrp.of PSL(2, F)
  have hcard := card_projective_linear_two_mul_denominator F
  change Nat.card S * (1+Nat.card F%2) = Nat.card F*((Nat.card F)^2-1) at hcard
  have hsq : 16 ≤ (Nat.card F)^2 := Nat.pow_le_pow_left hf 2
  have h1 := Nat.mul_le_mul_left (Nat.card F) (show 2 ≤ (Nat.card F)^2-1 by omega)
  have h2 := Nat.mul_le_mul_left (Nat.card S) (show 1+Nat.card F%2 ≤ 2 by omega)
  exact ⟨p, inferInstance, by omega, by change B < Nat.card S; omega, Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hf,
    hasSmallFieldProjectiveRepresentation_psl_two F hf, galoisField_not_ringEquiv_zmod (p := p) (by decide)⟩

end Erdos1160
