module

public import Erdos1160.External.Burnside.Burnside

/-! # Trace of the sum over conjugates on a simple module -/

@[expose] public section

open Finset LinearMap MonoidAlgebra

namespace Erdos1160.CharacterRows

variable {G : Type*} [Group G] [Fintype G]

private theorem conjugate_sum_central (x : G) :
    (∑ g : G, MonoidAlgebra.single (g * x * g⁻¹) (1 : ℂ)) ∈
      Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  classical
  rw [MonoidAlgebra.mem_center_iff]
  intro y h
  have he := Equiv.sum_comp (Equiv.mulLeft h)
    (fun g => MonoidAlgebra.single (g * x * g⁻¹) (1 : ℂ))
  conv_lhs => rw [← he]
  simp [Finsupp.single_apply, ← mul_assoc]
  simp [mul_assoc]

/-- Summing over all conjugates, counted with multiplicity, acts by a scalar.
Taking traces before and after multiplication by a second element gives the identity. -/
theorem schur_conjugate_sum (χ : Irr G) (x y : G) :
    (χ.degreeNat : ℂ) * ∑ g : G, χ (g * x * g⁻¹ * y) = Nat.card G * χ x * χ y := by
  classical
  obtain ⟨N, hN, hχ⟩ := χ.exists_simple'
  let ρ := Representation.ofModule' (k := ℂ) (G := G) N
  let A := ∑ g : G, MonoidAlgebra.single (g * x * g⁻¹) (1 : ℂ)
  have hA : A ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := conjugate_sum_central x
  let c := MonoidAlgebra.centralScalarHom N ⟨A, hA⟩
  have hρ (z : G) : χ z = trace ℂ N (ρ z) := by
    have h := congrArg (fun φ : ClassFunction G => φ z) hχ
    simpa [ρ, MonoidAlgebra.moduleCharacter_apply, MonoidAlgebra.ofModule'_eq_actionEnd] using h
  have hsum : ∑ g : G, ρ (g * x * g⁻¹) = c • (LinearMap.id : N →ₗ[ℂ] N) := by
    change _ = MonoidAlgebra.centralScalarHom N ⟨A, hA⟩ • _
    rw [← MonoidAlgebra.restrictScalars_centralAction]
    symm
    refine LinearMap.ext fun z => Subtype.ext ?_
    rw [LinearMap.restrictScalars_apply, MonoidAlgebra.centralAction_coe, LinearMap.sum_apply,
      AddSubmonoidClass.coe_finsetSum]
    unfold A
    rw [sum_mul]
    apply sum_congr rfl
    intro g _
    change _ = ((Representation.ofModule' (k := ℂ) (G := G) N _ z : N) : MonoidAlgebra ℂ G)
    rw [MonoidAlgebra.ofModule'_eq_actionEnd, MonoidAlgebra.actionEnd_apply, Submodule.coe_smul,
      smul_eq_mul]
  have hmul (z : G) : ∑ g : G, χ (g * x * g⁻¹ * z) = c * χ z := by
    simp_rw [hρ, map_mul ρ _ z]
    rw [← map_sum, ← sum_mul, hsum, smul_mul_assoc]
    change trace ℂ N (c • ((1 : Module.End ℂ N) * ρ z)) = _
    rw [one_mul, map_smul, smul_eq_mul]
  have he := hmul 1
  have hinv (g : G) : χ (g * x * g⁻¹) = χ x := χ.toClassFunction.conj_apply x g
  simp only [mul_one, hinv, sum_const, card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
    Irr.degreeNat_spec] at he
  rw [hmul, ← mul_assoc, mul_comm _ c, ← he]

/-- An algebraic integer whose multiple by a positive integer is rational
integral is itself an integer. -/
theorem int_dvd_of_integral_mul {u : ℤ} {v : ℕ} (hv : 0 < v) {z : ℂ}
    (hz : IsIntegral ℤ z) (he : (u : ℂ) = v * z) : (v : ℤ) ∣ u := by
  let q := (u : ℚ) / v
  have hq : (q : ℂ) = z := by
    unfold q
    push_cast
    rw [div_eq_iff (by exact_mod_cast hv.ne' : (v : ℂ) ≠ 0), he, mul_comm]
  have hi : IsIntegral ℤ q := by
    have hinj : Function.Injective ((Rat.castHom ℂ).toIntAlgHom : ℚ →ₐ[ℤ] ℂ) :=
      fun _ _ h => Rat.cast_injective (α := ℂ) h
    apply (isIntegral_algHom_iff ((Rat.castHom ℂ).toIntAlgHom : ℚ →ₐ[ℤ] ℂ) hinj).mp
    change IsIntegral ℤ (q : ℂ)
    rwa [hq]
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff ℚ).mp inferInstance hi
  have ha' : (a : ℚ) = q := by rw [← ha]; simp [algebraMap_int_eq]
  have h : (u : ℚ) = (v : ℚ) * a := by
    rw [mul_comm]
    exact (div_eq_iff (by exact_mod_cast hv.ne' : (v : ℚ) ≠ 0)).mp ha'.symm
  exact ⟨a, by exact_mod_cast h⟩

end Erdos1160.CharacterRows
