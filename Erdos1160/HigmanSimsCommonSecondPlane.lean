module

public import Erdos1160.HigmanSimsMixedProjectionUnion
import Mathlib.Tactic.LinearCombination

/-!
# The determinant identity and square obstruction for a common second functional
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

namespace SimsOuterProfile.Witness

variable {G : Type*} [Group G] [Finite G] {W : P.Witness G} {D : W.BinaryLeadingData}

/-- Two independent output coordinates determine the scalar first bracket as
the determinant of the two first-layer coordinate functionals. -/
theorem commonSecond_pairing_eq_det (J : ∀ t, W.BinaryScalarJacobiData D t)
    (b : Module.Dual 𝔽₂ (SimsBinaryLayer P 2)) (A : SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (hb : b ≠ 0) (hs : Function.Surjective A) (hf : ∀ t x y, (J t).action x y = A x t * b y)
    {i j : Fin (P.layout.layerSize 3)} (hij : i ≠ j) (x y : SimsBinaryLayer P 1) :
    b (D.pairing x y) = A x i * A y j + A y i * A x j := by
  obtain ⟨u, hu⟩ := hs (Pi.basisFun 𝔽₂ _ i)
  obtain ⟨v, hv⟩ := hs (Pi.basisFun 𝔽₂ _ j)
  have hui : A u i = 1 := by simp [hu, Pi.basisFun_apply]
  have huj : A u j = 0 := by simp [hu, Pi.basisFun_apply, hij.symm]
  have hvj : A v j = 1 := by simp [hv, Pi.basisFun_apply]
  have hsym : b (D.pairing v u) = b (D.pairing u v) := by
    have h := congrArg b (D.alternating (u + v))
    simp only [map_add, LinearMap.add_apply, D.alternating, map_zero, zero_add, add_zero] at h
    have htwo : (2 : 𝔽₂) = 0 := by decide
    linear_combination h - b (D.pairing u v) * htwo
  have hdet (x y) : b (D.pairing x y) = (A x i * A y j + A y i * A x j) * b (D.pairing u v) := by
    have h₁ := (J i).jacobi x y u
    have h₂ := (J j).jacobi y u v
    have h₃ := (J j).jacobi u x v
    simp only [hf, hui, huj, hvj, hsym, zero_mul, one_mul, add_zero] at h₁ h₂ h₃
    linear_combination h₁ - A x i * h₂ - A y i * h₃
  have hone : b (D.pairing u v) = 1 := by
    apply ((show ∀ k : 𝔽₂, k = 0 ∨ k = 1 by decide) _).resolve_left
    intro hzero
    apply hb
    apply (Pi.basisFun 𝔽₂ _).ext
    intro k
    have h := hdet (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.a k))) (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.b k)))
    simpa only [D.pivot, hzero, mul_zero, LinearMap.zero_apply] using h
  simpa only [hone, mul_one] using hdet x y

/-- The square commutator identity excludes a common second functional when
the mixed image has two independent coordinates. -/
theorem commonSecond_false_of_square (J : ∀ t, W.BinaryScalarJacobiData D t)
    (b : Module.Dual 𝔽₂ (SimsBinaryLayer P 2)) (A : SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (hb : b ≠ 0) (hs : Function.Surjective A) (hf : ∀ t x y, (J t).action x y = A x t * b y)
    {i j : Fin (P.layout.layerSize 3)} (hij : i ≠ j)
    (S : SimsBinaryLayer P 1 → SimsBinaryLayer P 2) (ρ : SimsBinaryLayer P 2 → SimsBinaryLayer P 3)
    (hzero : ρ 0 = 0) (hsq : ∀ x y t, ρ (D.pairing x y) t =
      (J t).action y (S x) + (J t).action x (D.pairing x y)) : False := by
  obtain ⟨u, hu⟩ := hs (Pi.basisFun 𝔽₂ _ i)
  obtain ⟨v, hv⟩ := hs (Pi.basisFun 𝔽₂ _ j)
  have hui : A u i = 1 := by simp [hu, Pi.basisFun_apply]
  have hvi : A v i = 0 := by simp [hv, Pi.basisFun_apply, hij]
  have huj : A u j = 0 := by simp [hu, Pi.basisFun_apply, hij.symm]
  have hvj : A v j = 1 := by simp [hv, Pi.basisFun_apply]
  have hvs : b (S v) = 0 := by
    have h := hsq v v j
    simpa only [D.alternating, hzero, Pi.zero_apply, hf, hvj, one_mul, map_zero, add_zero] using h.symm
  have huv : b (D.pairing u v) = 1 := by
    rw [commonSecond_pairing_eq_det J b A hb hs hf hij, hui, hvj, hvi, one_mul, zero_mul, add_zero]
  have hsym : D.pairing v u = D.pairing u v := by
    funext k
    have h := congrFun (D.alternating (u + v)) k
    simp only [map_add, LinearMap.add_apply, D.alternating, Pi.add_apply, Pi.zero_apply, zero_add, add_zero] at h
    have htwo : (2 : 𝔽₂) = 0 := by decide
    linear_combination h - D.pairing u v k * htwo
  have hx := hsq u v i
  have hy := hsq v u i
  simp only [hf, hsym, hui, hvi, huv, hvs, one_mul, zero_mul, zero_add, add_zero] at hx hy
  exact one_ne_zero (hx.symm.trans hy)

end SimsOuterProfile.Witness

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.commonSecond_false_of_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.commonSecond_false_of_square
