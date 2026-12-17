module

public import Erdos1160.HigmanSimsCommonSecondPlane
import all Erdos1160.HigmanSimsRankOneMixedSpace

/-!
# Recover a common first factor from the binary square law
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

local notation "𝔽₂" => ZMod 2

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G]
variable {W : P.Witness G} {D : W.BinaryLeadingData}

/-- With two output coordinates, the square law leaves a common first factor on
every low-rank pencil and the full independent family in the first table. -/
theorem commonFirst_of_low_square (J : ∀ t, W.BinaryScalarJacobiData D t)
    (hlow : ∀ ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3), IsSingleOrPairMixedProjection P ℓ →
      Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range ≤ 1)
    (ht : 2 ≤ P.layout.layerSize 3)
    (S : SimsBinaryLayer P 1 → SimsBinaryLayer P 2) (ρ : SimsBinaryLayer P 2 → SimsBinaryLayer P 3)
    (hzero : ρ 0 = 0) (hsq : ∀ x y t, ρ (D.pairing x y) t =
      (J t).action y (S x) + (J t).action x (D.pairing x y)) :
    (∃ (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1)) (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3),
      α ≠ 0 ∧ Function.Surjective B ∧ ∀ t x y, (J t).action x y = α x * B y t) ∧
      HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (P.layout.layerSize 3) := by
  obtain ⟨hr, hp⟩ := mixed_scalar_le_one J hlow
  apply (decomposable_or_two_of_rankOneMixed J (by omega) hr hp).resolve_right
  rintro ⟨⟨b, A, hb, hs, hf⟩, _⟩
  let i : Fin (P.layout.layerSize 3) := ⟨0, by omega⟩
  let j : Fin (P.layout.layerSize 3) := ⟨1, by omega⟩
  exact commonSecond_false_of_square J b A hb hs hf (i := i) (j := j) (by simp [i, j]) S ρ hzero hsq

end Erdos1160.Higman.SimsOuterProfile.Witness

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.commonFirst_of_low_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.commonFirst_of_low_square
