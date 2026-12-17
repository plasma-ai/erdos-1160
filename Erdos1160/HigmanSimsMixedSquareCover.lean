module

public import Erdos1160.HigmanSimsLowMixedSquare
public import Erdos1160.HigmanSimsBinarySquareRelation
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The binary square law removes the common-second term from the mixed-rank count
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

namespace SimsOuterProfile.Witness

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] {W : P.Witness G} {D : W.BinaryLeadingData}

/-- A surjective common-second factorization cannot occur on an actual binary
third layer with two or more marks. -/
theorem not_commonSecond_binary (J : ∀ t, W.BinaryScalarJacobiData D t)
    (ht : 2 ≤ P.layout.layerSize 3) (h₃ : ∀ j, P.radixExponent 3 j = 1) :
    ¬ ∃ (b : Module.Dual 𝔽₂ (SimsBinaryLayer P 2)) (A : SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 3),
      b ≠ 0 ∧ Function.Surjective A ∧ ∀ t x y, (J t).action x y = A x t * b y := by
  rintro ⟨b, A, hb, hs, hf⟩
  obtain ⟨S, ρ, hr, _⟩ := W.exists_binarySquareRelation D J h₃
  let i : Fin (P.layout.layerSize 3) := ⟨0, by omega⟩
  let j : Fin (P.layout.layerSize 3) := ⟨1, by omega⟩
  exact commonSecond_false_of_square J b A hb hs hf (i := i) (j := j) (by simp [i, j]) S ρ (map_zero ρ) hr

/-- Every actual low-rank mixed pencil at third rank at least two has a common
first functional and one independent decomposable form per third mark. -/
theorem commonFirst_of_low_binary (J : ∀ t, W.BinaryScalarJacobiData D t)
    (hlow : ∀ ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3), IsSingleOrPairMixedProjection P ℓ →
      Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range ≤ 1)
    (ht : 2 ≤ P.layout.layerSize 3) (h₃ : ∀ j, P.radixExponent 3 j = 1) :
    (∃ (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1)) (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3),
      α ≠ 0 ∧ Function.Surjective B ∧ ∀ t x y, (J t).action x y = α x * B y t) ∧
      HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (P.layout.layerSize 3) := by
  obtain ⟨S, ρ, hr, _⟩ := W.exists_binarySquareRelation D J h₃
  exact commonFirst_of_low_square J hlow ht S ρ (map_zero ρ) hr

theorem HasLowMixedProjections.commonFirst_binary (h : W.HasLowMixedProjections)
    (ht : 2 ≤ P.layout.layerSize 3) (h₃ : ∀ j, P.radixExponent 3 j = 1) : W.HasCommonFirstMixedKey := by
  obtain ⟨D, J, hJ⟩ := h
  obtain ⟨⟨α, B, _, _, hf⟩, hA⟩ := commonFirst_of_low_binary J hJ ht h₃
  exact hasCommonFirstMixedKey_of_factor J α B hf hA

end SimsOuterProfile.Witness

/-- All profiles with two or more third marks share the higher-rank and common-first
terms. This count also applies when the third layer is nonterminal. -/
theorem gWith_simsMixedSquareOuterProfile_le {R : Type*} [Group R] [Finite R] (V : P.Witness R)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.layout.layerSize 3) :
    let r := P.layout.layerSize 2
    let t := P.layout.layerSize 3
    let power := simsPowerArrayExponent P.layout P.radixExponent c
    gWith (fun G => Nonempty (P.Witness G)) (2 ^ m) ≤
      (t + t.choose 2) * (∑ a ∈ Finset.Icc 2 (min d r),
        2 ^ (power + ((t - 1) * Nat.card P.sites.Mixed + V.jacobiBracketExponent a))) +
      2 ^ (power + V.decomposableMixedBracketExponent t (P.coreSize + r * t)) := by
  let K : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun G => ∃ W : P.Witness G, W.HasHighMixedProjection, fun G => ∃ W : P.Witness G, W.HasCommonFirstMixedKey]
  have hcover := gWith_le_sum_of_order_cover K (P := fun G => Nonempty (P.Witness G)) (n := 2 ^ m) (by
    rintro G hG ⟨W⟩
    let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    have h₃ := W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl
    have he : P.height 3 = P.layout.layerSize 3 := by
      change (∑ j, P.radixExponent (2 + 1) j) = _
      simp [h₃]
    rcases W.high_or_low_mixedProjection h₁ h₂ (he ▸ ht) with h | h
    · exact ⟨0, W, h⟩
    · exact ⟨1, W, h.commonFirst_binary ht h₃⟩)
  rw [Fin.sum_univ_two] at hcover
  exact hcover.trans (Nat.add_le_add (gWith_simsHighMixedProjectionOuterProfile_le V h₂)
    (gWith_simsCommonFirstMixedKeyOuterProfile_le V h₂))

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsMixedSquareOuterProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsMixedSquareOuterProfile_le
