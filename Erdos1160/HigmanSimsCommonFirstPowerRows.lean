module

public import Erdos1160.HigmanSimsBinaryPowerRows
public import Erdos1160.HigmanSimsCommonFirstJointKey
import Erdos1160.HigmanSimsCurrentCodeBudget

/-!
# Power rows in a chart with a common first-layer mixed functional
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

namespace SimsOuterProfile.Witness

variable {G : Type*} [Group G] [Finite G] {W : P.Witness G} {D : W.BinaryLeadingData}

/-- The mixed factor on the second layer is the square map. It also determines
the projection of every first-layer square from the leading pairing. -/
theorem commonFirst_square_eq (J : ∀ t, W.BinaryScalarJacobiData D t)
    (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1))
    (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (hf : ∀ t x y, (J t).action x y = α x * B y t)
    (u : SimsBinaryLayer P 1) (hu : α u = 1) (S : SimsBinaryLayer P 1 → SimsBinaryLayer P 2)
    (ρ : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (hsq : ∀ x y t, ρ (D.pairing x y) t = (J t).action y (S x) + (J t).action x (D.pairing x y)) :
    ρ = B ∧ ∀ x, B (S x) = if α x = 0 then B (D.pairing u x) else 0 := by
  have bits (z : 𝔽₂) : z = 0 ∨ z = 1 := (by decide : ∀ z : 𝔽₂, z = 0 ∨ z = 1) z
  have hdiag (x) (hx : α x = 1) : B (S x) = 0 := by
    funext t
    have h := hsq x x t
    simpa only [hf, D.alternating, map_zero, Pi.zero_apply, hx, one_mul, add_zero] using h.symm
  have hactive (x y) (hx : α x = 1) : ρ (D.pairing x y) = B (D.pairing x y) := by
    funext t
    simpa only [hf, hx, hdiag x hx, Pi.zero_apply, mul_zero, one_mul, zero_add] using hsq x y t
  have hpair (x y) : ρ (D.pairing x y) = B (D.pairing x y) := by
    obtain hx | hx := bits (α x)
    · obtain hy | hy := bits (α y)
      · funext t
        have hj := (J t).jacobi x y u
        simp only [hf, hu, hx, hy, one_mul, zero_mul, add_zero] at hj
        simpa only [hf, hx, hy, zero_mul, zero_add, hj] using hsq x y t
      · rw [D.pairing_swap y x]
        exact hactive y x hy
    · exact hactive x y hx
  have he : ρ = B := by
    apply (Pi.basisFun 𝔽₂ _).ext
    intro p
    rw [← D.pivot p]
    exact hpair _ _
  refine ⟨he, fun x => ?_⟩
  by_cases hx : α x = 0
  · funext t
    have h := hsq x u t
    rw [he, hf, hf, hu, hx, one_mul, zero_mul, add_zero, D.pairing_swap u x] at h
    simpa only [ite_eq_left hx] using h.symm
  · rw [ite_eq_right hx]
    exact hdiag x ((bits _).resolve_left hx)

/-- Both successor power blocks are constrained in the original stored rows.
The second block is fixed outright, and each first row lies in a prescribed
fibre of the second-layer factor. -/
theorem commonFirst_storedPowerRows [Group.IsNilpotent G] (J : ∀ t, W.BinaryScalarJacobiData D t)
    (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1))
    (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (hf : ∀ t x y, (J t).action x y = α x * B y t) (u : SimsBinaryLayer P 1) (hu : α u = 1)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) :
    (∀ p, B (W.binaryPowerBlock 1 p) =
      if α (Pi.basisFun 𝔽₂ _ p) = 0 then B (D.pairing u (Pi.basisFun 𝔽₂ _ p)) else 0) ∧
    ∀ q, W.binaryPowerBlock 2 q = B (Pi.basisFun 𝔽₂ _ q) := by
  obtain ⟨S, ρ, hs, hfirst, hsecond⟩ := W.exists_storedBinarySquareRelation D J h₁ h₂ h₃
  obtain ⟨rfl, hp⟩ := commonFirst_square_eq J α B hf u hu S ρ hs
  exact ⟨fun p => (congrArg ρ (hfirst p)).symm.trans (hp _), fun q => (hsecond q).symm⟩

end SimsOuterProfile.Witness

/-- An adjacent pair of power blocks with fixed first-row projections and
prescribed second rows. -/
abbrev SimsCommonFirstPowerBlocks (P : SimsOuterProfile m d c)
    (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3)
    (f : Fin (P.layout.layerSize 1) → SimsBinaryLayer P 3) :=
  {x : (Fin (P.layout.layerSize 1) → SimsBinaryLayer P 2) ×
      (Fin (P.layout.layerSize 2) → SimsBinaryLayer P 3) //
    (∀ p, B (x.1 p) = f p) ∧ ∀ q, x.2 q = B (Pi.basisFun 𝔽₂ _ q)}

/-- At fixed leading table and mixed factors each first mark costs only the
dimension of the kernel of the surjective second factor. -/
theorem card_simsCommonFirstPowerBlocks_le (P : SimsOuterProfile m d c)
    (B : SimsBinaryLayer P 2 →ₗ[𝔽₂] SimsBinaryLayer P 3) (hB : Function.Surjective B)
    (f : Fin (P.layout.layerSize 1) → SimsBinaryLayer P 3) :
    Nat.card (SimsCommonFirstPowerBlocks P B f) ≤ 2 ^ ((P.layout.layerSize 2 - P.layout.layerSize 3) * d) := by
  let M := SimsCommonFirstPowerBlocks P B f
  have hinj : Function.Injective (fun x : M => ((), x.val.1)) := by
    intro x y he
    apply Subtype.ext
    exact Prod.ext (congrArg Prod.snd he) (funext fun q => (x.property.2 q).trans (y.property.2 q).symm)
  have h := card_simsCurrentCode_le_of_kernelDifferences B.toAddMonoidHom (fun _ : M => ())
    (fun x => x.val.1) hinj (by
      intro x y _ q
      change B (x.val.1 q - y.val.1 q) = 0
      rw [map_sub, x.property.1, y.property.1, sub_self])
  have hd := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB, finrank_top] at hd
  simp only [SimsBinaryLayer, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  change P.layout.layerSize 3 + Module.finrank 𝔽₂ B.ker = P.layout.layerSize 2 at hd
  have hker : Nat.card B.toAddMonoidHom.ker = 2 ^ (P.layout.layerSize 2 - P.layout.layerSize 3) := by
    change Nat.card B.ker = _
    rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod]
    congr 1
    omega
  exact h.trans_eq (by rw [hker, Nat.card_fin, P.2.1.property, ← pow_mul]; simp)

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.commonFirst_storedPowerRows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.commonFirst_storedPowerRows

/--
info: 'Erdos1160.Higman.card_simsCommonFirstPowerBlocks_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsCommonFirstPowerBlocks_le
