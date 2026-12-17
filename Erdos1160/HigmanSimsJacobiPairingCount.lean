module

public import Erdos1160.HigmanSimsJacobiBasisChange
public import Erdos1160.HigmanJacobiPivotAffineCount

/-!
# Count alternating pairings with a fixed scalar Jacobi action
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]

/-- The alternating pairings with the scalar Jacobi equation and specified
values at the chosen pivot pairs. -/
abbrev SimsScalarJacobiPairingFibre {r : ℕ} (Θ : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂)
    (x y : Fin r → V) (z : Fin r → W) :=
  {β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W // LinearMap.IsAlt β ∧
    (∀ x y u, Θ x (β y u) + Θ y (β u x) + Θ u (β x y) = 0) ∧
    ∀ i, β (x i) (y i) = z i}

/-- The change of basis depends only on the scalar action. It sends each
qualifying pairing to the same diagonal affine fibre and retains every
specified pivot value. -/
theorem card_simsScalarJacobiPairingFibre_le [FiniteDimensional 𝔽₂ V] [FiniteDimensional 𝔽₂ W]
    {d k r : ℕ} (Θ : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂)
    (hd : Module.finrank 𝔽₂ V = d) (hk : Module.finrank 𝔽₂ W = k)
    (x y : Fin r → V) (z : Fin r → W) (hz : LinearIndependent 𝔽₂ z) :
    let a := Module.finrank 𝔽₂ Θ.range
    Nat.card (SimsScalarJacobiPairingFibre Θ x y z) ≤
      2 ^ (k * (d.choose 2 - r) - (d.choose 3 - (d - a).choose 3 - a * r)) := by
  classical
  intro a
  let A := SimsScalarJacobiPairingFibre Θ x y z
  by_cases hA : Nonempty A
  · obtain ⟨b₀⟩ := hA
    obtain ⟨a', haD, haK, ha, bV, eW, hT⟩ := exists_simsJacobiBasisChange Θ hd hk x y z hz
    let p (i : Fin r) := simsJacobiPairCoordinates bV (x i) (y i)
    let F := {T : Idx d → Fin k → 𝔽₂ // (∀ j, T ⟨(j, j), le_rfl⟩ = 0) ∧
      jacobiCoefficientMap (diagonalCommutatorPairing haK) T = 0 ∧
      jacobiPivotEvaluation p T = fun i => eW (z i)}
    let encode (b : A) : F := by
      obtain ⟨hdiag, hker, _, heval⟩ := hT b.val b.property.1 b.property.2.1 b.property.2.2
      exact ⟨simsJacobiTable b.val bV eW, hdiag, LinearMap.mem_ker.mp hker, funext heval⟩
    have hencode : Function.Injective encode := by
      intro b b' he
      apply Subtype.ext
      exact simsJacobiTable_injOn bV eW b.property.1 b'.property.1 (congrArg Subtype.val he)
    have hp : LinearIndependent 𝔽₂ p :=
      (hT b₀.val b₀.property.1 b₀.property.2.1 b₀.property.2.2).2.2.1
    have hcount := card_diagonalJacobi_zeroDiagonal_pivot_fibre_le haD haK p hp
      (fun i j => simsJacobiPairCoordinates_diag bV (x i) (y i) j) (fun i => eW (z i))
    exact (Nat.card_le_card_of_injective encode hencode).trans (by simpa only [ha] using hcount)
  · let : IsEmpty A := not_nonempty_iff.mp hA
    exact (Nat.card_of_isEmpty (α := A)).trans_le (Nat.zero_le _)

end Erdos1160.Higman
