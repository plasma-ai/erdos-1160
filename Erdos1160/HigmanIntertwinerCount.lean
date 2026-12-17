module

public import Erdos1160.HigmanInvariantKernelCount

/-!
# Intertwiners bound the fixed families

A fixed spanning coefficient family gives a linear intertwiner. Dropping
surjectivity lets the fixed count be bounded by a linear kernel size.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- All linear intertwiners bound the fixed spanning-family count. -/
theorem card_spanningFixedBy_le_card_intertwiners {d k : ℕ} (g : BinaryCoordinateChange d k) :
    Nat.card (MulAction.fixedBy (SpanningFamily d k) g) ≤
      Nat.card {f : (Idx d → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) //
        ∀ x, g.toAdd.2 (f x) = f (quadraticCoordinateEquiv g.toAdd.1 x)} := by
  let A := quadraticCoordinateEquiv g.toAdd.1
  let V := Idx d → ZMod 2
  let W := Fin k → ZMod 2
  let Y := {f : V →ₗ[ZMod 2] W // ∀ x, g.toAdd.2 (f x) = f (A x)}
  let : Finite (V →ₗ[ZMod 2] W) := Finite.of_injective
    (fun f : V →ₗ[ZMod 2] W => (f : V → W)) DFunLike.coe_injective
  let encode (b : MulAction.fixedBy (SpanningFamily d k) g) : Y :=
    ⟨coefficientLinearMap b.val.val,
      (smul_eq_iff_coefficient_stabilizes g b.val A (quadraticCoordinateEquiv_apply _)).mp
        b.property⟩
  have hencode : Function.Injective encode := by
    intro b c h
    apply Subtype.ext
    apply (spanningFamilyEquivSurjectiveLinearMap d k).injective
    exact Subtype.ext (congrArg (fun f : Y => f.val) h)
  exact Nat.card_le_card_of_injective encode hencode

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_spanningFixedBy_le_card_intertwiners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_spanningFixedBy_le_card_intertwiners
