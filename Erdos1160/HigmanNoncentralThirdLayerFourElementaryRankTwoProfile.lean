module

public import Erdos1160.HigmanNoncentralThirdLayerFourProjection
public import Erdos1160.NoncentralElementaryThirdLayerFourForm

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- The noncentral elementary order-four profile whose lower alternating form
has rank two. -/
def HasNoncentralElementaryThirdLayerOrderFourRankTwo (G : FiniteGrp.{0}) : Prop :=
  let R := SecondLayer G
  let K := ThirdLayer G
  let L := FourthLayer G
  let W := SecondSpace G
  Nat.card K = 4 ∧ ¬ K ≤ center G ∧ (∀ z ∈ K, z ^ 2 = 1) ∧
    ∃ (e : L.subgroupOf R ≃* Multiplicative (ZMod 2)) (B : LinearMap.BilinForm (ZMod 2) W)
      (hmem : ∀ r s : R, ⁅r, s⁆ ∈ L.subgroupOf R),
      B.IsAlt ∧
      (∀ r s : R, B (secondClass r) (secondClass s) = (e ⟨⁅r, s⁆, hmem r s⟩).toAdd) ∧
      Module.finrank (ZMod 2) B.range = 2

end Erdos1160.Higman
