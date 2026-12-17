module

public import Erdos1160.HigmanCyclicThirdLayerCoordinates
public import Erdos1160.ThirdLayerCentralStructure
public import Erdos1160.ThirdLayerCommutatorIdentities
public import Erdos1160.HigmanCyclicThirdLayerChart
public import Erdos1160.HigmanJacobiRank

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman.CyclicChartAttachment

abbrev SecondLayer (G : Type*) [Group G] := exponentTwoLayer (⊤ : Subgroup G)

abbrev ThirdLayer (G : Type*) [Group G] := exponentTwoLayer (SecondLayer G)

abbrev FirstSpace (G : Type*) [Group G] := ExponentTwoLayerSpace (⊤ : Subgroup G)

abbrev SecondSpace (G : Type*) [Group G] := ExponentTwoLayerSpace (SecondLayer G)

def firstClass {G : Type*} [Group G] (x : G) : FirstSpace G :=
  Additive.ofMul (QuotientGroup.mk' ((SecondLayer G).subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)

def secondClass {G : Type*} [Group G] (a : SecondLayer G) : SecondSpace G :=
  Additive.ofMul (QuotientGroup.mk' ((ThirdLayer G).subgroupOf (SecondLayer G)) a)

def secondCommutator {G : Type*} [Group G] (x y : G) : SecondLayer G :=
  ⟨⁅x, y⁆, ambient_commutator_mem_second x y⟩

def cyclicFourEven (a : ZMod 2) : ZMod 4 := (2 * a.val : ℕ)

theorem cyclicFourEven_injective : Function.Injective cyclicFourEven := by
  decide +kernel

theorem cyclicFourEven_add : ∀ a b, cyclicFourEven (a + b) = cyclicFourEven a + cyclicFourEven b := by
  decide +kernel

def cyclicActionValue {G : Type*} [Group G]
    (e : ThirdLayer G ≃* Multiplicative (ZMod 4)) (a : ZMod 2) : G :=
  e.symm (Multiplicative.ofAdd (cyclicFourEven a))

theorem cyclicActionValue_injective {G : Type*} [Group G]
    (e : ThirdLayer G ≃* Multiplicative (ZMod 4)) : Function.Injective (cyclicActionValue e) :=
  Subtype.val_injective.comp (e.symm.injective.comp (Multiplicative.ofAdd.injective.comp cyclicFourEven_injective))

theorem cyclicActionValue_add {G : Type*} [Group G]
    (e : ThirdLayer G ≃* Multiplicative (ZMod 4)) (a b : ZMod 2) :
    cyclicActionValue e (a + b) = cyclicActionValue e a * cyclicActionValue e b := by
  unfold cyclicActionValue
  rw [cyclicFourEven_add]
  exact ((ThirdLayer G).subtype.comp e.symm.toMonoidHom).map_mul _ _

theorem cyclicActionValue_zero {G : Type*} [Group G]
    (e : ThirdLayer G ≃* Multiplicative (ZMod 4)) : cyclicActionValue e 0 = 1 :=
  ((ThirdLayer G).subtype.comp e.symm.toMonoidHom).map_one

theorem cyclicGenerator_pow {G : Type*} [Group G]
    (e : ThirdLayer G ≃* Multiplicative (ZMod 4)) (z : ThirdLayer G)
    (hz : e z = Multiplicative.ofAdd 1) (a : ZMod 4) :
    (z : G) ^ a.val = (e.symm (Multiplicative.ofAdd a) : G) := by
  have he : z = e.symm (Multiplicative.ofAdd 1) := e.injective (hz.trans (e.apply_symm_apply _).symm)
  change ((z ^ a.val : ThirdLayer G) : G) = _
  simpa only [he] using congrArg (fun u : ThirdLayer G => (u : G)) (cyclic_coordinate_pow e a)

theorem cyclicGenerator_action_pow {G : Type*} [Group G]
    (e : ThirdLayer G ≃* Multiplicative (ZMod 4)) (z : ThirdLayer G)
    (hz : e z = Multiplicative.ofAdd 1) (a : ZMod 2) :
    (z : G) ^ (2 * a.val) = cyclicActionValue e a := by
  have ha := a.val_lt
  simpa only [cyclicActionValue, cyclicFourEven, ZMod.val_natCast_of_lt (show 2 * a.val < 4 by omega)] using
    cyclicGenerator_pow e z hz (cyclicFourEven a)

end Erdos1160.Higman.CyclicChartAttachment
