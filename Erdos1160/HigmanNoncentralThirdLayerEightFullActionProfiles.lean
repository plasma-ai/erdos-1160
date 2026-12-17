module

public import Erdos1160.NoncentralThirdLayerFullActionPairing
public import Erdos1160.HigmanCentralElementaryThirdLayerFourTail

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

/-- The third layer has order eight and its central part is the fourth
layer of order two. -/
def HasNoncentralThirdLayerOrderEightFullAction (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let L := exponentTwoLayer K
  Nat.card K = 8 ∧ Nat.card L = 2 ∧ K ⊓ center G ≤ L

/-- A group in the full-action profile has the verified elementary
order-four profile in its quotient by the fourth layer. -/
theorem noncentralThirdLayerOrderEightFullAction_quotient_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ (n + 1)) (h : HasNoncentralThirdLayerOrderEightFullAction G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let L := exponentTwoLayer K
    Nat.card (G ⧸ L) = 2 ^ n ∧
      HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderFour (FiniteGrp.of (G ⧸ L)) := by
  dsimp only
  obtain ⟨hK, hL, hfix⟩ := h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let L := exponentTwoLayer K
  have hnc : ¬ K ≤ center G := by
    intro hc
    have hKL : K ≤ L := fun _ hx => hfix ⟨hx, hc hx⟩
    have he := Subgroup.card_le_of_le hKL
    rw [hK, hL] at he
    omega
  have hcard := L.card_mul_index
  rw [hL, hG, pow_succ'] at hcard
  have he : L.index = 2 ^ n := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcard
  exact ⟨he, quotient_by_fourthLayer_of_noncentral_thirdLayer_order_eight hK hL hnc⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.noncentralThirdLayerOrderEightFullAction_quotient_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.noncentralThirdLayerOrderEightFullAction_quotient_cover
