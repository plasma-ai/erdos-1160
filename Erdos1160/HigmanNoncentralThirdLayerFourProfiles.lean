module

public import Erdos1160.HigmanNoncentralThirdLayerFourProjection
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- The third exponent-two layer is noncentral and has order four. -/
def HasNoncentralThirdLayerOrderFour (G : FiniteGrp.{0}) : Prop :=
  Nat.card (ThirdLayer G) = 4 ∧ ¬ ThirdLayer G ≤ center G

/-- An order-four third layer is elementary abelian or cyclic. -/
theorem noncentralThirdLayerOrderFour_elementary_or_cyclic {G : FiniteGrp.{0}}
    (h : HasNoncentralThirdLayerOrderFour G) :
    (∀ a ∈ ThirdLayer G, a ^ 2 = 1) ∨ IsCyclic (ThirdLayer G) := by
  let K := ThirdLayer G
  have hcard : Nat.card K = 4 := h.1
  by_cases hs : ∀ a ∈ K, a ^ 2 = 1
  · exact Or.inl hs
  · push Not at hs
    obtain ⟨a, ha, hsq⟩ := hs
    let b : K := ⟨a, ha⟩
    have hdiv : orderOf b ∣ 4 := hcard ▸ orderOf_dvd_natCard b
    have hdiv₂ : ¬ orderOf b ∣ 2 := fun hd =>
      hsq (congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hd))
    have horder (i : Fin 5) : i.val ∣ 4 → ¬ i.val ∣ 2 → i.val = 4 := by
      revert i
      decide +kernel
    have hb : orderOf b = 4 := horder ⟨orderOf b, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdiv)⟩ hdiv hdiv₂
    exact Or.inr (isCyclic_of_orderOf_eq_card b (hb.trans hcard.symm))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.noncentralThirdLayerOrderFour_elementary_or_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.noncentralThirdLayerOrderFour_elementary_or_cyclic
