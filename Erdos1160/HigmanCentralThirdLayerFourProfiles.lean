module

public import Erdos1160.HigmanCentralElementaryThirdLayerFourTail
public import Erdos1160.HigmanCyclicThirdLayerFourProfiles

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

/-- The second layer is noncentral and the third layer is central of
order four. -/
def HasNoncentralSecondLayerAndCentralThirdLayerOrderFour (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  ¬ R ≤ center G ∧ K ≤ center G ∧ Nat.card K = 4

/-- A central subgroup of order four is elementary abelian or cyclic. -/
theorem centralThirdLayerOrderFour_cover {G : FiniteGrp.{0}}
    (h : HasNoncentralSecondLayerAndCentralThirdLayerOrderFour G) :
    HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderFour G ∨
      HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour G := by
  obtain ⟨hncent, hcent, hcard⟩ := h
  let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
  by_cases hs : ∀ a ∈ K, a ^ 2 = 1
  · exact Or.inl ⟨hncent, hcent, hcard, hs⟩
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
    exact Or.inr ⟨hncent, hcent, hcard, isCyclic_of_orderOf_eq_card b (hb.trans hcard.symm)⟩

end Erdos1160.Higman
