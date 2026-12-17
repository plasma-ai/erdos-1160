module

public import Erdos1160.HigmanCyclicThirdLayerFourLargeRank
public import Erdos1160.HigmanCyclicThirdLayerFourRankOne
public import Erdos1160.HigmanCyclicThirdLayerFourRankTwo
public import Erdos1160.HigmanCyclicThirdLayerCountedCharts

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Every central cyclic order-four third layer with noncentral second
layer admits one of the counted charts. -/
theorem centralCyclicThirdLayerOrderFour_chart_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n)
    (h : HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour G) :
    HasCyclicOrderFourCountedChart n G := by
  rcases centralCyclicThirdLayerOrderFour_cover h with h | h | h
  · obtain ⟨d, k, hdk, hc⟩ := exists_largeRankCyclicThirdLayerChart_of_order hG h
    exact ⟨d, k, hdk, Or.inl hc⟩
  · obtain ⟨d, k, hdk, hc⟩ := exists_lowRankCyclicThirdLayerChart_of_rankTwo hG h
    exact ⟨d, k, hdk, Or.inr hc⟩
  · obtain ⟨d, k, hdk, hc⟩ := exists_lowRankCyclicThirdLayerChart_of_rankOne hG h
    exact ⟨d, k, hdk, Or.inr hc⟩

/-- The complete cyclic order-four contribution fits the effective bound
when the second layer is noncentral. -/
theorem gWith_noncentralSecondLayerAndCentralCyclicThirdLayerOrderFour_le_effective
    (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 9) := by
  have h := gWith_le_of_order_cover (P := HasNoncentralSecondLayerAndCentralCyclicThirdLayerOrderFour)
    (Q := HasCyclicOrderFourCountedChart n)
    (n := 2 ^ n) (fun _ hG hp => centralCyclicThirdLayerOrderFour_chart_cover hG hp)
  exact (Nat.cast_le.mpr h).trans (gWith_cyclicOrderFourCountedChart_le_effective n hn)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralCyclicThirdLayerOrderFour_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralCyclicThirdLayerOrderFour_le_effective
