module

public import Erdos1160.Order1024RankFiveRankTwoCenterEight
import all Erdos1160.Order1024RankFiveRankTwoCenterEight
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Rank-three and rank-four Frattini kernels of order 32 with center of order eight
-/

@[expose] public section

set_option autoImplicit false

open Subgroup GroupExtension

namespace Erdos1160

/-- The remaining generator ranks for the nonabelian kernel with center of order eight. -/
def RankFiveHigherRankCenterEightFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ (Group.rank (frattini P) = 3 ∨ Group.rank (frattini P) = 4) ∧
    Nat.card (center (frattini P)) = 8

/-- The first twelve models have a central element with nontrivial square. -/
def higherRankCenterEightChart : Fin 21 → Fin 95 :=
  ![9, 14, 15, 16, 17, 18, 43, 60, 70, 73, 75, 81, 10, 11, 22, 28, 56, 59, 78, 42, 47]

abbrev HigherRankCenterEightModel (i : Fin 21) := OrderThirtyTwoRankModel (higherRankCenterEightChart i)

private instance centerEightChartFintype (j : Fin 95) : Fintype (OrderThirtyTwoRankModel j) :=
  inferInstanceAs (Fintype (Fin 16 × ZMod 2))

private instance centerEightChartDecidableEq (j : Fin 95) : DecidableEq (OrderThirtyTwoRankModel j) :=
  inferInstanceAs (DecidableEq (Fin 16 × ZMod 2))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem centerEightChart_indices (j : Fin 95) :
    ((orderThirtyTwoRankChart j).rank = 3 ∨ (orderThirtyTwoRankChart j).rank = 4) →
      ((orderThirtyTwoRankChart j).rank ≤ 3 ∨ (orderThirtyTwoRankChart j).rank = 4 ∧
        (orderThirtyTwoRankChart j).parent = 7) → orderThirtyTwoRankCenterSize j = 8 → ∃ i, j = higherRankCenterEightChart i := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem centerEightChart_arithmetic (i : Fin 21) :
    let j := higherRankCenterEightChart i
    (orderThirtyTwoRankChart j).rank = (if i = 6 ∨ 19 ≤ i.val then 4 else 3) ∧
      orderThirtyTwoRankCenterSize j = 8 ∧
      (i.val < 12 ↔ ∃ z : OrderThirtyTwoRankModel j, z ∈ center _ ∧ z ^ 2 ≠ 1) := by
  fin_cases i <;> decide +kernel

/-- The chart metadata gives the actual rank and center of the model. -/
theorem higherRankCenterEightChart_properties (i : Fin 21) :
    let N := HigherRankCenterEightModel i
    Nat.card N = 32 ∧ Group.rank N = (if i = 6 ∨ 19 ≤ i.val then 4 else 3) ∧
      Nat.card (center N) = 8 ∧ (i.val < 12 ↔ ∃ z : center N, (z : N) ^ 2 ≠ 1) := by
  let j := higherRankCenterEightChart i
  obtain ⟨hr, hz, hsq⟩ := centerEightChart_arithmetic i
  refine ⟨(Nat.card_congr (orderThirtyTwoRankEquiv j)).trans (Nat.card_fin 32),
    (orderThirtyTwoRankModel_rank j).trans hr, (card_center_orderThirtyTwoRankModel j).trans hz, ?_⟩
  constructor
  · intro hi
    obtain ⟨z, hz, hne⟩ := hsq.mp hi
    exact ⟨⟨z, hz⟩, hne⟩
  · rintro ⟨z, hne⟩
    exact hsq.mpr ⟨z, z.property, hne⟩

/-- The twenty-one displayed models cover the actual Frattini subgroup. -/
theorem higherRankCenterEight_frattini_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (h : RankFiveHigherRankCenterEightFrattini P) :
    ∃ i : Fin 21, Nonempty (frattini P ≃* HigherRankCenterEightModel i) := by
  obtain ⟨hr, hd, hz⟩ := h
  have hN := rankFive_frattini_order P hP hr
  obtain ⟨j, hj, hparent, ⟨e⟩⟩ := order_thirty_two_low_rank_chart_cover (frattini P) hN (by omega)
  have hc : orderThirtyTwoRankCenterSize j = 8 := by
    rw [← card_center_orderThirtyTwoRankModel, ← Nat.card_congr (centerCongr e).toEquiv]
    exact hz
  obtain ⟨i, hi⟩ := centerEightChart_indices j (by rwa [hj]) hparent hc
  exact ⟨i, hi ▸ ⟨e⟩⟩

/-- A central element with nontrivial square is preserved under changing the kernel model. -/
theorem centerEight_chart_large_center_square {K : Type} [Group K] {i : Fin 21}
    (e : K ≃* HigherRankCenterEightModel i) :
    (∃ z : center K, (z : K) ^ 2 ≠ 1) ↔ i.val < 12 := by
  rw [(higherRankCenterEightChart_properties i).2.2.2]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨centerCongr e z, ?_⟩
    change (e (z : K)) ^ 2 ≠ 1
    intro h
    apply hz
    apply e.injective
    simpa only [map_pow, map_one] using h
  · rintro ⟨z, hz⟩
    refine ⟨centerCongr e.symm z, ?_⟩
    change (e.symm (z : HigherRankCenterEightModel i)) ^ 2 ≠ 1
    intro h
    apply hz
    apply e.symm.injective
    simpa only [map_pow, map_one] using h

/-- Transfer from the kernel model to an actual extension of the binary rank-five quotient. -/
theorem higherRankCenterEight_extension_of_chart {P : FiniteGrp.{0}} (hP : Nat.card P = 1024)
    (hr : Group.rank P = 5) {i : Fin 21} (e : frattini P ≃* HigherRankCenterEightModel i) :
    Nonempty (GroupExtension (HigherRankCenterEightModel i) P (Multiplicative (Fin 5 → ZMod 2))) := by
  obtain ⟨q⟩ := frattini_binary_coordinates (IsPGroup.of_card (n := 10) hP)
  let q' : (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2) := by
    rw [← hr]
    exact q
  exact ⟨changeKernel e.symm (extensionOfQuotient (frattini P) q')⟩

end Erdos1160
