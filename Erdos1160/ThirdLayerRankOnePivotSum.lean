module

public import Erdos1160.ThirdLayerRankOnePairingPivotCount
public import Erdos1160.ThirdLayerLargePairingEffective

@[expose] public section

set_option autoImplicit false

open scoped BigOperators


namespace Erdos1160.Higman

/-- Positive top and lower dimensions for the rank-one pairing. -/
abbrev ThirdLayerRankOnePivotGeneratorRank (n : ℕ) :=
  {a : Fin (n + 1) // a.val + 3 ≤ n}

/-- Sum the rank-one pivot bound over the possible generating ranks. -/
theorem gWith_rankOneThirdLayerPairing_le_all_pivot_profiles (n : ℕ) :
    gWith HasRankOneThirdLayerPairing (2 ^ n) ≤
      ∑ a : ThirdLayerRankOnePivotGeneratorRank n,
        let d := a.val.val + 1
        let k := n - d - 1
        let D := d * (d + 1) / 2
        d * (2 ^ k * (2 ^ (k + 1) *
          ((D ^ (k - 1) * 2 ^ ((k - 1) * (D - (k - 1)))) * 2 ^ (2 * (D - a.val.val.choose 2))))) := by
  classical
  let Q (a : ThirdLayerRankOnePivotGeneratorRank n) (G : FiniteGrp.{0}) :=
    Group.rank G = a.val.val + 1 ∧ HasRankOneThirdLayerPairing G
  have hcover (G : FiniteGrp.{0}) (hcard : Nat.card G = 2 ^ n)
      (hP : HasRankOneThirdLayerPairing G) : ∃ a, Q a G := by
    obtain ⟨e, c, hc, hr⟩ := hP
    have hP3 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
    have hdn := thirdLayer_rank_succ_le_of_order hcard hP3
    let d := Group.rank G
    let k := n - d - 1
    have he : (k + 1) + d = n := by dsimp [k, d]; omega
    have hcard' : Nat.card G = 2 ^ ((k + 1) + d) := by rw [he, hcard]
    obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_rank_order hcard' (rfl : Group.rank G = d) hP3
    obtain ⟨_, hrd, hrk, _⟩ := has_diagonalJacobiChart_of_pairing hd hk e c hc
    rw [hr] at hrd hrk
    have ha : d - 1 + 3 ≤ n := by omega
    exact ⟨⟨⟨d - 1, by omega⟩, ha⟩, by change d = d - 1 + 1; omega, e, c, hc, hr⟩
  refine (gWith_le_sum_of_order_cover Q hcover).trans (Finset.sum_le_sum fun a _ => ?_)
  let k := n - (a.val.val + 1) - 1
  have hk : 1 ≤ k := by have := a.property; dsimp [k]; omega
  have he : (k + 1) + (a.val.val + 1) = n := by have := a.property; dsimp [k]; omega
  simpa only [he] using gWith_rankOneThirdLayerPairing_le_pivots a.val.val hk

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_rankOneThirdLayerPairing_le_all_pivot_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_rankOneThirdLayerPairing_le_all_pivot_profiles
