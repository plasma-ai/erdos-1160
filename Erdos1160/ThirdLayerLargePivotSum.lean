module

public import Erdos1160.ThirdLayerLargePairingPivotCount
public import Erdos1160.ThirdLayerLargePairingEffective

@[expose] public section

set_option autoImplicit false

open scoped BigOperators


namespace Erdos1160.Higman

/-- The rank classes of groups with third exponent-two layer of order two. -/
abbrev ThirdLayerPivotGeneratorRank (n : ℕ) :=
  {d : Fin (n + 1) // d.val + 1 ≤ n}

/-- Sum the large-pairing pivot bound over the possible generating ranks. -/
theorem gWith_largeThirdLayerPairing_le_all_pivot_profiles (n : ℕ) :
    gWith HasLargeThirdLayerPairing (2 ^ n) ≤
      ∑ d : ThirdLayerPivotGeneratorRank n,
        let k := n - d.val.val - 1
        let D := d.val.val * (d.val.val + 1) / 2
        ∑ i : ThirdLayerLargeRank d.val.val k,
          2 ^ (i.val.val * D - (d.val.val.choose 3 - (d.val.val - i.val.val).choose 3)) *
            ((D ^ (k - i.val.val) * 2 ^ ((k - i.val.val) * (D - (k - i.val.val)))) *
              (2 ^ D * 2 ^ k)) := by
  classical
  let Q (d : ThirdLayerPivotGeneratorRank n) (G : FiniteGrp.{0}) :=
    Group.rank G = d.val.val ∧ HasLargeThirdLayerPairing G
  have hcover (G : FiniteGrp.{0}) (hcard : Nat.card G = 2 ^ n)
      (hP : HasLargeThirdLayerPairing G) : ∃ d, Q d G := by
    obtain ⟨e, c, hc, hr⟩ := hP
    have hP3 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
    have h := thirdLayer_rank_succ_le_of_order hcard hP3
    exact ⟨⟨⟨Group.rank G, by omega⟩, h⟩, rfl, e, c, hc, hr⟩
  refine (gWith_le_sum_of_order_cover Q hcover).trans (Finset.sum_le_sum fun d _ => ?_)
  have he : (n - d.val.val - 1 + 1) + d.val.val = n := by have := d.property; omega
  simpa only [he] using gWith_largeThirdLayerPairing_le_pivot_sum d.val.val (n - d.val.val - 1)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_largeThirdLayerPairing_le_all_pivot_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_largeThirdLayerPairing_le_all_pivot_profiles
