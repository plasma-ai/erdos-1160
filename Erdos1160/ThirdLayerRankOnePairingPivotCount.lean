module

public import Erdos1160.HigmanRankOneIntrinsicCount
public import Erdos1160.ThirdLayerRankOnePivots
public import Erdos1160.HigmanThirdLayerRankOnePivotCount

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

/-- A group of this rank has a rank-one chart with some alternating form parameter. -/
theorem exists_rankOneThirdLayerPivotChart_of_pairing {G : FiniteGrp.{0}} {d k : ℕ}
    (hG : IsPGroup 2 G)
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d + 1)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (hP : HasRankOneThirdLayerPairing G) :
    ∃ (hk' : 1 ≤ k) (t : ℕ), 2 * t ≤ d ∧ ∃ C : ThirdLayerRelatorData (d + 1) k,
      RankOneThirdLayerPivotRelators hk' t C ∧ Nonempty (ThirdLayerChart C G) := by
  obtain ⟨e, c, hc, hRank⟩ := hP
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨r, _, hrk, hrank, bV, eW, h⟩ := exists_diagonalCommutatorPairing_bases c.flip hd hk
  have hr : r = 1 := hrank.trans hRank
  clear hrank hRank
  subst r
  refine ⟨hrk, exists_rankOneThirdLayerPivotChart_of_coordinates hG hrk bV.equivFun eW e c hc ?_⟩
  intro i a
  have he : bV.equivFun.symm (Pi.single i 1) = bV i := by
    apply bV.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp only [Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
  rw [he]
  exact h i a

/-- Count actual rank-one pairing groups by their pivot charts. -/
theorem gWith_rankOneThirdLayerPairing_le_pivots (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    let D := (d + 1) * (d + 2) / 2
    gWith (fun G => Group.rank G = d + 1 ∧ HasRankOneThirdLayerPairing G) (2 ^ ((k + 1) + (d + 1))) ≤
      (d + 1) * (2 ^ k * (2 ^ (k + 1) *
        ((D ^ (k - 1) * 2 ^ ((k - 1) * (D - (k - 1)))) * 2 ^ (2 * (D - d.choose 2))))) := by
  dsimp only
  let n := 2 ^ ((k + 1) + (d + 1))
  let P (G : FiniteGrp.{0}) := Group.rank G = d + 1 ∧ HasRankOneThirdLayerPairing G
  let Q (t : Fin (d + 1)) := HasRankOneThirdLayerPivotChart (d + 1) hk t.val
  let D := (d + 1) * (d + 2) / 2
  let B := 2 ^ k * (2 ^ (k + 1) *
    ((D ^ (k - 1) * 2 ^ ((k - 1) * (D - (k - 1)))) * 2 ^ (2 * (D - d.choose 2))))
  have hcover (G : FiniteGrp.{0}) (hcard : Nat.card G = n) (hP : P G) : ∃ t, Q t G := by
    obtain ⟨hRank, e, c, hc, hr⟩ := hP
    have hP3 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
    obtain ⟨hd, hk'⟩ := thirdLayer_dimensions_of_rank_order hcard hRank hP3
    obtain ⟨_, t, ht, C, hC, hchart⟩ :=
      exists_rankOneThirdLayerPivotChart_of_pairing (IsPGroup.of_card hcard) hd hk' ⟨e, c, hc, hr⟩
    exact ⟨⟨t, by omega⟩, C, hC, hchart⟩
  calc
    _ ≤ ∑ t, gWith (Q t) n := gWith_le_sum_of_order_cover Q hcover
    _ ≤ ∑ _t : Fin (d + 1), B := Finset.sum_le_sum fun t _ => by
      simpa only [Q, n, B, D, Nat.add_sub_cancel] using
        (gWith_rankOneThirdLayerPivotChart_le (d := d + 1) hk t.val)
    _ = _ := by simp [B, D]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_rankOneThirdLayerPairing_le_pivots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_rankOneThirdLayerPairing_le_pivots
