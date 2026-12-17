module

public import Erdos1160.HigmanRankOneIntrinsicCount
public import Erdos1160.Order128ThirdLayerNontrivial
public import Erdos1160.OrderOneHundredTwentyEightActiveBits
public import Erdos1160.OrderOneHundredTwentyEightRankFive
public import Erdos1160.RankFiveThirdLayerChartCount

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The rank-five count at order 128

When the Frattini subgroup is noncentral, its next layer is an
involution. The commutator pairing has rank one because the intermediate
space has dimension one. Changing each passive lift gives the normalized
chart counted separately from the central Frattini groups.
-/

@[expose] public section

open CategoryTheory Finset Subgroup
open scoped commutatorElement

namespace Erdos1160

open Higman

private theorem order128_rankFive_noncentral_frattini_le :
    gWith (fun G => Group.rank G = 5 ∧ ¬ frattini G ≤ center G) 128 ≤ 3072 := by
  apply gWith_rankFive_normalized_thirdLayer_le
  rintro G hG ⟨hr, hNC⟩
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 7) hG
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hnc : ¬ R ≤ center G := hNC ∘ (fun h => (exponentTwoLayer_top_eq_frattini hp).ge.trans h)
  have hKle : Nat.card K ≤ 2 := order128_rankFive_nextLayer_card_le hG hr
  have hK : Nat.card K = 2 := by
    by_contra hn
    have hpos : 0 < Nat.card K := Nat.card_pos
    have hbot := K.eq_bot_of_card_eq (show Nat.card K = 1 by omega)
    apply hnc
    intro x hx
    apply mem_center_iff.mpr
    intro y
    have hc : ⁅x, y⁆ ∈ K := mem_sup_left (commutator_mem_commutator hx (mem_top y))
    rw [hbot, mem_bot] at hc
    exact (commutatorElement_eq_one_iff_mul_comm.mp hc).symm
  have hG' : Nat.card G = 2 ^ ((1 + 1) + 5) := hG
  obtain ⟨hd, hw⟩ := thirdLayer_dimensions_of_rank_order hG' hr hK
  have hpair : HasRankOneThirdLayerPairing G := by
    rcases thirdLayerPairing_large_or_rankOne hK hnc with ⟨e, c, hc, hlarge⟩ | hone
    · let W := ExponentTwoLayerSpace R
      let : Finite W := finite_exponentTwoLayerSpace R
      let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
      have hle : Module.finrank (ZMod 2) c.flip.range ≤ Module.finrank (ZMod 2) W := by
        simpa only [Module.finrank_linearMap_self] using c.flip.range.finrank_le
      exact ((by decide : ¬ 2 ≤ 1) (hlarge.trans (hle.trans_eq (show
        Module.finrank (ZMod 2) W = 1 from hw)))).elim
    · exact hone
  obtain ⟨_, t, ht, c, hc, ⟨q⟩⟩ := exists_rankOneThirdLayerChart_of_pairing (d := 4) (k := 1) hd hw hpair
  obtain ⟨c', q', hc', hz, hcross⟩ := rankFive_normalize_active_commutators q hc
  have hzne : q'.z ≠ 1 := hz.symm ▸ thirdLayerChart_rankFive_z_ne_one q hG
  obtain ⟨hhead,hlead⟩ := rankFive_active_leading_bits q' hc' hzne
  refine ⟨t, c', ht, hc', ⟨hhead, ?_⟩, ⟨q'⟩⟩
  intro j hj
  apply Prod.ext
  · funext i
    rw [Subsingleton.elim i 0]
    exact hlead j (by exact hj)
  · exact hcross j (by exact hj)

/-- At most 45854 classes of groups of order 128 have generator rank five. -/
theorem g_one_hundred_twenty_eight_rank_five_le :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 5) 128 ≤ 45854 := by
  let A (G : FiniteGrp.{0}) := Group.rank G = 5 ∧ frattini G ≤ center G
  let B (G : FiniteGrp.{0}) := Group.rank G = 5 ∧ ¬ frattini G ≤ center G
  have h := gWith_le_sum_of_order_cover (fun b : Bool => if b then A else B)
    (P := fun G : FiniteGrp.{0} => Group.rank G = 5) (n := 128) (by
      intro G _ hr
      by_cases hc : frattini G ≤ center G
      · exact ⟨true, hr, hc⟩
      · exact ⟨false, hr, hc⟩)
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false] at h
  exact h.trans (Nat.add_le_add order128_rankFive_central_frattini_le
    order128_rankFive_noncentral_frattini_le)

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_rank_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_twenty_eight_rank_five_le
