module

public import Erdos1160.PositiveRelationDrop
public import Erdos1160.ClassTwoKernelRankCount
public import Erdos1160.TwoGroupCentralSquaresThirdLayerTwo
public import Erdos1160.HigmanRankOneIntrinsicCount
import Erdos1160.ThirdLayerLargePairingPivotCount
import Erdos1160.Table255ElementarySquares
import all Erdos1160.TwoGroupCentralSquaresThirdLayerTwo

/-!
# Rank-preserving descendants of groups with Frattini subgroup of order four
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

open Higman

/-- A nontrivial normal subgroup of a finite binary group loses at least one
binary digit in its next lower exponent-two layer. -/
theorem card_exponentTwoLayer_le_half_of_card {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (R : Subgroup G) [R.Normal] {r : ℕ} (hR : Nat.card R = 2 ^ (r + 1)) :
    Nat.card (exponentTwoLayer R) ≤ 2 ^ r := by
  have hp : IsPGroup 2 (G ⧸ (⊥ : Subgroup G)) := hG.of_equiv QuotientGroup.quotientBot.symm
  obtain ⟨c, _⟩ := exists_exponentTwoLayerChain_of_pGroup (r + 1)
    (N := (⊥ : Subgroup G)) (R := R) bot_le hp ((relIndex_bot_left R).trans hR)
  rw [List.replicate_succ] at c
  let M := c.1
  have hmul := relIndex_mul_card (H := M.1.1) (K := R)
  rw [inf_eq_left.mpr M.1.2.2, M.2, hR] at hmul
  have hcard : 2 * Nat.card M.1.1 = 2 * 2 ^ r :=
    hmul.trans (pow_succ' 2 r)
  exact (card_le_of_le M.1.2.1).trans_eq (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcard)

/-- The two central families and the noncentral rank-one pairing family at
generator rank two below the order exponent. -/
def fourElementFrattiniRankCap (d : ℕ) : ℕ :=
  classTwoKernelRankBound d 2 + (d + 1) * 2 ^ d +
    d * 2 * 2 ^ (2 * d * (d + 1) / 2 - 2 * (d - 1).choose 2)

/-- The four-element Frattini bound applies to all groups of the given rank and order. -/
theorem rank_two_group_classes_fourElementFrattini_le (d : ℕ) (hd : 1 ≤ d) :
    gWith (fun G => Group.rank G = d) (2 ^ (d + 2)) ≤ fourElementFrattiniRankCap d := by
  classical
  let A (G : FiniteGrp.{0}) := HasCentralElementarySquares G ∧ Group.rank G = d
  let B (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasCentralSquaresOfThirdLayerOrder 1 G
  let C (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasLargeThirdLayerPairing G
  let D (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasRankOneThirdLayerPairing G
  let P : Fin 4 → FiniteGrp.{0} → Prop := ![A, B, C, D]
  have hc : gWith (fun G => Group.rank G = d) (2 ^ (d + 2)) ≤
      ∑ i : Fin 4, gWith (P i) (2 ^ (d + 2)) := by
    apply gWith_le_sum_of_order_cover
    intro G hG hr
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    have hR : Nat.card R = 2 ^ 2 := card_exponentTwoLayer_top_of_rank_order hG hr
    have hp : IsPGroup 2 G := IsPGroup.of_card hG
    have hk : Nat.card K ≤ 2 := card_exponentTwoLayer_le_half_of_card hp R (r := 1) hR
    have hkpos : 0 < Nat.card K := Nat.card_pos
    by_cases hk1 : Nat.card K = 1
    · exact ⟨0, hasCentralElementarySquares_of_third_exponentTwoLayer_eq_bot
        (K.eq_bot_of_card_eq hk1), hr⟩
    have hk2 : Nat.card K = 2 := by omega
    by_cases hcentral : R ≤ center G
    · exact ⟨1, hr, hcentral, hk2⟩
    rcases thirdLayerPairing_large_or_rankOne hk2 hcentral with h | h
    · exact ⟨2, hr, h⟩
    · exact ⟨3, hr, h⟩
  have hA := central_elementary_square_count_rank_le d 2
  have hB := rank_centralSquares_thirdLayerTwo_classes_le d 2
  let : IsEmpty (ThirdLayerLargeRank d 1) := ⟨fun i => by
    have h1 := i.property.1
    have h2 := i.property.2
    omega⟩
  have hC : gWith C (2 ^ (d + 2)) ≤ 0 := by
    simpa only [show (1 : ℕ) + 1 = 2 by decide, add_comm 2 d, Finset.sum_of_isEmpty] using
      gWith_largeThirdLayerPairing_le_pivot_sum d 1
  have hD := gWith_rankOneThirdLayerPairing_le (d - 1) (k := 1) (by decide)
  rw [show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega] at hD
  simp only [show (1 : ℕ) + 1 = 2 by decide, pow_one, add_comm 2 d] at hD
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hB
  simp [Fin.sum_univ_succ, P] at hc
  unfold fourElementFrattiniRankCap
  exact hc.trans (by
    simpa [A, B, C, D, Nat.add_assoc] using
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hB) hC) hD)

/-- The normalized Frattini-order-four models give one starting quotient count
for every rank-preserving descendant. -/
theorem rank_two_group_classes_fourElementRoot_le (d s : ℕ) (hd : 1 ≤ d) :
    gWith (fun G => Group.rank G = d) (2 ^ (d + 2 + s)) ≤
      fourElementFrattiniRankCap d * 2 ^ (s * ((d + 1).choose 2 + d) + d * s.choose 2) := by
  simpa only [one_mul] using (rank_two_group_classes_le_positive_quotient_mul d 1 s).trans
    (Nat.mul_le_mul_right _ (rank_two_group_classes_fourElementFrattini_le d hd))

end Erdos1160

/-- info: 'Erdos1160.rank_two_group_classes_fourElementRoot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_group_classes_fourElementRoot_le
