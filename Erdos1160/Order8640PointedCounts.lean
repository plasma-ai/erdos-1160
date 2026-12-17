module

public import Erdos1160.Order8640PointedModels
public import Erdos1160.WeightedCosetInvolutionBound
public import Erdos1160.WeightedCosetWordBounds
public import Erdos1160.Order8640FiveOvergroups
import Erdos1160.OrderTwoHundredFortyRestricted
import Erdos1160.OrderFiveHundredForty

/-! # The order-8640 simple groups with a maximal subgroup of index 16 or 36 -/

@[expose] public section

open Subgroup Equiv Erdos1160.WeightedCosets
namespace Erdos1160.Order8640

def Pointed (d : ℕ) (G : FiniteGrp.{0}) := IsSimpleGroup G ∧ ¬ Group.IsSolvable G ∧
  ∃ (P : Sylow 5 G) (H : Subgroup G), IsCoatom H ∧ normalizer (P : Set G) ≤ H ∧ H.index = d

private def table240 : ℕ → ℕ
  | 0 => 1
  | 1 => 15
  | 2 => 465
  | 3 => 10576
  | 4 => 271215
  | 5 => 6621330
  | 6 => 164868542
  | 7 => 4072571745
  | _ => 0

theorem pointed36_count :
    gWith (Pointed 36) 8640 ≤ 105970413324290221366085213376821760 := by
  classical
  let I (A : FiniteGrp.{0}) := Word (Rows240.Mark A) 7
  let (A : FiniteGrp.{0}) : Finite (I A) := finite_word _ _
  let J (A : FiniteGrp.{0}) (w : I A) :=
    actionRange A (Option (Space (Rows240.row A) (decode 7 w))) 36
  have hc (A : FiniteGrp.{0}) (hA : Nat.card A = 240) : Nat.card (I A) ≤ 4072571745 :=
    (card_word_le _ width240 (card_rows240 A hA) 7).trans
      (cost_le_table width240 table240 7 (by decide) (by decide +kernel))
  have ht : Nat.card (Involutions 36) ≤ 36494410645223834692096 :=
    (card_involution_le _).trans_eq (by decide +kernel)
  have h := count (Pointed 36) I J hc ht (by decide : 2 ∣ 8640) (by
    intro G hG hh
    obtain ⟨hs,hn,P,H,hm,hN,hi⟩ := hh
    let : IsSimpleGroup G := hs
    have hsize := H.card_mul_index
    rw [hG,hi] at hsize
    have hH : Nat.card H = 240 := by omega
    refine ⟨hs,H,hH,hm,?_⟩
    intro A m
    have hA : Nat.card A = 240 := (Nat.card_congr m.toEquiv).trans hH
    exact pointed_model P (five_structure hG hn P).1 H hm.1 hN m hi (by decide : 5*7+1 = 36)
      _ (Rows240.row A) (Rows240.covers A hA))
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ g_two_hundred_forty_le_713))

private def table540 : ℕ → ℕ
  | 0 => 1
  | 1 => 135
  | 2 => 20385
  | 3 => 18122436855
  | _ => 0

theorem pointed16_count :
    gWith (Pointed 16) 8640 ≤ 48342790894821358535208000 := by
  classical
  let I (A : FiniteGrp.{0}) := Word (Rows540.Mark A) 3
  let (A : FiniteGrp.{0}) : Finite (I A) := finite_word _ _
  let J (A : FiniteGrp.{0}) (w : I A) :=
    actionRange A (Option (Space (Rows540.row A) (decode 3 w))) 16
  have hc (A : FiniteGrp.{0}) (hA : Nat.card A = 540) : Nat.card (I A) ≤ 18122436855 :=
    (card_word_le _ width540 (card_rows540 A hA) 3).trans
      (cost_le_table width540 table540 3 (by decide) (by decide +kernel))
  have ht : Nat.card (Involutions 16) ≤ 46206736 :=
    (card_involution_le _).trans_eq (by decide +kernel)
  have h := count (Pointed 16) I J hc ht (by decide : 2 ∣ 8640) (by
    intro G hG hh
    obtain ⟨hs,hn,P,H,hm,hN,hi⟩ := hh
    let : IsSimpleGroup G := hs
    have hsize := H.card_mul_index
    rw [hG,hi] at hsize
    have hH : Nat.card H = 540 := by omega
    refine ⟨hs,H,hH,hm,?_⟩
    intro A m
    have hA : Nat.card A = 540 := (Nat.card_congr m.toEquiv).trans hH
    exact pointed_model P (five_structure hG hn P).1 H hm.1 hN m hi (by decide : 5*3+1 = 16)
      _ (Rows540.row A) (Rows540.covers A hA))
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ g_five_hundred_forty_le))

end Erdos1160.Order8640

#print axioms Erdos1160.Order8640.pointed16_count
#print axioms Erdos1160.Order8640.pointed36_count
