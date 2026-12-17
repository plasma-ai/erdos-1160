module

public import Erdos1160.Order8640FortyModels
public import Erdos1160.WeightedCosetInvolutionBound
public import Erdos1160.WeightedCosetWordBounds
import Erdos1160.PrimeCofactor
import Erdos1160.OrderEight

/-! # The simple groups of order 8640 with a maximal subgroup of order 40 -/

@[expose] public section

open Equiv Subgroup Erdos1160.WeightedCosets
namespace Erdos1160.Order8640

def FortySmall (G : FiniteGrp.{0}) := IsSimpleGroup G ∧
  (∃ H : Subgroup G, Nat.card H = 40 ∧ IsCoatom H) ∧
  ∃ ρ : G →* Perm (Fin 27), Function.Injective ρ

def FortyFree (G : FiniteGrp.{0}) := IsSimpleGroup G ∧
  (∃ H : Subgroup G, Nat.card H = 40 ∧ IsCoatom H) ∧
  ∃ K : Subgroup G, K ≠ ⊤ ∧ K.index = 45 ∧ Nat.card K = 192

private def table27 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 9
  | 3 => 17
  | 4 => 97
  | 5 => 242
  | 6 => 1091
  | 7 => 3172
  | 8 => 12694
  | 9 => 40104
  | 10 => 150643
  | 11 => 497967
  | 12 => 1808004
  | 13 => 6125644
  | 14 => 21836791
  | 15 => 74981430
  | 16 => 264659179
  | 17 => 915389255
  | 18 => 3213734854
  | 19 => 11159355924
  | 20 => 39064502774
  | 21 => 135937232773
  | 22 => 475114823947
  | 23 => 1655225255095
  | 24 => 5780258579070
  | 25 => 20150138227419
  | 26 => 70334393701342
  | 27 => 245270898880741
  | _ => 0

set_option maxRecDepth 8192 in
theorem forty_small_count :
    gWith FortySmall 8640 ≤ 29635364028543015320517985761280 := by
  classical
  let I (A : FiniteGrp.{0}) := Word (Rows40.Mark A) 27
  let (A : FiniteGrp.{0}) : Finite (I A) := finite_word _ _
  let J (A : FiniteGrp.{0}) (w : I A) :=
    actionRange A (Space (Rows40.row A) (decode 27 w)) 27
  have hc (A : FiniteGrp.{0}) (hA : Nat.card A = 40) : Nat.card (I A) ≤ 245270898880741 := by
    have hw (j : ℕ) : Nat.card (Rows40.Mark A j) ≤ Rows40.width j := Rows40.mark_size A hA _
    exact (card_word_le _ Rows40.width hw 27).trans
      (cost_le_table Rows40.width table27 27 (by decide) (by decide +kernel))
  have ht : Nat.card (Involutions 27) ≤ 3020676745975552 :=
    (card_involution_le _).trans_eq (by decide +kernel)
  have h := count FortySmall I J hc ht (by decide : 2 ∣ 8640) (by
    intro G _ hh
    obtain ⟨hs,⟨H,hH,hm⟩,hx⟩ := hh
    let : IsSimpleGroup G := hs
    refine ⟨hs,H,hH,hm,?_⟩
    intro A m
    obtain ⟨ρ,hρ⟩ := hx
    exact forty_small_model H hH m ρ hρ)
  have h40 : g 40 ≤ 40 := g_forty_le.trans (Nat.mul_le_mul_left 8 g_eight_le_five)
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h40))

private def table45 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 9
  | 3 => 17
  | 4 => 97
  | 5 => 241
  | 6 => 1089
  | 7 => 3153
  | 8 => 12642
  | 9 => 39795
  | _ => 0

set_option maxRecDepth 8192 in
theorem forty_free_count :
    gWith FortyFree 8640 ≤ 1992052406790981906374756847858892800 := by
  classical
  let I (A : FiniteGrp.{0}) := Word (Rows40.FreeMark A) 9
  let (A : FiniteGrp.{0}) : Finite (I A) := finite_word _ _
  let J (A : FiniteGrp.{0}) (w : I A) :=
    actionRange A (Space (Rows40.freeRow A) (decode 9 w)) 45
  have hc (A : FiniteGrp.{0}) (hA : Nat.card A = 40) : Nat.card (I A) ≤ 39795 := by
    have hw (j : ℕ) : Nat.card (Rows40.FreeMark A j) ≤ Rows40.freeWidth j := Rows40.mark_size A hA _
    exact (card_word_le _ Rows40.freeWidth hw 9).trans
      (cost_le_table Rows40.freeWidth table45 9 (by decide) (by decide +kernel))
  have ht : Nat.card (Involutions 45) ≤ 1251446417132166042451788445696 :=
    (card_involution_le _).trans_eq (by decide +kernel)
  have h := count FortyFree I J hc ht (by decide : 2 ∣ 8640) (by
    intro G _ hh
    obtain ⟨hs,⟨H,hH,hm⟩,hx⟩ := hh
    let : IsSimpleGroup G := hs
    refine ⟨hs,H,hH,hm,?_⟩
    intro A m
    obtain ⟨K,hK,hi,hc⟩ := hx
    exact forty_free_model H hH m K hK hi hc)
  have h40 : g 40 ≤ 40 := g_forty_le.trans (Nat.mul_le_mul_left 8 g_eight_le_five)
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h40))

end Erdos1160.Order8640

#print axioms Erdos1160.Order8640.forty_small_count
#print axioms Erdos1160.Order8640.forty_free_count
