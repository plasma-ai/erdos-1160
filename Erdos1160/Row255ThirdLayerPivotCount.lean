module

public import Erdos1160.HigmanNoncentralThirdLayerEffective
public import Erdos1160.Row255ThirdLayerPivotArithmetic
public import Erdos1160.ThirdLayerLargePivotSum
public import Erdos1160.ThirdLayerRankOnePivotSum

@[expose] public section

set_option autoImplicit false
set_option exponentiation.threshold 1201876

open scoped BigOperators

namespace Erdos1160.Higman

private theorem sum_le_pow_add_of_card {I : Type*} [Fintype I] (f : I → ℕ) {b e : ℕ}
    (hI : Fintype.card I ≤ 2 ^ b) (hf : ∀ i, f i ≤ 2 ^ e) :
    ∑ i, f i ≤ 2 ^ (b + e) := by
  calc
    _ ≤ ∑ _i : I, 2 ^ e := Finset.sum_le_sum fun i _ => hf i
    _ = Fintype.card I * 2 ^ e := by simp
    _ ≤ 2 ^ b * 2 ^ e := Nat.mul_le_mul_right _ hI
    _ = _ := (Nat.pow_add _ _ _).symm

private theorem card_finSubtype_le_two_pow_eight {m : ℕ} {P : Fin m → Prop}
    [Fintype {x // P x}] (hm : m ≤ 256) : Fintype.card {x // P x} ≤ 2 ^ 8 := by
  calc
    _ ≤ Fintype.card (Fin m) := Fintype.card_le_of_injective
      (Subtype.val : {x // P x} → Fin m) Subtype.val_injective
    _ = m := Fintype.card_fin _
    _ ≤ _ := hm

private theorem rankOneThirdLayerPairing_count_row255_le :
    gWith HasRankOneThirdLayerPairing (2 ^ 255) ≤ 2 ^ 1201641 := by
  classical
  refine (gWith_rankOneThirdLayerPairing_le_all_pivot_profiles 255).trans ?_
  have hI : Fintype.card (ThirdLayerRankOnePivotGeneratorRank 255) ≤ 2 ^ 8 :=
    card_finSubtype_le_two_pow_eight le_rfl
  exact sum_le_pow_add_of_card _ (b := 8) (e := 1201633) hI
    (fun a => rankOnePivotProduct_row255_le a.val a.property)

private theorem largeThirdLayerPairing_count_row255_le :
    gWith HasLargeThirdLayerPairing (2 ^ 255) ≤ 2 ^ 1201875 := by
  classical
  refine (gWith_largeThirdLayerPairing_le_all_pivot_profiles 255).trans ?_
  have hI : Fintype.card (ThirdLayerPivotGeneratorRank 255) ≤ 2 ^ 8 :=
    card_finSubtype_le_two_pow_eight le_rfl
  refine sum_le_pow_add_of_card _ (b := 8) (e := 1201867) hI (fun d => ?_)
  let k := 255 - d.val.val - 1
  have hD : Fintype.card (ThirdLayerLargeRank d.val.val k) ≤ 2 ^ 8 :=
    card_finSubtype_le_two_pow_eight (Nat.succ_le_of_lt d.val.isLt)
  refine sum_le_pow_add_of_card _ (b := 8) (e := 1201859) hD (fun r => ?_)
  let r' : Fin 256 := ⟨r.val.val, r.val.isLt.trans_le (Nat.succ_le_of_lt d.val.isLt)⟩
  exact largePivotProduct_row255_le d.val r' r.property.1 r.property.2

/-- At order `2^255`, the noncentral second layer with third layer of order two
uses at most 1201876 bits of the finite count budget. -/
theorem noncentralSecondLayerAndThirdLayerOrderTwo_count_row255_le :
    gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ 255) ≤ 2 ^ 1201876 := by
  let Q (b : Bool) (G : FiniteGrp.{0}) : Prop :=
    if b then HasLargeThirdLayerPairing G else HasRankOneThirdLayerPairing G
  have hcover := gWith_le_sum_of_order_cover Q (P := HasNoncentralSecondLayerAndThirdLayerOrderTwo)
    (n := 2 ^ 255) (fun _ _ h => by
      rcases thirdLayerPairing_large_or_rankOne h.1 h.2 with hlarge | hone
      · exact ⟨true, hlarge⟩
      · exact ⟨false, hone⟩)
  rw [Fintype.sum_bool] at hcover
  have hrankOne : gWith HasRankOneThirdLayerPairing (2 ^ 255) ≤ 2 ^ 1201875 :=
    rankOneThirdLayerPairing_count_row255_le.trans
      (Nat.pow_le_pow_right (by decide) (by decide : 1201641 ≤ 1201875))
  calc
    _ ≤ gWith HasLargeThirdLayerPairing (2 ^ 255) + gWith HasRankOneThirdLayerPairing (2 ^ 255) := hcover
    _ ≤ (2 : ℕ) ^ 1201875 + 2 ^ 1201875 :=
      Nat.add_le_add largeThirdLayerPairing_count_row255_le hrankOne
    _ = (2 : ℕ) ^ 1201875 * 2 := (Nat.mul_two _).symm
    _ = _ := (Nat.pow_succ 2 1201875).symm

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.noncentralSecondLayerAndThirdLayerOrderTwo_count_row255_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.noncentralSecondLayerAndThirdLayerOrderTwo_count_row255_le
