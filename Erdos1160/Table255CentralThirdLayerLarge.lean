module

public import Erdos1160.Table255PivotResidual
public import Erdos1160.TwoGroupCentralSquares
import all Erdos1160.Table255ProfileReduction

/-!
# Row 255 with a central second layer and third layer of order at least eight

These groups use the central presentation bound, with the third layer saving
at least three commutator coordinates at every generating rank.
-/

@[expose] public section

namespace Erdos1160

open Subgroup Higman

/-- The row-255 groups with a central second layer and third layer of order at least eight. -/
def Table255CentralThirdLayerLarge (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  R ≤ center G ∧ 8 ≤ Nat.card (exponentTwoLayer R)

private theorem centralThirdLayerLarge255_certificate :
    ∀ d : Fin 256,
      let t := 255 - d.val
      Nat.clog 2 ((t + 1) ^ (t + 1)) + (d.val * t + d.val.choose 2 * (t - 3)) ≤ 1193537 := by
  decide +kernel

/-- The actual groups with a central second layer and third layer of order at least eight
fit well below the row-255 allowance. -/
theorem centralThirdLayerLarge_count_255_le :
    gWith Table255CentralThirdLayerLarge (2 ^ 255) ≤ 2 ^ 1193553 := by
  classical
  let I := {i : Fin 256 × Fin 256 // 3 ≤ i.2.val}
  let C (i : I) (G : FiniteGrp.{0}) :=
    Group.rank G = i.val.1.val ∧ HasCentralSquaresOfThirdLayerOrder i.val.2.val G
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ 255) (P := Table255CentralThirdLayerLarge)
    (fun G hG h => by
      obtain ⟨s, hds, hs⟩ := table255_profile_exists G hG
      have h8 := h.2
      rw [hs.2] at h8
      have h3 : 3 ≤ s := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (show 2 ^ 3 ≤ 2 ^ s from h8)
      exact ⟨⟨(⟨Group.rank G, by omega⟩, ⟨s, by omega⟩), h3⟩, hs.1, h.1, hs.2⟩)
  have hI : Fintype.card I ≤ 2 ^ 16 := by
    rw [← Nat.card_eq_fintype_card]
    calc
      _ ≤ Nat.card (Fin 256 × Fin 256) := Finite.card_subtype_le _
      _ = _ := by norm_num only [Nat.card_prod, Nat.card_fin, Nat.reduceMul, Nat.reducePow]
  let B := 1193537
  have hterm (i : I) : gWith (C i) (2 ^ 255) ≤ 2 ^ B := by
    let d := i.val.1.val
    let t := 255 - d
    let s := i.val.2.val
    have hdt : d + t = 255 := Nat.add_sub_of_le (Nat.le_of_lt_succ i.val.1.isLt)
    have hc := rank_centralSquares_thirdLayer_classes_le d t s
    rw [hdt] at hc
    have hq : d * t + d.choose 2 * (t - s) ≤ d * t + d.choose 2 * (t - 3) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left i.property t)) _
    have hcert := centralThirdLayerLarge255_certificate i.val.1
    change Nat.clog 2 ((t + 1) ^ (t + 1)) + (d * t + d.choose 2 * (t - 3)) ≤ B at hcert
    calc
      _ ≤ (t + 1) ^ (t + 1) * 2 ^ (d * t + d.choose 2 * (t - s)) := hc
      _ ≤ 2 ^ Nat.clog 2 ((t + 1) ^ (t + 1)) * 2 ^ (d * t + d.choose 2 * (t - 3)) :=
        Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_right (by decide) hq)
      _ = 2 ^ (Nat.clog 2 ((t + 1) ^ (t + 1)) + (d * t + d.choose 2 * (t - 3))) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hcert
  calc
    _ ≤ ∑ i : I, gWith (C i) (2 ^ 255) := hsum
    _ ≤ ∑ _i : I, 2 ^ B := Finset.sum_le_sum fun i _ => hterm i
    _ = Fintype.card I * 2 ^ B := by simp
    _ ≤ 2 ^ 16 * 2 ^ B := Nat.mul_le_mul_right _ hI
    _ = 2 ^ (16 + B) := (pow_add 2 16 B).symm
    _ = _ := congrArg (2 ^ ·) (show 16 + B = 1193553 by decide)

end Erdos1160

/-- info: 'Erdos1160.centralThirdLayerLarge_count_255_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralThirdLayerLarge_count_255_le
