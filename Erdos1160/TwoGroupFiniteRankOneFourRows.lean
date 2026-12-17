module

public import Erdos1160.HigmanCentralThirdLayerFourLineRankOne
public import Erdos1160.HigmanCentralThirdLayerFourSpanningRankOne
public import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.TwoGroupTable

/-!
# The two rank-one order-four contributions to the first five finite rows
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

private def fourRankOneBranch (b : Bool) (G : FiniteGrp.{0}) : Prop :=
  if b then HasCentralThirdLayerFourSpanningRankOne G else HasCentralThirdLayerFourLineRankOne G

private def fourRankOneProfileExponent (n d : ℕ) : ℕ :=
  let k := n - d - 2
  (k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2

private def fourRankOneProfileMaximum (n : ℕ) : ℕ :=
  (range (n + 1)).sup (fourRankOneProfileExponent n)

private def fourRankOneRowExponent (n : ℕ) : ℕ :=
  Nat.clog 2 ((n + 1) * 2) + fourRankOneProfileMaximum n

private theorem four_rankOne_count_le_row_exponent (n : ℕ) :
    gWith (fun G => HasCentralThirdLayerFourSpanningRankOne G ∨ HasCentralThirdLayerFourLineRankOne G)
      (2 ^ n) ≤ 2 ^ fourRankOneRowExponent n := by
  classical
  let D := {d : Fin (n + 1) // 2 ≤ d.val ∧ d.val + 4 ≤ n}
  let Q (i : D × Bool) (G : FiniteGrp.{0}) : Prop :=
    Group.rank G = i.1.val.val ∧ fourRankOneBranch i.2 G
  have hcover : _ ≤ ∑ i, gWith (Q i) (2 ^ n) := gWith_le_sum_of_order_cover Q
    (P := fun G => HasCentralThirdLayerFourSpanningRankOne G ∨ HasCentralThirdLayerFourLineRankOne G)
    (fun G hG h => by
      rcases h with hs | hl
      · obtain ⟨hd, hdn⟩ := rank_bounds_of_centralThirdLayerFourSpanningRankOne hG hs
        exact ⟨(⟨⟨Group.rank G, by omega⟩, hd, hdn⟩, true), rfl, hs⟩
      · obtain ⟨hd, hdn⟩ := rank_bounds_of_centralThirdLayerFourLineRankOne hG hl
        exact ⟨(⟨⟨Group.rank G, by omega⟩, hd, hdn⟩, false), rfl, hl⟩)
  have hrow (i : D × Bool) : gWith (Q i) (2 ^ n) ≤ 2 ^ fourRankOneProfileMaximum n := by
    rcases i with ⟨d, b⟩
    let k := n - d.val.val - 2
    have hd := d.property.1
    have hdn := d.property.2
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hsum : (2 + k) + d.val.val = n := by dsimp [k]; omega
    have hexp : fourRankOneProfileExponent n d.val.val ≤ fourRankOneProfileMaximum n :=
      Finset.le_sup (f := fourRankOneProfileExponent n) (mem_range.mpr d.val.isLt)
    have hb : gWith (Q (d, b)) (2 ^ n) ≤ 2 ^ fourRankOneProfileExponent n d.val.val := by
      cases b
      · have hc := gWith_centralThirdLayerFourLineRankOne_le hd hk
        rw [hsum] at hc
        exact hc
      · have hc := gWith_centralThirdLayerFourSpanningRankOne_le hd hk
        rw [hsum] at hc
        exact hc
    exact hb.trans (Nat.pow_le_pow_right (by decide) hexp)
  have hdcard : Fintype.card D ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  have hicard : Fintype.card (D × Bool) ≤ (n + 1) * 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    exact Nat.mul_le_mul_right _ hdcard
  calc
    _ ≤ ∑ i, gWith (Q i) (2 ^ n) := hcover
    _ ≤ ∑ _i : D × Bool, 2 ^ fourRankOneProfileMaximum n :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = Fintype.card (D × Bool) * 2 ^ fourRankOneProfileMaximum n := by simp
    _ ≤ ((n + 1) * 2) * 2 ^ fourRankOneProfileMaximum n :=
      Nat.mul_le_mul_right _ hicard
    _ ≤ 2 ^ Nat.clog 2 ((n + 1) * 2) * 2 ^ fourRankOneProfileMaximum n :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add]; rfl

private theorem four_rankOne_row_budget_certificate :
    ∀ n : Fin 52, 47 ≤ n.val → fourRankOneRowExponent n.val ≤ twoGroupBound n.val / 4 - 4 := by
  decide +kernel

/-- The spanning and line-image rank-one order-four families together fit the first
five finite rows with four bits in reserve. -/
theorem central_thirdLayer_four_rankOne_classes_le_row_budget (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith (fun G => HasCentralThirdLayerFourSpanningRankOne G ∨ HasCentralThirdLayerFourLineRankOne G)
      (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 4) :=
  (four_rankOne_count_le_row_exponent n).trans
    (Nat.pow_le_pow_right (by decide) (four_rankOne_row_budget_certificate ⟨n, by omega⟩ hn))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.central_thirdLayer_four_rankOne_classes_le_row_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_thirdLayer_four_rankOne_classes_le_row_budget
