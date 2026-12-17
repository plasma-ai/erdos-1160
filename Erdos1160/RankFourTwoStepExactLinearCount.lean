module

public import Erdos1160.TwoSmallRelationDrops
public import Erdos1160.HigmanCount
import all Erdos1160.TwoSmallRelationDrops
import all Erdos1160.ExponentTwoLayerBranching

/-!
# Exact linear marking factors for descendants of relative index eight
-/

@[expose] public section

open Subgroup

namespace Erdos1160

variable {G : Type*} [Group G]

/-- Each codimension-r relation subgroup permits exactly the linear markings of its quotient. -/
theorem card_relation_children_mul_glCard_le (R : Subgroup G) [R.Normal] [Group.FG R] (r : ℕ) :
    Nat.card (ExponentTwoLayerChild R r) * Higman.glCard r ≤
      2 ^ (r * Module.finrank (ZMod 2) (ExponentTwoLayerSpace R)) := by
  let := finite_exponentTwoLayerSpace R
  have h := card_binaryCodimension_mul_card_linearEquiv_le (V := ExponentTwoLayerSpace R) r
  let e := (Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := ZMod 2)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (BinaryCoordinates r))
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card] at h
  rw [card_exponentTwoIntermediate_relIndex]
  exact h

private theorem rank_four_chain_linear_markings_le [Group.FG G]
    (x : Fin 4 → G) (hx : closure (Set.range x) = ⊤) (R : Subgroup G) [R.Normal] [R.FiniteIndex]
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) (μ : ℕ)
    (hμ : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ μ) (a b : ℕ) :
    Nat.card (ExponentTwoLayerChains [a, b] R) * (Higman.glCard a * Higman.glCard b) ≤
      2 ^ (a * μ + b * (μ + 4 * a)) := by
  have ha := (card_relation_children_mul_glCard_le R a).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a hμ))
  have hb (N : ExponentTwoLayerChild R a) :
      Nat.card (ExponentTwoLayerChild N.1.1 b) * Higman.glCard b ≤ 2 ^ (b * (μ + 4 * a)) := by
    let : N.1.1.Normal := exponentTwoLayerChild_normal N
    let : N.1.1.FiniteIndex := exponentTwoLayerChild_finiteIndex N
    have hstep := exponentTwoLayer_finrank_le_of_finiteIndex x N.1.2.2 N.1.2.1 hPhi hx N.2
    rw [Nat.card_fin, Nat.mul_comm a 4] at hstep
    exact (card_relation_children_mul_glCard_le N.1.1 b).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b (hstep.trans (Nat.add_le_add_right hμ _))))
  have hgb : 0 < Higman.glCard b := by
    apply Finset.prod_pos
    intro i _
    exact Nat.sub_pos_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr i.isLt)
  let C := 2 ^ (b * (μ + 4 * a)) / Higman.glCard b
  have h := card_two_step_chains_le R (Nat.card (ExponentTwoLayerChild R a)) C le_rfl
    (fun N => (Nat.le_div_iff_mul_le hgb).mpr (hb N))
  calc
    _ ≤ (Nat.card (ExponentTwoLayerChild R a) * C) * (Higman.glCard a * Higman.glCard b) :=
      Nat.mul_le_mul_right _ h
    _ = (Nat.card (ExponentTwoLayerChild R a) * Higman.glCard a) * (C * Higman.glCard b) := by ac_rfl
    _ ≤ 2 ^ (a * μ) * 2 ^ (b * (μ + 4 * a)) := Nat.mul_le_mul ha (Nat.div_mul_le_self _ _)
    _ = _ := (pow_add _ _ _).symm

/-- If two adjacent central binary layers combine into a rank-two layer, each of the
two possible orderings costs at most one ninety-sixth of the three-single-step bound. -/
theorem ninety_six_mul_card_rank_four_two_step_tail_le [Group.FG G]
    (x : Fin 4 → G) (hx : closure (Set.range x) = ⊤) (R : Subgroup G) [R.Normal] [R.FiniteIndex]
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) (μ : ℕ)
    (hμ : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ μ) (a b : ℕ)
    (hab : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) :
    96 * Nat.card (ExponentTwoLayerChains [a, b] R) ≤ 2 ^ (3 * μ + 12) := by
  have h := rank_four_chain_linear_markings_le x hx R hPhi μ hμ a b
  have hg : Higman.glCard a * Higman.glCard b = 6 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  have he : a * μ + b * (μ + 4 * a) = 3 * μ + 8 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [hg, he] at h
  have hh := Nat.mul_le_mul_right 16 h
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add] at hh
  change Nat.card (ExponentTwoLayerChains [a, b] R) * 6 * 16 ≤ 2 ^ (3 * μ + 12) at hh
  omega

/-- When all three central coefficients form a single binary layer, the marking group
has order 168 and the twelve bits of successive growth disappear. -/
theorem one_layer_rank_four_tail_markings_le (R : Subgroup G) [R.Normal] [Group.FG R] :
    688128 * Nat.card (ExponentTwoLayerChild R 3) ≤
      2 ^ (3 * Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) + 12) := by
  have h := card_relation_children_mul_glCard_le R 3
  rw [show Higman.glCard 3 = 168 by decide +kernel] at h
  rw [pow_add]
  change 688128 * Nat.card (ExponentTwoLayerChild R 3) ≤ _ * 4096
  omega

end Erdos1160

/-- info: 'Erdos1160.ninety_six_mul_card_rank_four_two_step_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ninety_six_mul_card_rank_four_two_step_tail_le
