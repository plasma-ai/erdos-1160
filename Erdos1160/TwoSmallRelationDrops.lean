module

public import Erdos1160.ExponentTwoLayerChainCoverage
import all Erdos1160.ExponentTwoLayerBranching
import all Erdos1160.ExponentTwoLayerChains

/-!
# Combining drops of codimension one and two

A central elementary subgroup of order four can be removed in a single
step. Counting that step together with an index-two step saves a factor
over treating all three binary dimensions as separate steps.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

variable {G : Type*} [Group G]

private theorem card_one_relation_drop_le (R : Subgroup G) [R.Normal] [Group.FG R] :
    Nat.card (ExponentTwoLayerChild R 1) ≤ 2 ^ Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) := by
  classical
  let V := ExponentTwoLayerSpace R
  let : Finite V := finite_exponentTwoLayerSpace R
  let W := (Fin 1 → ZMod 2) ≃ₗ[ZMod 2] (Fin 1 → ZMod 2)
  let : Finite W := Finite.of_injective (fun e : W => (e : (Fin 1 → ZMod 2) → Fin 1 → ZMod 2))
    DFunLike.coe_injective
  let : Nonempty W := ⟨LinearEquiv.refl _ _⟩
  change Nat.card {N : Set.Icc (exponentTwoLayer R) R // N.1.relIndex R = 2 ^ 1} ≤ _
  rw [card_exponentTwoIntermediate_relIndex]
  have h := card_binaryCodimension_mul_card_linearEquiv_le (V := V) 1
  rw [one_mul] at h
  exact (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := W))).trans h

private theorem card_two_relation_drop_le (R : Subgroup G) [R.Normal] [Group.FG R] :
    Nat.card (ExponentTwoLayerChild R 2) ≤
      4 * 2 ^ (2 * (Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) - 2)) :=
  card_exponentTwoIntermediate_relIndex_le_four_mul_pow R 2

private theorem card_two_step_chains_le [Group.FG G] {r s : ℕ}
    (R : Subgroup G) [R.Normal] [R.FiniteIndex] (B C : ℕ)
    (hchild : Nat.card (ExponentTwoLayerChild R r) ≤ B)
    (htail : ∀ N : ExponentTwoLayerChild R r, Nat.card (ExponentTwoLayerChild N.1.1 s) ≤ C) :
    Nat.card (ExponentTwoLayerChains [r, s] R) ≤ B * C := by
  classical
  let I := ExponentTwoLayerChild R r
  let : Finite I := finite_exponentTwoLayerChild R r
  let : Fintype I := Fintype.ofFinite I
  let : ∀ N : I, Finite (ExponentTwoLayerChild N.1.1 s) := fun N => by
    let : N.1.1.Normal := exponentTwoLayerChild_normal N
    let : N.1.1.FiniteIndex := exponentTwoLayerChild_finiteIndex N
    exact finite_exponentTwoLayerChild _ _
  let e : ExponentTwoLayerChains [r, s] R ≃ (Σ N : I, ExponentTwoLayerChild N.1.1 s) :=
    ⟨fun c => ⟨c.1, c.2.1⟩, fun c => ⟨c.1, c.2, PUnit.unit⟩,
      fun c => by rcases c with ⟨N, M, _⟩; rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_sigma]
  calc
    _ ≤ ∑ _ : I, C := sum_le_sum fun i _ => htail i
    _ = Nat.card I * C := by simp [Nat.card_eq_fintype_card]
    _ ≤ B * C := Nat.mul_le_mul_right C hchild

/-- In generator rank four, a central index-two step followed by a central
index-four step uses at most `3 * mu + 6` coefficient bits. -/
theorem card_rank_four_one_two_relation_drops_le [Group.FG G]
    (x : Fin 4 → G) (hx : closure (Set.range x) = ⊤) (R : Subgroup G)
    [R.Normal] [R.FiniteIndex] (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (mu : ℕ) (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ mu) :
    Nat.card (ExponentTwoLayerChains [1, 2] R) ≤ 2 ^ (3 * mu + 6) := by
  have h₁ : Nat.card (ExponentTwoLayerChild R 1) ≤ 2 ^ mu :=
    (card_one_relation_drop_le R).trans (Nat.pow_le_pow_right (by decide) hmu)
  have h₂ (N : ExponentTwoLayerChild R 1) :
      Nat.card (ExponentTwoLayerChild N.1.1 2) ≤ 4 * 2 ^ (2 * (mu + 4 - 2)) := by
    let : N.1.1.Normal := exponentTwoLayerChild_normal N
    let : N.1.1.FiniteIndex := exponentTwoLayerChild_finiteIndex N
    have hstep := exponentTwoLayer_finrank_le_of_finiteIndex x N.1.2.2 N.1.2.1 hPhi hx N.2
    rw [Nat.card_fin, one_mul] at hstep
    have hdim := hstep.trans (Nat.add_le_add_right hmu 4)
    exact (card_two_relation_drop_le N.1.1).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hdim 2))))
  refine (card_two_step_chains_le R _ _ h₁ h₂).trans_eq ?_
  change 2 ^ mu * (2 ^ 2 * 2 ^ (2 * (mu + 4 - 2))) = _
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- In generator rank four, the other order of the same steps uses the same
coefficient allowance whenever the parent dimension is at least two. -/
theorem card_rank_four_two_one_relation_drops_le [Group.FG G]
    (x : Fin 4 → G) (hx : closure (Set.range x) = ⊤) (R : Subgroup G)
    [R.Normal] [R.FiniteIndex] (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (mu : ℕ) (hμ₂ : 2 ≤ mu) (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ mu) :
    Nat.card (ExponentTwoLayerChains [2, 1] R) ≤ 2 ^ (3 * mu + 6) := by
  have h₁ : Nat.card (ExponentTwoLayerChild R 2) ≤ 4 * 2 ^ (2 * (mu - 2)) :=
    (card_two_relation_drop_le R).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hmu 2))))
  have h₂ (N : ExponentTwoLayerChild R 2) :
      Nat.card (ExponentTwoLayerChild N.1.1 1) ≤ 2 ^ (mu + 8) := by
    let : N.1.1.Normal := exponentTwoLayerChild_normal N
    let : N.1.1.FiniteIndex := exponentTwoLayerChild_finiteIndex N
    have hstep := exponentTwoLayer_finrank_le_of_finiteIndex x N.1.2.2 N.1.2.1 hPhi hx N.2
    rw [Nat.card_fin] at hstep
    have hdim := hstep.trans (Nat.add_le_add_right hmu 8)
    exact (card_one_relation_drop_le N.1.1).trans (Nat.pow_le_pow_right (by decide) hdim)
  refine (card_two_step_chains_le R _ _ h₁ h₂).trans_eq ?_
  change 2 ^ 2 * 2 ^ (2 * (mu - 2)) * 2 ^ (mu + 8) = _
  rw [← pow_add, ← pow_add]
  congr 1
  omega

end Erdos1160

/-- info: 'Erdos1160.card_rank_four_one_two_relation_drops_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_rank_four_one_two_relation_drops_le

/-- info: 'Erdos1160.card_rank_four_two_one_relation_drops_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_rank_four_two_one_relation_drops_le
