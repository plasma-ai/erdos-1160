module

public import Erdos1160.SelfCentralizingBinaryCore
public import Erdos1160.OddHolomorphCoreCount
import Erdos1160.GeneratorTupleQuotientCover
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.OddPrimeActionBudget
import Mathlib.Tactic.Ring

/-! # Counting canonical quotients by binary dimension and generator rank -/

@[expose] public section

open Finset

namespace Erdos1160

/-- A faithful binary representation whose generator matrices fit a joint bit budget. -/
def HasBudgetedBinaryRepresentation (a b : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ d ≤ a, max 1 (d ^ 2) * Group.rank D ≤ b ∧
    ∃ f : D →* MulAut (Multiplicative (Fin d → ZMod 2)), Function.Injective f

theorem gWith_budgeted_binary_representation_le (a b n : ℕ) :
    gWith (HasBudgetedBinaryRepresentation a b) n ≤ 2 ^ (a + b) := by
  classical
  let V (d : ℕ) := Multiplicative (Fin d → ZMod 2)
  let C (i : Fin (a + 1)) (D : FiniteGrp.{0}) :=
    (∃ f : D →* MulAut (V i), Function.Injective f) ∧ Group.rank D ≤ b / max 1 (i.val ^ 2)
  have hcount (i : Fin (a + 1)) : gWith (C i) n ≤ 2 ^ b := by
    let : Finite (MulAut (V i)) := Finite.of_injective (fun e : MulAut (V i) => (e : V i → V i)) DFunLike.coe_injective
    have hv : Nat.card (V i) = 2 ^ i.val := by
      change Nat.card (Fin i.val → ZMod 2) = _
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    have hA : Nat.card (MulAut (V i)) ≤ 2 ^ max 1 (i.val ^ 2) := by
      apply (card_mulAut_le_card_pow_rank (V i)).trans
      rw [hv, show Group.rank (V i) = i.val from rank_binary_coordinates _, ← pow_mul, ← pow_two]
      exact Nat.pow_le_pow_right (by decide) (le_max_right ..)
    apply (gWith_of_embeds_rank_le (MulAut (V i)) n _).trans
      ((Nat.pow_le_pow_left hA _).trans _)
    rw [← pow_mul, Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)
  calc
    _ ≤ ∑ i, gWith (C i) n := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro D _ ⟨d, hd, hcost, hf⟩
      exact ⟨⟨d, by omega⟩, hf, (Nat.le_div_iff_mul_le (by omega : 0 < max 1 (d ^ 2))).mpr
        ((Nat.mul_comm ..).trans_le hcost)⟩
    _ ≤ ∑ _ : Fin (a + 1), 2 ^ b := sum_le_sum fun i _ => hcount i
    _ ≤ 2 ^ (a + b) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := a))

/-- The marked Sylow lift incurs a quadratic cost in the binary exponent and a logarithmic cost in the odd part. -/
theorem gWith_binary_core_budgeted_representation_le {a q : ℕ} (hq : Odd q) (b : ℕ) :
    gWith (HasBinaryCoreTerminalIn (HasBudgetedBinaryRepresentation a b)) (2 ^ a * q) ≤
      g (2 ^ a) * 2 ^ (2 * a + b + a ^ 2 + a * (q.log2 + 3)) := by
  apply (gWith_binary_core_terminal_le_of_sized_census hq _ (fun _ _ => gWith_budgeted_binary_representation_le a b _)).trans
  apply Nat.mul_le_mul_left
  have hi : min a q + 1 ≤ 2 ^ a := (Nat.add_le_add_right (min_le_left _ _) 1).trans (Nat.lt_two_pow_self (n := a))
  have hq' : 3 * q ≤ 2 ^ (q.log2 + 3) := by
    rw [show q.log2 + 3 = (q.log2 + 1) + 2 by omega, pow_add, mul_comm (2 ^ (q.log2 + 1))]
    exact Nat.mul_le_mul (by decide) (Nat.lt_log2_self (n := q)).le
  have hp := Nat.pow_le_pow_left hq' a
  rw [← pow_mul, Nat.mul_comm (q.log2 + 3)] at hp
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hp)).trans_eq
  simp only [← pow_add]
  congr 1
  omega

end Erdos1160

/-- info: 'Erdos1160.gWith_binary_core_budgeted_representation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_binary_core_budgeted_representation_le
