module

public import Erdos1160.Classes

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderFourHundredFortyEightSylow
import Erdos1160.OrderSixtyFourCount
import Erdos1160.SmallPrimeNormalTwo
import Mathlib.Tactic.IntervalCases

/-!
# A sharper action count at order 448

The seven-part of the automorphism group of an order-64 kernel is at
most 49. It takes at most nine prime-action representatives per kernel.
-/

@[expose] public section

namespace Erdos1160

private theorem normal_sylow_two_order_four_hundred_forty_eight_le :
    gWith HasNormalSylowTwo 448 ≤ 9 * g 64 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  apply normal_sylow_two_prime_classes_le_of_representatives 7 6 9 (by decide)
  intro P hP
  let S : Sylow 7 (MulAut P) := default
  have hgroup : IsPGroup 2 P := IsPGroup.of_card hP
  have hrank := rank_le_of_card_two_pow P hP
  have hval : (Higman.glCard (Group.rank P)).factorization 7 ≤ 2 := by
    rw [Higman.factorization_glCard_odd_period (e := 3) Nat.prime_seven
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
    have hd : Group.rank P / 3 ≤ 2 := by omega
    generalize Group.rank P / 3 = d at hd ⊢
    interval_cases d <;> decide +kernel
  have hS : Nat.card S ≤ 49 := by
    calc
      _ ≤ 7 ^ (Higman.glCard (Group.rank P)).factorization 7 :=
        Nat.le_of_dvd (pow_pos (by decide) _) (card_sylow_mulAut_dvd_gl_prime_part (by decide) hgroup S)
      _ ≤ 7 ^ 2 := Nat.pow_le_pow_right (by decide) hval
      _ = 49 := rfl
  let : Finite (MulAut P) :=
    Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) :=
    Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
      SetLike.coe_injective
  let C := Multiplicative (ZMod 7)
  have hC : Nat.card C = 7 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = 7}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := prime_subgroups_card_bound (G := S.toSubgroup) (p := 7)
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = 7} + 1 from Finite.card_option]
  exact Nat.add_le_add_right (by omega) 1

/-- The two normal Sylow families give an upper bound of 77964 at order 448. -/
theorem g_four_hundred_forty_eight_le_77964 : g 448 ≤ 77964 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A := classesWith (HasNormalPrime 7) 448
  let B := classesWith HasNormalSylowTwo 448
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 448} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_four_hundred_forty_eight_has_normal_sylow hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 68352 := (normal_prime_classes_le 7 64 (by decide)).trans
    (Nat.mul_le_mul_left 64 g_sixty_four_le_1068)
  have hB : B.ncard ≤ 9612 :=
    normal_sylow_two_order_four_hundred_forty_eight_le.trans
      (Nat.mul_le_mul_left 9 g_sixty_four_le_1068)
  have hfin : (A ∪ B).Finite :=
    (classesWith_finite _ _).union (classesWith_finite _ _)
  exact (Set.ncard_le_ncard hsub hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB))

end Erdos1160

/-- info: 'Erdos1160.g_four_hundred_forty_eight_le_77964' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_hundred_forty_eight_le_77964
