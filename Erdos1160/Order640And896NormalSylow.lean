module

public import Erdos1160.NormalOddPrimeRankCount
public import Erdos1160.OddPartThreeSplitCount

import Erdos1160.Order1280And1792NormalSylow
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderOneHundredTwentyEightRankFiveCount
import Erdos1160.OrderOneHundredTwentyEightVerifiedCertificates
import all Erdos1160.OrderThreeHundredEightyFourBudget

/-!
# Normal Sylow counts at orders 640 and 896

Rank controls the action weights for a normal odd Sylow subgroup.
For normal Sylow two, the defining rank bounds the prime part of
the automorphism group of the order-128 kernel.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private def order128RankCap : Fin 8 → ℕ := ![0, 1, 2816, 46864, 68096, 45854, 256, 1]

private theorem order128_rank_count_le (d : Fin 8) :
    gWith (fun N => Group.rank N = d.val) 128 ≤ order128RankCap d := by
  obtain ⟨h₂, h₃, h₄⟩ := g_one_hundred_twenty_eight_middle_rank_caps
  fin_cases d
  · exact order_one_hundred_twenty_eight_rank_zero_eq_zero.le
  · exact order_one_hundred_twenty_eight_rank_one_le_one
  · exact h₂
  · exact h₃
  · exact h₄
  · exact g_one_hundred_twenty_eight_rank_five_le
  · exact g_one_hundred_twenty_eight_rank_six_le
  · exact g_one_hundred_twenty_eight_rank_seven_le_one

/-- The normal order-five subgroup family at order 640. -/
theorem gWith_order640_normal_five_le : gWith (HasNormalPrime 5) 640 ≤ 17662852 :=
  (normal_five_two_power_classes_le_sum_rank 7).trans
    ((sum_le_sum fun d _ => Nat.mul_le_mul_left _ (order128_rank_count_le d)).trans_eq
      (by decide +kernel))

/-- The normal order-seven subgroup family at order 896. -/
theorem gWith_order896_normal_seven_le : gWith (HasNormalPrime 7) 896 ≤ 2959554 :=
  (normal_seven_two_power_classes_le_sum_rank 7).trans
    ((sum_le_sum fun d _ => Nat.mul_le_mul_left _ (order128_rank_count_le d)).trans_eq
      (by decide +kernel))

private theorem card_sylow_five_mulAut_order128_le {N : Type} [Group N] [Finite N]
    [Fact (Nat.Prime 5)] (hN : Nat.card N = 128) (S : Sylow 5 (MulAut N)) :
    Nat.card S ≤ 5 := by
  have hN₂ : Nat.card N = 2 ^ 7 := hN
  have hd := rank_le_of_card_two_pow N hN₂
  have hdiv := card_sylow_mulAut_dvd_gl_prime_part (by decide : 5 ≠ 2) (IsPGroup.of_card hN₂) S
  have hval : (Higman.glCard (Group.rank N)).factorization 5 ≤ 1 := by
    rw [Higman.factorization_glCard_odd_period (p := 5) (e := 4) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
    have hcheck : ∀ i : Fin 2, i.val.factorial.factorization 5 = 0 := by decide +kernel
    rw [hcheck ⟨Group.rank N / 4, by omega⟩, add_zero]
    omega
  exact (Nat.le_of_dvd (by positivity) hdiv).trans
    (Nat.pow_le_pow_right (by decide : 0 < 5) hval)

private theorem normal_sylow_two_order640_or896_le {p : ℕ} (hp : p = 5 ∨ p = 7) :
    gWith HasNormalSylowTwo (p * 128) ≤ (if p = 5 then 2 else 9) * g 128 := by
  let : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  apply normal_sylow_two_prime_classes_le_of_representatives p 7 _ (by omega)
  intro P hP
  let S : Sylow p (MulAut P) := default
  have hs : Nat.card S ≤ if p = 5 then 5 else 49 := by
    rcases hp with rfl | rfl
    · exact card_sylow_five_mulAut_order128_le hP S
    · exact card_sylow_seven_mulAut_le_forty_nine hP (by decide) S
  let : Finite (MulAut P) := Finite.of_injective
    (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) := Finite.of_injective
    (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup)) SetLike.coe_injective
  let C := Multiplicative (ZMod p)
  have hC : Nat.card C = p := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = p}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := (prime_subgroups_card_bound (G := S.toSubgroup) (p := p)).trans hs
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = p} + 1 by
    exact Finite.card_option]
  rcases hp with rfl | rfl <;> norm_num at hcount ⊢ <;> omega

/-- At most two actions per binary kernel are needed at order 640. -/
theorem gWith_order640_normal_two_le : gWith HasNormalSylowTwo 640 ≤ 327776 :=
  (normal_sylow_two_order640_or896_le (Or.inl rfl)).trans
    (Nat.mul_le_mul_left 2 g_one_hundred_twenty_eight_le)

/-- At most nine actions per binary kernel are needed at order 896. -/
theorem gWith_order896_normal_two_le : gWith HasNormalSylowTwo 896 ≤ 1474992 :=
  (normal_sylow_two_order640_or896_le (Or.inr rfl)).trans
    (Nat.mul_le_mul_left 9 g_one_hundred_twenty_eight_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_order640_normal_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order640_normal_five_le

/-- info: 'Erdos1160.gWith_order896_normal_seven_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order896_normal_seven_le

/-- info: 'Erdos1160.gWith_order640_normal_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order640_normal_two_le

/-- info: 'Erdos1160.gWith_order896_normal_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order896_normal_two_le
