module

public import Erdos1160.Order3840CoreReduction
public import Erdos1160.Order3840SemidirectCoreCount

import all Erdos1160.GroupExtensionQuotientCount
import all Erdos1160.Order1152MixedCoreCounts
import all Erdos1160.Order1920CoreQuotientCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderOneHundredTwenty
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderSixty
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderSixtyFourHighRank
import Erdos1160.OrderSixtyFourRankFiveCount
import Erdos1160.OrderThirtySharp
import Erdos1160.UnrestrictedKernelCount
import Mathlib.Data.Fin.VecNotation

/-!
# The three mixed binary core counts at order 3840

A core-free solvable quotient bounds the number of complement generators.
For the order-sixty quotient, count kernels of order sixty-four by rank.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private def CoreFreeSolvable (Q : FiniteGrp.{0}) : Prop :=
  Group.IsSolvable Q ∧ ∀ K : Subgroup Q, K.Normal → IsPGroup 2 K → K = ⊥

private def CoreQuotientExtension (b : ℕ) (N E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 15 ∧ CoreFreeSolvable Q ∧ Order1920CoreExtension N Q E

private theorem order3840_fixed_core_quotient_le (N Q : FiniteGrp.{0}) {b D C : ℕ}
    (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) (hN : Nat.card N = 2 ^ (8 - b))
    (hQ : Nat.card Q = 2 ^ b * 15) (hfree : CoreFreeSolvable Q)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 15 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ (8 - b) ≤ 16 * C) :
    gWith (Order1920CoreExtension N Q) 3840 ≤
      (if 8 - b ≤ 5 then 45 else 405) * D ^ min b 2 * C ^ (2 ^ b * min b 2) := by
  let : Group.IsSolvable Q := hfree.1
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inr rfl) hQ hfree.2
  let : H.Normal := hHn
  let T : Sylow 2 Q := default
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hQ (by decide : ¬ 2 ∣ 15)).1
  have hcop : (2 ^ b).Coprime 15 := (by decide : Nat.Coprime 2 15).pow_left b
  have hcomp : (T : Subgroup Q).IsComplement' H :=
    Subgroup.isComplement'_of_coprime (by rw [hT, hH, hQ]) (by rw [hT, hH]; exact hcop)
  let φ : T →* MulAut H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  let e : Q ≃* H ⋊[φ] T := (SemidirectProduct.mulEquivSubgroup hcomp.symm).symm
  have hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 3840 := by
    rw [Nat.card_congr e.symm.toEquiv, hN, hQ, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (show b ≤ 8 by omega)]
    decide
  obtain ⟨z, hz⟩ := order3840_core_quotient_generators Q b hQ hfree.1 hfree.2 T
  have h := order3840_semidirect_core_le N H T (Fin (min b 2)) φ z hz hN
    (by omega) (by omega) hH T.isPGroup' hsize hR hfixed
  rw [hT, Nat.card_fin] at h
  have hcover := Higman.gWith_le_of_order_cover (P := Order1920CoreExtension N Q)
    (Q := fun E => ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (n := 3840) (by
        rintro E _ ⟨hthree, hfive, _, ⟨S⟩⟩
        exact ⟨hthree, hfive, ⟨changeQuotient e S⟩⟩)
  exact hcover.trans h

private theorem order3840_core_count_of_kernel_restriction (R : FiniteGrp.{0} → Prop)
    {b D C : ℕ} (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) (hfixed : 2 ^ (8 - b) ≤ 16 * C)
    (hnormalizer : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (8 - b) → R N →
      ∀ U : Subgroup (MulAut N), Nat.card U = 15 → Nat.card (normalizerSylowTwo U) ≤ D) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (8 - b) ∧ R N ∧
      CoreQuotientExtension b N E) 3840 ≤ gWith R (2 ^ (8 - b)) *
      (g (2 ^ b * 15) * ((if 8 - b ≤ 5 then 45 else 405) * D ^ min b 2 * C ^ (2 ^ b * min b 2))) := by
  apply gWith_by_restricted_kernel_le R (CoreQuotientExtension b)
  · rintro N N' E e ⟨Q, hQ, hfree, hthree, hfive, hH, ⟨S⟩⟩
    exact ⟨Q, hQ, hfree, hthree, hfive, hH, ⟨changeKernel e S⟩⟩
  · intro N hN hR
    have h := gWith_by_restricted_kernel_le CoreFreeSolvable (Order1920CoreExtension N)
      (2 ^ b * 15) 3840 _ (order1920_core_quotient_transport N)
      (fun Q hQ hfree => order3840_fixed_core_quotient_le N Q hb₁ hb₃ hN hQ hfree
        (hnormalizer N hN hR) hfixed)
    have hQcount : gWith CoreFreeSolvable (2 ^ b * 15) ≤ g (2 ^ b * 15) :=
      Set.ncard_le_ncard (Set.image_mono fun _ hQ => hQ.1) (classes_finite _)
    exact h.trans (Nat.mul_le_mul_right _ hQcount)

/-- The binary core of order 128 has an order-thirty quotient. -/
theorem gWith_order3840_mixed_core_one_le : gWith (Order3840MixedCore 1) 3840 ≤ 35634613510471680 := by
  have h := order3840_core_count_of_kernel_restriction (fun _ => True) (b := 1)
    (D := 2 ^ 21) (C := 8) (by decide) (by decide) (by decide)
    (fun N hN _ U _ => card_normalizerSylowTwo_le_choose_two_of_binary_order hN U)
  exact gWith_unrestricted_kernel_mul_le h g_one_hundred_twenty_eight_le
    g_thirty_le_four (by decide +kernel)

private theorem order3840_rank_at_least_five_order64_le :
    gWith (fun N => 5 ≤ Group.rank N) 64 ≤ 8 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun N => Group.rank N = 5, fun N => Group.rank N = 6]
  have h := Higman.gWith_le_sum_of_order_cover (P := fun N => 5 ≤ Group.rank N) F (n := 64) (by
    intro N hN hr
    have hb := rank_le_of_card_two_pow (a := 6) N hN
    rcases (show Group.rank N = 5 ∨ Group.rank N = 6 by omega) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add g_sixty_four_rank_five_le_seven g_sixty_four_rank_six_le_one)

/-- At order sixty-four, the lower ranks use the order-five centralizer
bound and the higher ranks use the checked rank counts. -/
theorem gWith_order3840_mixed_core_two_le : gWith (Order3840MixedCore 2) 3840 ≤ 6827345640821882880 := by
  let P (N E : FiniteGrp.{0}) := CoreQuotientExtension 2 N E
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Group.rank N ≤ 4 ∧ P N E,
      fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ 5 ≤ Group.rank N ∧ P N E]
  have hcover := Higman.gWith_le_sum_of_order_cover (P := Order3840MixedCore 2) F (n := 3840) (by
    rintro E _ ⟨N, hN, hP⟩
    by_cases hr : Group.rank N ≤ 4
    · exact ⟨0, N, hN, hr, hP⟩
    · exact ⟨1, N, hN, (by omega : 5 ≤ Group.rank N), hP⟩)
  have hlow := order3840_core_count_of_kernel_restriction (fun N => Group.rank N ≤ 4)
    (b := 2) (D := 512) (C := 4) (by decide) (by decide) (by decide)
    (fun _ hN hr U hU => card_normalizerSylowTwo_fifteen_le_512_of_rank_le_four hN hr U hU)
  have hhigh := order3840_core_count_of_kernel_restriction (fun N => 5 ≤ Group.rank N)
    (b := 2) (D := 2 ^ 15) (C := 4) (by decide) (by decide) (by decide)
    (fun N hN _ U _ => card_normalizerSylowTwo_le_choose_two_of_binary_order hN U)
  have hlowN : gWith (fun N => Group.rank N ≤ 4) 64 ≤ 1068 := by
    have h : gWith (fun N => Group.rank N ≤ 4) 64 ≤ g 64 :=
      Set.ncard_le_ncard (Set.image_mono fun _ hN => hN.1) (classes_finite _)
    exact h.trans g_sixty_four_le_1068
  have hb : g (2 ^ 2 * 15) ≤ 29 := g_sixty_le_twenty_nine
  have h₀ : gWith (F 0) 3840 ≤ 215498437888573440 := by
    let factor : ℕ := (if 8 - 2 ≤ 5 then 45 else 405) * 512 ^ min 2 2 * 4 ^ (2 ^ 2 * min 2 2)
    exact order1152_core_mul_le (factor := factor) hlow hlowN hb (by norm_num [factor])
  have h₁ : gWith (F 1) 3840 ≤ 6611847202933309440 := by
    let factor : ℕ := (if 8 - 2 ≤ 5 then 45 else 405) * (2 ^ 15) ^ min 2 2 * 4 ^ (2 ^ 2 * min 2 2)
    exact order1152_core_mul_le (factor := factor) hhigh order3840_rank_at_least_five_order64_le
      hb (by norm_num [factor])
  rw [Fin.sum_univ_two] at hcover
  exact hcover.trans ((Nat.add_le_add h₀ h₁).trans_eq (by decide +kernel))

/-- The core-free order-120 quotient uses two complement generators. -/
theorem gWith_order3840_mixed_core_three_le : gWith (Order3840MixedCore 3) 3840 ≤ 87251401624780800 := by
  have h := order3840_core_count_of_kernel_restriction (fun _ => True)
    (b := 3) (D := 2 ^ 10) (C := 2) (by decide) (by decide) (by decide)
    (fun N hN _ U _ => card_normalizerSylowTwo_le_choose_two_of_binary_order hN U)
  exact gWith_unrestricted_kernel_mul_le h g_thirty_two_le_ninety_five
    g_one_hundred_twenty_le_two_hundred_ninety_seven (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.gWith_order3840_mixed_core_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3840_mixed_core_two_le
