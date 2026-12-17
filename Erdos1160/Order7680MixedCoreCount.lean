module

public import Erdos1160.Order7680CoreReduction
public import Erdos1160.Order7680SemidirectCoreCount

import all Erdos1160.GroupExtensionQuotientCount
import all Erdos1160.Order1920CoreQuotientCount
import Erdos1160.Order256RankBudget
import Erdos1160.Order3840CoreReduction
import Erdos1160.OrderOneHundredTwenty
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderSixty
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderThirtySharp
import Erdos1160.UnrestrictedKernelCount

/-!
# The three mixed binary core counts at order 7680

A core-free solvable quotient bounds the number of complement generators.
Each triangular relator takes its value in the Hall fixed subgroup.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private def CoreFreeSolvable (Q : FiniteGrp.{0}) : Prop :=
  Group.IsSolvable Q ∧ ∀ K : Subgroup Q, K.Normal → IsPGroup 2 K → K = ⊥

private def CoreQuotientExtension (b : ℕ) (N E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 15 ∧ CoreFreeSolvable Q ∧ Order1920CoreExtension N Q E

private theorem order7680_fixed_core_quotient_le (N Q : FiniteGrp.{0}) {b D C : ℕ}
    (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) (hN : Nat.card N = 2 ^ (9 - b))
    (hQ : Nat.card Q = 2 ^ b * 15) (hfree : CoreFreeSolvable Q)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 15 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ (9 - b) ≤ 16 * C) :
    gWith (Order1920CoreExtension N Q) 7680 ≤
      (if 9 - b ≤ 7 then 405 else 6075) * D ^ min b 2 * C ^ (b + 1).choose 2 := by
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
  have hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 7680 := by
    rw [Nat.card_congr e.symm.toEquiv, hN, hQ, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (show b ≤ 9 by omega)]
    decide
  obtain ⟨z, hz⟩ := order3840_core_quotient_generators Q b hQ hfree.1 hfree.2 T
  have h := order7680_semidirect_core_le N H T (Fin (min b 2)) φ z hz hN
    (by omega) (by omega) hH T.isPGroup' hT hsize hR hfixed
  rw [Nat.card_fin] at h
  have hcover := Higman.gWith_le_of_order_cover (P := Order1920CoreExtension N Q)
    (Q := fun E => ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (n := 7680) (by
        rintro E _ ⟨hthree, hfive, _, ⟨S⟩⟩
        exact ⟨hthree, hfive, ⟨changeQuotient e S⟩⟩)
  exact hcover.trans h

private theorem order7680_core_count_of_kernel_restriction (R : FiniteGrp.{0} → Prop)
    {b D C : ℕ} (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) (hfixed : 2 ^ (9 - b) ≤ 16 * C)
    (hnormalizer : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (9 - b) → R N →
      ∀ U : Subgroup (MulAut N), Nat.card U = 15 → Nat.card (normalizerSylowTwo U) ≤ D) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (9 - b) ∧ R N ∧
      CoreQuotientExtension b N E) 7680 ≤ gWith R (2 ^ (9 - b)) *
      (g (2 ^ b * 15) * ((if 9 - b ≤ 7 then 405 else 6075) * D ^ min b 2 * C ^ (b + 1).choose 2)) := by
  apply gWith_by_restricted_kernel_le R (CoreQuotientExtension b)
  · rintro N N' E e ⟨Q, hQ, hfree, hthree, hfive, hH, ⟨S⟩⟩
    exact ⟨Q, hQ, hfree, hthree, hfive, hH, ⟨changeKernel e S⟩⟩
  · intro N hN hR
    have h := gWith_by_restricted_kernel_le CoreFreeSolvable (Order1920CoreExtension N)
      (2 ^ b * 15) 7680 _ (order1920_core_quotient_transport N)
      (fun Q hQ hfree => order7680_fixed_core_quotient_le N Q hb₁ hb₃ hN hQ hfree
        (hnormalizer N hN hR) hfixed)
    have hQcount : gWith CoreFreeSolvable (2 ^ b * 15) ≤ g (2 ^ b * 15) :=
      Set.ncard_le_ncard (Set.image_mono fun _ hQ => hQ.1) (classes_finite _)
    exact h.trans (Nat.mul_le_mul_right _ hQcount)

/-- A binary core of order 256 has a quotient of order 30. -/
theorem gWith_order7680_mixed_core_one_le :
    gWith (Order7680MixedCore 1) 7680 ≤ 205218343845375875481600 := by
  have h := order7680_core_count_of_kernel_restriction (fun _ => True) (b := 1)
    (D := 2 ^ 28) (C := 16) (by decide) (by decide) (by decide)
    (fun N hN _ U _ => card_normalizerSylowTwo_le_choose_two_of_binary_order hN U)
  exact gWith_unrestricted_kernel_mul_le h order256_count_le_1966301197
    g_thirty_le_four (by decide +kernel)

/-- A binary core of order 128 has a quotient of order 60. -/
theorem gWith_order7680_mixed_core_two_le :
    gWith (Order7680MixedCore 2) 7680 ≤ 4334409657577336870010880 := by
  have h := order7680_core_count_of_kernel_restriction (fun _ => True) (b := 2)
    (D := 2 ^ 21) (C := 8) (by decide) (by decide) (by decide)
    (fun N hN _ U _ => card_normalizerSylowTwo_le_choose_two_of_binary_order hN U)
  exact gWith_unrestricted_kernel_mul_le h g_one_hundred_twenty_eight_le
    g_sixty_le_twenty_nine (by decide +kernel)

/-- A binary core of order 64 has a quotient of order 120. -/
theorem gWith_order7680_mixed_core_three_le :
    gWith (Order7680MixedCore 3) 7680 ≤ 564992318260138475520 := by
  have h := order7680_core_count_of_kernel_restriction (fun _ => True) (b := 3)
    (D := 2 ^ 15) (C := 4) (by decide) (by decide) (by decide)
    (fun N hN _ U _ => card_normalizerSylowTwo_le_choose_two_of_binary_order hN U)
  exact gWith_unrestricted_kernel_mul_le h g_sixty_four_le_1068
    g_one_hundred_twenty_le_two_hundred_ninety_seven (by decide +kernel)

end Erdos1160
