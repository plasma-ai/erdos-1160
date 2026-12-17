module

public import Erdos1160.Order1344EightKernelActions
public import Erdos1160.Order1344KernelDescent
import Erdos1160.OrderEight
import Erdos1160.RestrictedQuotientExtensionCount

/-!
# Counting the order-eight kernels at order 1344
-/

@[expose] public section

namespace Erdos1160

/-- A quotient of order 168 with eight Sylow seven subgroups contributes at
most `8400 * 8 ^ 6` classes for each kernel class of order eight. -/
theorem gWith_order1344_kernel_eight_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 168)
    (hc : Nat.card (Sylow 7 Q) = 8) :
    gWith (ExtensionOfKernelOrder 8 Q) 1344 ≤ 5 * (8400 * 8 ^ 6) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hb : gWith (ExtensionOfKernelOrder 8 Q) 1344 ≤ g 8 * (8400 * 8 ^ 6) := by
    apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q))
    · rintro _ _ _ e ⟨R⟩
      exact ⟨changeKernel e R⟩
    · intro N hN
      by_cases hab : IsMulCommutative N
      · let : CommGroup N := { (inferInstance : Group N) with mul_comm := hab.is_comm.comm }
        let P : Sylow 2 Q := default
        obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
          (a := 3) (k := 21) hQ (by decide)
        have hcop : (Nat.card N).Coprime (P : Subgroup Q).index := by
          rw [hN, hi]
          decide
        obtain ⟨A, hA, hcA⟩ := exists_order1344_eight_kernel_action_cover hQ hc hN
        have ht := gWith_abelian_extension_le_of_action_cover N Q (P : Subgroup Q) hP hcop A
          (fun _ S => hcA S.quotientAction)
        rw [hN, hQ] at ht
        exact ht.trans (Nat.mul_le_mul_right _ hA)
      · let B (D : FiniteGrp.{0}) := ExtensionOfKernelOrder 4 Q D
        let C (E : FiniteGrp.{0}) := ∃ D : FiniteGrp.{0}, Nat.card D = 672 ∧ B D ∧
          ExtensionOfKernelOrder 2 D E
        have hL : classesWith (fun E => Nonempty (GroupExtension N E Q)) 1344 ⊆
            classesWith C 1344 := by
          rintro c ⟨E, ⟨hE, ⟨S⟩⟩, rfl⟩
          obtain ⟨D, hD, hED, hDQ⟩ := order1344_nonabelian_eight_factors S hE hQ hN hab
          exact ⟨E, ⟨hE, D, hD, hDQ, hED⟩, rfl⟩
        have hC : gWith C 1344 ≤ gWith B 672 * 2 ^ 15 := by
          apply gWith_extensionOfKernelOrder_by_restricted_quotient_le B 2 672 (2 ^ 15)
          intro D hD _
          have hD' : Nat.card D = 2 ^ 5 * 21 := hD
          simpa only [hD, Nat.reduceMul, show (5 + 1 : ℕ).choose 2 = 15 by decide] using
            gWith_extensionOfKernelOrder_two_le_relator (by decide : Odd 21) hD'
        have hB : gWith B 672 ≤ 2 * (6 * 4 ^ 6) := gWith_order672_kernel_four_le Q hQ hc
        exact (Set.ncard_le_ncard hL (classesWith_finite C 1344)).trans
          (hC.trans ((Nat.mul_le_mul_right _ hB).trans (by decide)))
  exact hb.trans (Nat.mul_le_mul_right _ g_eight_le_five)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1344_kernel_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1344_kernel_eight_le
