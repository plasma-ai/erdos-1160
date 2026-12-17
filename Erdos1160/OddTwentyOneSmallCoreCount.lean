module

public import Erdos1160.OddTwentyOneActionCover
public import Erdos1160.OddTwentyOneRelativeCount

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.RestrictedQuotientExtensionCount
import Mathlib.Tactic.Ring

/-!
# The order-168 quotient family at odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

local instance oddTwentyOneSmallCoreCountPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The group is an extension of a quotient of order 168 with eight Sylow
seven subgroups by a binary kernel of order `2 ^ r`. -/
def OddTwentyOneSmallCoreQuotientFamily (r : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 168 ∧ Nat.card (Sylow 7 Q) = 8 ∧
    ExtensionOfKernelOrder (2 ^ r) Q E

private theorem gWith_odd_twenty_one_small_core_fixed_quotient_le
    (r : ℕ) (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 168)
    (h8 : Nat.card (Sylow 7 Q) = 8) :
    gWith (ExtensionOfKernelOrder (2 ^ r) Q) (2 ^ r * 168) ≤
      g (2 ^ r) * 2 ^ (r * r + 28 * r + 3) := by
  rw [← hQ]
  apply gWith_by_kernel_le (fun N E => Nonempty (_root_.GroupExtension N E Q))
  · rintro N N' E e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let P : Sylow 7 Q := Classical.choice inferInstance
    let H := Subgroup.normalizer (P : Set Q)
    have hidx : H.index = 8 := P.card_eq_index_normalizer.symm.trans h8
    have hH : Nat.card H = 21 := by
      have h := H.card_mul_index
      rw [hidx, hQ] at h
      omega
    have hcop : (Nat.card N).Coprime 21 := by
      rw [hN]
      exact (by decide : Nat.Coprime 2 21).pow_left r
    obtain ⟨A, hA, hcover⟩ := exists_odd_twenty_one_action_range_predicate hN hH
    have hchart := gWith_extension_168_relativeHall_le_of_action_cover N Q hQ P h8 hcop
      (fun f => A f.range) hcover
    have hAut := card_mulAut_le_of_card_two_pow N hN
    rw [hN] at hchart
    calc
      _ ≤ _ := hchart
      _ ≤ 2 ^ (4 * r + 3) * (2 ^ r) ^ r * (2 ^ r) ^ 24 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hAut)
      _ = _ := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring

/-- At odd part twenty-one, the order-168 quotient family costs at most
`r * r + 28 * r + 16` binary digits beyond the binary kernel class. -/
theorem gWith_odd_twenty_one_small_core_quotient_le (r : ℕ) :
    gWith (OddTwentyOneSmallCoreQuotientFamily r) (2 ^ r * 168) ≤
      g (2 ^ r) * 2 ^ (r * r + 28 * r + 16) := by
  have hcover := gWith_extensionOfKernelOrder_by_restricted_quotient_le
    (fun Q => Nat.card (Sylow 7 Q) = 8) (2 ^ r) 168 _
      (gWith_odd_twenty_one_small_core_fixed_quotient_le r)
  have hQ : gWith (fun Q => Nat.card (Sylow 7 Q) = 8) 168 ≤ 2 ^ 13 := calc
    _ ≤ g 168 := Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 168)
    _ ≤ 5512 := g_one_hundred_sixty_eight_le
    _ ≤ _ := by decide
  calc
    _ ≤ gWith (fun Q => Nat.card (Sylow 7 Q) = 8) 168 *
        (g (2 ^ r) * 2 ^ (r * r + 28 * r + 3)) := hcover
    _ ≤ 2 ^ 13 * (g (2 ^ r) * 2 ^ (r * r + 28 * r + 3)) := Nat.mul_le_mul_right _ hQ
    _ = g (2 ^ r) * 2 ^ (13 + (r * r + 28 * r + 3)) := by
      rw [pow_add]
      ring
    _ = _ := by
      rw [show 13 + (r * r + 28 * r + 3) = r * r + 28 * r + 16 by omega]

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_twenty_one_small_core_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_twenty_one_small_core_quotient_le
