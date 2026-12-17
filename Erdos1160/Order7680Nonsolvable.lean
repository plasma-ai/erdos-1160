module

public import Erdos1160.FifteenExtensionReduction

import Erdos1160.FifteenSmallActionCover
import Erdos1160.FivePointGenerators
import Erdos1160.FrattiniInvolutiveLiftCount
import all Erdos1160.Order1920Nonsolvable
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp

/-!
# Nonsolvable groups of order 7680

The binary core has order 128 for the alternating quotient and order 64 for
the symmetric quotient. In both cases a Sylow five-subgroup of the kernel
automorphism group has order at most five.
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- For a small binary kernel, a generating pair of orders two and dividing five
bounds the action data. The binary Sylow subgroup of the quotient bounds the
number of relator corrections. -/
theorem gWith_five_point_extension_le_of_small_binary_kernel
    (Q : Type) [Group Q] [Finite Q] {n b : ℕ} (hn : n ≤ 7)
    (hQ : Nat.card Q = 2 ^ b * 15)
    (hgen : ∃ q : Fin 2 → Q, Subgroup.closure (Set.range q) = ⊤ ∧
      orderOf (q 0) = 2 ∧ q 1 ^ 5 = 1) :
    gWith (ExtensionOfKernelOrder (2 ^ n) Q) (2 ^ n * (2 ^ b * 15)) ≤
      g (2 ^ n) * ((4 * (n + 1) * 2 ^ (n ^ 2 / 2) * 5) * (2 ^ n) ^ (b + 1).choose 2) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  apply gWith_by_kernel_le P (2 ^ n) (2 ^ n * (2 ^ b * 15)) _
    (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩)
  intro N hN
  have hPN : IsPGroup 2 N := IsPGroup.of_card hN
  exact gWith_order1920_five_point_fixed_kernel_le N Q hN hQ hgen
    (card_mulAut_frattini_involutive_le_of_card N hPN hN)
    (fun R => card_sylow_mulAut_le_of_binary_rank_at_most_seven hN hn (Or.inr rfl) R)

/-- The alternating quotient has a binary kernel of order 128. -/
theorem gWith_order7680_alternating_five_le :
    gWith (ExtensionOfKernelOrder 128 (alternatingGroup (Fin 5))) 7680 ≤ 413008233327545548800 := by
  have hQ : Nat.card (alternatingGroup (Fin 5)) = 2 ^ 2 * 15 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  exact (gWith_five_point_extension_le_of_small_binary_kernel _ (n := 7) (by decide) hQ
    exists_generators_alternating_five_with_order_two_and_fifth_power).trans
    (Nat.mul_le_mul_right _ g_one_hundred_twenty_eight_le_73365)

/-- The symmetric quotient has a binary kernel of order 64. -/
theorem gWith_order7680_symmetric_five_le :
    gWith (ExtensionOfKernelOrder 64 (Perm (Fin 5))) 7680 ≤ 673378216284436561920 := by
  have hQ : Nat.card (Perm (Fin 5)) = 2 ^ 3 * 15 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  exact (gWith_five_point_extension_le_of_small_binary_kernel _ (n := 6) (by decide) hQ
    exists_generators_symmetric_five_with_order_two_and_fifth_power).trans
    (Nat.mul_le_mul_right _ g_sixty_four_le_267)

/-- The two core quotient families cover all nonsolvable classes of order 7680. -/
theorem gWith_order7680_nonsolvable_le :
    gWith (fun E => ¬ Group.IsSolvable E) 7680 ≤ 1086386449611982110720 :=
  (gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts 9).trans
    (Nat.add_le_add gWith_order7680_alternating_five_le gWith_order7680_symmetric_five_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_order7680_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order7680_nonsolvable_le
