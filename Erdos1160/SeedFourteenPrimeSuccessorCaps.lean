module

public import Erdos1160.PrimeSuccessorInvolutionCount

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem gWith_order12180_simple_le :
    gWith (fun G => IsSimpleGroup G) 12180 ≤ 606917269909048575 := by
  apply (simple_le_involutions_of_full_even_normalizer (n := 12180) (p := 29) (a := 420) (h := 406)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
  have h := card_prime_order_permutations_le_type_sum (d := 30) Nat.prime_two
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  exact h.trans (by decide +kernel)

theorem gWith_order14880_simple_le :
    gWith (fun G => IsSimpleGroup G) 14880 ≤ 22481059424730751231 := by
  apply (simple_le_involutions_of_full_even_normalizer (n := 14880) (p := 31) (a := 480) (h := 465)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
  have h := card_prime_order_permutations_le_type_sum (d := 32) Nat.prime_two
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  exact h.trans (by decide +kernel)

end Erdos1160.SeedFourteen
