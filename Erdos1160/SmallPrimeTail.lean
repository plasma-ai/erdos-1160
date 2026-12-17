module

public import Erdos1160.SmallPrimeGeneratorCount
public import Erdos1160.SmallPrimeWeightedTail

/-!
# The complete small odd-prime tail
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The cutoff for all four small odd primes, including the normal Sylow
subgroup contributions. -/
def smallPrimeTailCutoff (M C : ℕ) : ℕ :=
  max (smallPrimeBothNonnormalKernelWeightCutoff M C)
    (max 9 (max (M + 2) (max (Nat.log 2 (128 * C * C) + 2)
      (Nat.log 2 (128 * C ^ 3) + 2))))

/-- The four small odd-prime contributions satisfy the required budget
from the 2-group upper bound. -/
theorem smallPrimeOddPartBound_of_powerUpperBound {M C : ℕ} (hpower : PowerUpperBound M C) :
    SmallPrimeOddPartBound (smallPrimeTailCutoff M C) := by
  apply smallPrimeOddPartBound_of_both_nonnormal_small_primes hpower
  refine smallPrimeBothNonnormalBound_of_prime_kernel_weights hpower (fun p hp a => ?_)
  have hsmall : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    simpa only [mem_insert, mem_singleton] using hp
  have hsubset : classesWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) (p * 2 ^ a) ⊆
      classesWith (fun G => ¬ HasNormalSylowTwo G) (p * 2 ^ a) := by
    rintro _ ⟨G, ⟨hG, _, htwo⟩, rfl⟩
    exact ⟨G, ⟨hG, htwo⟩, rfl⟩
  exact (Set.ncard_le_ncard hsubset (classesWith_finite _ _)).trans
    (gWith_small_prime_nonnormal_two_le_of_bound hsmall le_rfl)

end Erdos1160

/-- info: 'Erdos1160.smallPrimeOddPartBound_of_powerUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.smallPrimeOddPartBound_of_powerUpperBound
