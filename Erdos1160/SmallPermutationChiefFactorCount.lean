module

public import Erdos1160.ChiefFactorWeight
public import Erdos1160.GeneratorTupleQuotientCover

import all Erdos1160.FullIndexPrimeSylowCount

/-!
# Permutation actions with small degree
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- All groups of order (n) with a faithful action on (k) points fit the
chief-factor envelope when the permutation target has order at most (n^2). -/
theorem gWith_of_embeds_perm_le_chiefFactorEnvelope {k n : ℕ} (hk : k.factorial ≤ n ^ 2) :
    gWith (fun G => ∃ f : G →* Equiv.Perm (Fin k), Function.Injective f) n ≤
      chiefFactorEnvelope n := by
  let P (G : FiniteGrp.{0}) : Prop := ∃ f : G →* Equiv.Perm (Fin k), Function.Injective f
  let d := n.primeFactorsList.length
  have hcover : classesWith P n ⊆ classesWith (fun G => P G ∧ Group.rank G ≤ d) n := by
    apply Set.image_mono
    rintro G ⟨hG, hf⟩
    refine ⟨hG, hf, ?_⟩
    simpa only [d, hG] using rank_le_prime_factor_length G
  have hweight : 0 < chiefFactorWeight n := by
    unfold chiefFactorWeight
    exact Finset.prod_pos fun p hp => pow_pos ((Nat.prime_of_mem_primeFactors hp).pos) _
  calc
    _ ≤ gWith (fun G => P G ∧ Group.rank G ≤ d) n :=
      Set.ncard_le_ncard hcover (classesWith_finite _ n)
    _ ≤ k.factorial ^ d := gWith_of_embeds_perm_rank_le k n d
    _ ≤ (n ^ 2) ^ d := Nat.pow_le_pow_left hk _
    _ = n ^ (2 * d) := (pow_mul n 2 d).symm
    _ ≤ chiefFactorEnvelope n := by
      change n ^ (2 * d) ≤ n ^ (2 * d) * chiefFactorWeight n
      calc
        _ = n ^ (2 * d) * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hweight

end Erdos1160

/-- info: 'Erdos1160.gWith_of_embeds_perm_le_chiefFactorEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_of_embeds_perm_le_chiefFactorEnvelope
