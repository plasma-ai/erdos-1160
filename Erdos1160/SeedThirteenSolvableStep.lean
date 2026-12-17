module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Solvable
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem solvable_le_all (n : ℕ) : gWith (fun G => Group.IsSolvable G) n ≤ g n :=
  Set.ncard_le_ncard (Set.image_mono fun _ hG => hG.1) (classes_finite n)

private def chiefStep (cap : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ d ∈ solvableChiefDivisors n, let q := n / d
    cap q * (refinedChiefActionCount d q * d ^ (padicValNat d.minFac q + 1).choose 2)

private theorem solvable_le_chiefStep {cap : ℕ → ℕ} {n : ℕ} (hn : 1 < n)
    (hc : ∀ d ∈ solvableChiefDivisors n, gWith (fun G => Group.IsSolvable G) (n / d) ≤ cap (n / d)) :
    gWith (fun G => Group.IsSolvable G) n ≤ chiefStep cap n := by
  have h := gWith_solvable_le_sum_refined_chief_factors n hn
  rw [← solvableChiefDivisors_eq] at h
  refine h.trans (sum_le_sum fun d hd => ?_)
  have hh := hd
  rw [solvableChiefDivisors_eq] at hh
  obtain ⟨_, hp⟩ := mem_filter.mp hh
  dsimp only
  rw [Nat.factorization_def (n / d) (Nat.minFac_prime hp.one_lt.ne')]
  exact Nat.mul_le_mul_right _ (hc d hd)

end Erdos1160.SeedThirteen
