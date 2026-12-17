module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Solvable
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

/-!
# Finite chief-factor counts from quotient bounds

At an order where every group is solvable, the refined chief-factor
recurrence bounds the full class count.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- At an order where every group is solvable, every class contributes to
the solvable class count. -/
theorem g_le_solvable_classes_of_cover {n : ℕ}
    (hsolv : ∀ G : FiniteGrp.{0}, Nat.card G = n → Group.IsSolvable G) :
    g n ≤ gWith (fun Q => Group.IsSolvable Q) n := by
  apply Set.ncard_le_ncard _ (classesWith_finite _ _)
  rintro _ ⟨G, hG, rfl⟩
  exact ⟨G, ⟨hG, hsolv G hG⟩, rfl⟩

/-- The possible orders of an elementary chief factor. -/
def finiteChiefOrders (n : ℕ) : Finset ℕ :=
  n.primeFactors.biUnion fun p => (Icc 1 (padicValNat p n)).image fun r => p ^ r

/-- The coefficient for a chief factor of order `d` in the refined recurrence. -/
def finiteChiefCoefficient (n d : ℕ) : ℕ :=
  let q := n / d
  (if d = 2 then 1 else if d = 3 then 2 ^ padicValNat 2 q else q) * d ^ (padicValNat d.minFac q + 1).choose 2

/-- Upper bounds on the quotient counts bound the full group count when
the solvability criterion holds. -/
theorem g_le_sum_finiteChiefQuotients {n : ℕ} (hn : 1 < n)
    (hsolv : ∀ G : FiniteGrp.{0}, Nat.card G = n → Group.IsSolvable G)
    (S : Finset ℕ) (hS : finiteChiefOrders n = S) (cap : ℕ → ℕ)
    (hcap : ∀ d ∈ S, g (n / d) ≤ cap d) :
    g n ≤ ∑ d ∈ S, cap d * finiteChiefCoefficient n d := by
  refine (g_le_solvable_classes_of_cover hsolv).trans ?_
  have h := gWith_solvable_le_sum_refined_chief_factors n hn
  have heq : solvableChiefDivisors n = S := hS
  rw [← solvableChiefDivisors_eq, heq] at h
  refine h.trans (sum_le_sum fun d hd => ?_)
  have hd' := hd
  rw [← heq, solvableChiefDivisors_eq] at hd'
  have hpow := (mem_filter.mp hd').2
  have hg : gWith (fun Q => Group.IsSolvable Q) (n / d) ≤ g (n / d) :=
    Set.ncard_le_ncard (Set.image_mono fun _ hQ => hQ.1) (classes_finite _)
  dsimp only [finiteChiefCoefficient]
  rw [Nat.factorization_def (n / d) (Nat.minFac_prime hpow.one_lt.ne')]
  exact Nat.mul_le_mul_right _ (hg.trans (hcap d hd))

end Erdos1160
