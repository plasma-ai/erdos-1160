module

public import Erdos1160.SeedThirteenPrimeSocleRows
public import Erdos1160.SeedThirteenInverseFusionRows
public import Erdos1160.SeedThirteenRepeatedCycleRows

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def evenNonsolvableBlock : Finset ℕ := primeSocleRows ∪ inverseFusionOrders ∪ repeatedCycleOrders

theorem sum_nonsolvable_evenNonsolvableBlock :
    ∑ n ∈ evenNonsolvableBlock, gWith (fun G => ¬ Group.IsSolvable G) n ≤ 3197997941675160 := by
  have h₁ : Disjoint primeSocleRows inverseFusionOrders := by decide +kernel
  have h₂ : Disjoint (primeSocleRows ∪ inverseFusionOrders) repeatedCycleOrders := by decide +kernel
  have hz : ∑ n ∈ inverseFusionOrders, gWith (fun G => ¬ Group.IsSolvable G) n = 0 :=
    sum_eq_zero fun _ hn => nonsolvable_eq_zero_of_mem_inverseFusionOrders hn
  rw [evenNonsolvableBlock, sum_union h₂, sum_union h₁, hz, Nat.add_zero]
  exact Nat.add_le_add sum_nonsolvable_primeSocleRows sum_nonsolvable_repeatedCycleOrders

/-- Remove the thirty covered orders from an arbitrary nonsolvable subtotal. -/
theorem nonsolvable_sum_le_after_evenNonsolvableBlock (R : Finset ℕ) :
    ∑ n ∈ R, gWith (fun G => ¬ Group.IsSolvable G) n ≤
      (∑ n ∈ R \ evenNonsolvableBlock, gWith (fun G => ¬ Group.IsSolvable G) n) + 3197997941675160 := by
  let F := fun n => gWith (fun G => ¬ Group.IsSolvable G) n
  have h := sum_sdiff (inter_subset_left (s₁ := R) (s₂ := evenNonsolvableBlock)) (f := F)
  have he : R \ (R ∩ evenNonsolvableBlock) = R \ evenNonsolvableBlock := by ext n; simp
  rw [he] at h
  change ∑ n ∈ R, F n ≤ _
  rw [← h]
  exact Nat.add_le_add_left ((sum_le_sum_of_subset (inter_subset_right (s₁ := R))).trans
    sum_nonsolvable_evenNonsolvableBlock) _

end Erdos1160.SeedThirteen
