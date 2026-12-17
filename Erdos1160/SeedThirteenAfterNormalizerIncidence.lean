module

public import Erdos1160.SeedThirteenNormalizerIncidenceRows

public section

open Finset

namespace Erdos1160.SeedThirteen

/-- Remove the four incidence orders from an arbitrary nonsolvable subtotal. -/
theorem nonsolvable_sum_le_after_incidenceOrders (R : Finset ℕ) :
    ∑ n ∈ R, gWith (fun G => ¬ Group.IsSolvable G) n ≤
      (∑ n ∈ R \ incidenceOrders, gWith (fun G => ¬ Group.IsSolvable G) n) + 2632499819448 := by
  let F := fun n => gWith (fun G => ¬ Group.IsSolvable G) n
  have h := sum_sdiff (inter_subset_left (s₁ := R) (s₂ := incidenceOrders)) (f := F)
  have he : R \ (R ∩ incidenceOrders) = R \ incidenceOrders := by ext n; simp
  rw [he] at h
  change ∑ n ∈ R, F n ≤ _
  rw [← h]
  exact Nat.add_le_add_left ((sum_le_sum_of_subset (inter_subset_right (s₁ := R))).trans
    sum_nonsolvable_incidenceOrders) _

end Erdos1160.SeedThirteen
