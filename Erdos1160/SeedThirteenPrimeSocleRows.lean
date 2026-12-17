module

public import Erdos1160.SeedThirteenPrimeSocleFirstCounts
public import Erdos1160.SeedThirteenPrimeSocleSecondCounts
public import Erdos1160.SeedThirteenPrimeSocleThirdCounts
public import Erdos1160.SeedThirteenPrimeSocleFourthCounts

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def primeSocleCharge : ℕ → ℕ
  | 4284 => 6317215776
  | 4368 => 2659901568
  | 4560 => 5832192
  | 4704 => 13895762313216
  | 4860 => 2163781168236
  | 5280 => 2858402152022016
  | 5508 => 7856015218848
  | 5544 => 463014720
  | 6120 => 253634231952
  | 6552 => 1422002880
  | 6732 => 6317215776
  | 6960 => 7939584
  | 7260 => 5227260
  | 7344 => 315403002648576
  | 7728 => 76696704
  | 7956 => 6317215776
  | _ => 0

theorem nonsolvable_le_primeSocleCharge {n : ℕ} (hn : n ∈ primeSocleRows) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ primeSocleCharge n := by
  simp only [primeSocleRows, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact primeSocle_nonsolvable_4284
  · exact primeSocle_nonsolvable_4368
  · exact primeSocle_nonsolvable_4560
  · exact primeSocle_nonsolvable_4704
  · exact primeSocle_nonsolvable_4860
  · exact primeSocle_nonsolvable_5280
  · exact primeSocle_nonsolvable_5508
  · exact primeSocle_nonsolvable_5544
  · exact primeSocle_nonsolvable_6120
  · exact primeSocle_nonsolvable_6552
  · exact primeSocle_nonsolvable_6732
  · exact primeSocle_nonsolvable_6960
  · exact primeSocle_nonsolvable_7260
  · exact primeSocle_nonsolvable_7344
  · exact primeSocle_nonsolvable_7728
  · exact primeSocle_nonsolvable_7956

theorem sum_nonsolvable_primeSocleRows :
    ∑ n ∈ primeSocleRows, gWith (fun G => ¬ Group.IsSolvable G) n ≤ 3197997939865080 := by
  exact (Finset.sum_le_sum fun _ hn => nonsolvable_le_primeSocleCharge hn).trans_eq (by decide +kernel)

/-- Charge the covered rows in any nonsolvable subtotal. -/
theorem nonsolvable_sum_le_after_primeSocleRows (R : Finset ℕ) :
    ∑ n ∈ R, gWith (fun G => ¬ Group.IsSolvable G) n ≤
      (∑ n ∈ R \ primeSocleRows, gWith (fun G => ¬ Group.IsSolvable G) n) + 3197997939865080 := by
  let F := fun n => gWith (fun G => ¬ Group.IsSolvable G) n
  have h := sum_sdiff (inter_subset_left (s₂ := primeSocleRows) (s₁ := R)) (f := F)
  have he : R \ (R ∩ primeSocleRows) = R \ primeSocleRows := by ext n; simp
  rw [he] at h
  change ∑ n ∈ R, F n ≤ _
  rw [← h]
  exact Nat.add_le_add_left ((sum_le_sum_of_subset (inter_subset_right (s₁ := R))).trans
    sum_nonsolvable_primeSocleRows) _

end Erdos1160.SeedThirteen
