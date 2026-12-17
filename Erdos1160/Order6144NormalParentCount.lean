module

public import Erdos1160.FrattiniSquareParentCount
public import Erdos1160.Order6144Count
import Erdos1160.Order1024ClassBound
import all Erdos1160.NormalSylowTwoClassTwoRankBudget
import all Erdos1160.Order6144DihedralLangCount

@[expose] public section

open Finset

namespace Erdos1160

/-- The two middle rank strata of order 2048 whose normal Sylow contributions
remain after the index-two bounds at ranks seven and eight. -/
noncomputable def order2048NoncentralRankCount (d : ℕ) : ℕ :=
  gWith (fun P => ¬ Order2048CoveredNormalKernel P ∧ Group.rank P = d) 2048

private theorem order2048_noncentral_middle_le (d : ℕ) :
    order2048NoncentralRankCount d ≤ gWith (fun P => Group.rank P = d) 2048 :=
  Higman.gWith_le_of_order_cover (fun _ _ h => h.2)

private theorem order2048_noncentral_outer_zero (d : ℕ) (hd : d ≤ 4 ∨ 9 ≤ d) :
    order2048NoncentralRankCount d = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (Higman.gWith_le_of_order_cover (Q := fun _ => False) ?_).trans ?_
  · rintro P _ ⟨hn, hr⟩
    exact hn (Or.inl (hr ▸ hd))
  · simp [gWith]

theorem order2048_rank_six_parent_bound :
    gWith (fun P => Group.rank P = 6) 2048 ≤ 1237940039285380274899124224 := by
  have hp : gWith (fun P => Group.rank P = 5) 1024 ≤ 2 ^ 60 :=
    (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 1024)).trans
      order1024_classes_le_two_pow60
  exact (rank_class_count_le_index_two_parent 5 5 (by decide)).trans
    ((Nat.mul_le_mul_right _ hp).trans_eq (by decide))

theorem order2048_rank_seven_parent_bound :
    gWith (fun P => Group.rank P = 7) 2048 ≤ 3525380788710313828548608 :=
  (rank_class_count_le_index_two_parent 6 4 (by decide)).trans
    ((Nat.mul_le_mul_right _ order1024_rank_6_dihedral_kernel_classes_le).trans_eq (by decide))

theorem order2048_rank_eight_parent_bound :
    gWith (fun P => Group.rank P = 8) 2048 ≤ 151587266887362122088448 :=
  (rank_class_count_le_index_two_parent 7 3 (by decide)).trans
    ((Nat.mul_le_mul_right _ order1024_rank_seven_classes_le).trans_eq (by decide))

theorem order6144_normal_remainder_le_two_ranks :
    order6144NormalRemainder ≤ 653089340175465919174148096 +
      37 * order2048NoncentralRankCount 5 + 105 * order2048NoncentralRankCount 6 := by
  let R := order2048NoncentralRankCount
  let w (d : ℕ) := 2 ^ d + frattiniThreeWeight d
  change (∑ d ∈ range 12, w d * R d) ≤ _
  have hsplit : (∑ d ∈ range 12, w d * R d) =
      w 5 * R 5 + w 6 * R 6 + w 7 * R 7 + w 8 * R 8 := by
    simp only [sum_range_succ, sum_range_zero]
    have h0 (d : ℕ) (hd : d ≤ 4 ∨ 9 ≤ d) : R d = 0 := order2048_noncentral_outer_zero d hd
    rw [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 3 (by decide), h0 4 (by decide),
      h0 9 (by decide), h0 10 (by decide), h0 11 (by decide)]
    simp only [mul_zero, add_zero, zero_add]
  have h7 : R 7 ≤ 3525380788710313828548608 :=
    (order2048_noncentral_middle_le 7).trans order2048_rank_seven_parent_bound
  have h8 : R 8 ≤ 151587266887362122088448 :=
    (order2048_noncentral_middle_le 8).trans order2048_rank_eight_parent_bound
  rw [hsplit, show w 5 = 37 by decide +kernel, show w 6 = 105 by decide +kernel,
    show w 7 = 169 by decide +kernel, show w 8 = 378 by decide +kernel]
  change _ ≤ 653089340175465919174148096 + 37 * R 5 + 105 * R 6
  omega

theorem order6144_count_le_two_middle_ranks :
    g 6144 ≤ 2363815009764374347690663936 +
      37 * order2048NoncentralRankCount 5 + 105 * order2048NoncentralRankCount 6 := by
  have h := order6144_count_le
  have hR := order6144_normal_remainder_le_two_ranks
  omega

end Erdos1160
