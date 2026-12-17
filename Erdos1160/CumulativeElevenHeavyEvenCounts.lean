module

public import Erdos1160.Order1280Count
public import Erdos1160.Order1792DihedralCount
public import Erdos1160.Order256RankBudget

/-!
# The order-1280 and order-1792 terms at exponent eleven

Both counts use the order-256 bound for their normal Sylow families.
-/

@[expose] public section

namespace Erdos1160

/-- Order 1280 contributes at most 2,809,546,419,547 classes. -/
theorem order1280_count_le : g 1280 ≤ 2809546419547 := by
  calc
    _ ≤ 263 * g 256 + 1161738321920 := order1280_le_of_order256
    _ ≤ 263 * 6265430029 + 1161738321920 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ order256_count_le) _
    _ ≤ _ := by decide +kernel

/-- Order 1792 contributes at most 5,040,746,655,093 classes. -/
theorem order1792_count_le : g 1792 ≤ 5040746655093 := by
  calc
    _ ≤ 265 * g 256 + 3380407697408 := order1792_le
    _ ≤ 265 * 6265430029 + 3380407697408 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ order256_count_le) _
    _ ≤ _ := by decide +kernel

/-- The two upper-half orders whose two-part is 256 contribute at most
7,850,293,074,640 classes. -/
theorem order1280_add_order1792_count_le : g 1280 + g 1792 ≤ 7850293074640 :=
  Nat.add_le_add order1280_count_le order1792_count_le

/-- The combined contribution fits within the exponent-eleven budget. -/
theorem order1280_add_order1792_le_two_pow43 : g 1280 + g 1792 ≤ 2 ^ 43 :=
  order1280_add_order1792_count_le.trans (by decide +kernel)

/-- The upper-half subtotal over all remaining orders divisible by 256
is bounded by the sum of the two verified counts. -/
theorem cumulative_eleven_other_upper_multiples_of_256_le :
    (∑ n ∈ ((Finset.Ico 1025 2048).erase 1536).filter (fun n => 256 ∣ n), g n) ≤ 7850293074640 := by
  have horders : ((Finset.Ico 1025 2048).erase 1536).filter (fun n => 256 ∣ n) =
      {1280, 1792} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hne, hlo, hhi⟩, k, rfl⟩
      omega
    · rintro (rfl | rfl) <;> decide
  rw [horders, Finset.sum_insert (by decide), Finset.sum_singleton]
  exact order1280_add_order1792_count_le

/-- It suffices to bound the other upper-half orders whose two-part is
smaller than 256 by the residual allowance. -/
theorem cumulative_eleven_other_upper_le_of_nonmultiples_of_256
    (h : (∑ n ∈ ((Finset.Ico 1025 2048).erase 1536).filter (fun n => ¬ 256 ∣ n), g n) ≤
      555099660346672) :
    (∑ n ∈ (Finset.Ico 1025 2048).erase 1536, g n) ≤ 2 ^ 49 := by
  let I := (Finset.Ico 1025 2048).erase 1536
  let P (n : ℕ) := 256 ∣ n
  have hpart : (∑ n ∈ I.filter P, g n) ≤ 7850293074640 :=
    cumulative_eleven_other_upper_multiples_of_256_le
  calc
    (∑ n ∈ I, g n) = (∑ n ∈ I.filter P, g n) + ∑ n ∈ I.filter (fun n => ¬ P n), g n :=
      (Finset.sum_filter_add_sum_filter_not I P g).symm
    _ ≤ 7850293074640 + 555099660346672 := Nat.add_le_add hpart h
    _ ≤ 2 ^ 49 := by decide +kernel

/-- info: 'Erdos1160.order1280_add_order1792_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order1280_add_order1792_count_le

end Erdos1160
