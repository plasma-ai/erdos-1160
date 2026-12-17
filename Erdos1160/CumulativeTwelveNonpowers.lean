module

public import Erdos1160.EarlyCumulativeBudgets
import all Erdos1160.CumulativeElevenUpperHalfRegular

/-!
# The nonpower subtotal at exponent twelve

The count below 2048 uses the exponent-ten excluded subtotal and the
exponent-eleven upper interval. In the upper half, a normal prime-order
Sylow subgroup pays for the orders covered by the cofactor certificate.
The remaining orders are split by their two-part.
-/

public section

open Finset

namespace Erdos1160

/-- The upper interval below order 4096. -/
def cumulativeTwelveUpperOrders : Finset ℕ := Ico 2049 4096

private theorem oddPart_ne_one_of_mem_cumulativeTwelveUpperOrders {n : ℕ} (hn : n ∈ cumulativeTwelveUpperOrders) :
    oddPart n ≠ 1 := by
  intro h
  have he := eq_two_pow_of_oddPart_eq_one h
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
  have hpow : 2 ^ n.factorization 2 < 2 ^ 12 := by
    rw [← he, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    exact hhi
  have hk : n.factorization 2 < 12 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hle : 2 ^ n.factorization 2 ≤ 2 ^ 11 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem lower_nonpowers_le_of_subtotals
    (hprefix : cumulativeWithoutPredecessor 10 ≤ 47595033716)
    (h1536 : g 1536 ≤ 2 ^ 49)
    (hupper : ∑ n ∈ (Ico 1025 2048).erase 1536, g n ≤ 2 ^ 49) :
    (∑ n ∈ Ico 1 2048 with oddPart n ≠ 1, g n) ≤ 1125947501876340 := by
  have hsubset : (Ico 1 2048).filter (fun n => oddPart n ≠ 1) ⊆
      (Ico 1 1024).erase 512 ∪ Ico 1025 2048 := by
    intro n hn
    obtain ⟨hn, hnon⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
    by_cases hs : n < 1024
    · refine mem_union_left _ (mem_erase.mpr ⟨?_, mem_Ico.mpr ⟨hlo, hs⟩⟩)
      rintro rfl
      apply hnon
      simpa only [show (2 : ℕ) ^ 9 = 512 by norm_num] using oddPart_two_pow 9
    · refine mem_union_right _ (mem_Ico.mpr ⟨?_, hhi⟩)
      have hne : n ≠ 1024 := by
        rintro rfl
        apply hnon
        simpa only [show (2 : ℕ) ^ 10 = 1024 by norm_num] using oddPart_two_pow 10
      omega
  have hd : Disjoint ((Ico 1 1024).erase 512) (Ico 1025 2048) := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    have hlo := (mem_Ico.mp hn').1
    have hhi := (mem_Ico.mp (mem_erase.mp hn).2).2
    omega
  have hfull : (∑ n ∈ Ico 1025 2048, g n) ≤ 2 ^ 50 := by
    rw [← sum_erase_add (Ico 1025 2048) g (by simp : 1536 ∈ Ico 1025 2048)]
    exact (Nat.add_le_add hupper h1536).trans_eq (by norm_num)
  calc
    _ ≤ ∑ n ∈ (Ico 1 1024).erase 512 ∪ Ico 1025 2048, g n :=
      sum_le_sum_of_subset hsubset
    _ = cumulativeWithoutPredecessor 10 + ∑ n ∈ Ico 1025 2048, g n := by
      simp only [cumulativeWithoutPredecessor, show (2 : ℕ) ^ 10 = 1024 by norm_num,
        show (2 : ℕ) ^ (10 - 1) = 512 by norm_num]
      exact sum_union hd
    _ ≤ 47595033716 + 2 ^ 50 := Nat.add_le_add hprefix hfull
    _ = _ := by norm_num

/-- The orders in the upper interval whose count uses a normal prime-order Sylow subgroup. -/
def cumulativeTwelveRegularOrders (orders : Finset ℕ) : Finset ℕ :=
  orders.filter fun n => (upperPrime n).isNone = false

/-- The remaining orders in the upper interval. -/
def cumulativeTwelveResidualOrders (orders : Finset ℕ) : Finset ℕ :=
  orders.filter fun n => ¬ (upperPrime n).isNone = false

private theorem sum_regular_orders_le (s : Finset ℕ) (hcard : s.card ≤ 2047)
    (hregular : ∀ n ∈ s, (upperPrime n).isNone = false) :
    (∑ n ∈ s, g n) ≤ 184056807424 := by
  calc
    _ ≤ ∑ _n ∈ s, 2 ^ 18 * 343 :=
      sum_le_sum fun n hn => regular_count (hregular n hn)
    _ = s.card * (2 ^ 18 * 343) := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ 2047 * (2 ^ 18 * 343) := Nat.mul_le_mul_right _ hcard
    _ = _ := by norm_num

/-- The groups at these orders contribute at most 184,056,807,424 classes. -/
theorem cumulative_twelve_regular_sum_le :
    (∑ n ∈ cumulativeTwelveRegularOrders cumulativeTwelveUpperOrders, g n) ≤ 184056807424 := by
  have hupper : cumulativeTwelveUpperOrders.card = 2047 := by rw [cumulativeTwelveUpperOrders, Nat.card_Ico]
  apply sum_regular_orders_le
  · exact (card_filter_le cumulativeTwelveUpperOrders _).trans_eq hupper
  · intro n hn
    exact (mem_filter.mp hn).2

/-- The ordinary and remaining orders partition any set of orders. -/
theorem cumulative_twelve_upper_split (orders : Finset ℕ) :
    (∑ n ∈ orders, g n) =
      (∑ n ∈ cumulativeTwelveRegularOrders orders, g n) + ∑ n ∈ cumulativeTwelveResidualOrders orders, g n :=
  (sum_filter_add_sum_filter_not orders (fun n => (upperPrime n).isNone = false) g).symm

/-- The uncounted orders whose two-part is at least 256. -/
def cumulativeTwelveHighResidualOrders : Finset ℕ :=
  (cumulativeTwelveResidualOrders cumulativeTwelveUpperOrders).filter fun n => 256 ∣ n

/-- Split a group-count sum into odd orders, even orders whose two-part
is less than 256, and orders whose two-part is at least 256. -/
theorem sum_group_counts_split_by_two_part (s : Finset ℕ) :
    (∑ n ∈ s, g n) =
      (∑ n ∈ s.filter (fun n => ¬ 256 ∣ n ∧ Odd n), g n) +
        (∑ n ∈ s.filter (fun n => ¬ 256 ∣ n ∧ ¬ Odd n), g n) +
          ∑ n ∈ s.filter (fun n => 256 ∣ n), g n := by
  have hhigh := sum_filter_add_sum_filter_not s (fun n => 256 ∣ n) g
  have hlow := sum_filter_add_sum_filter_not (s.filter fun n => ¬ 256 ∣ n) Odd g
  simp only [filter_filter] at hlow
  rw [← hhigh, ← hlow, add_comm (∑ n ∈ s.filter (fun n => 256 ∣ n), g n)]

/-- The orders with two-part at least 256 in the upper interval are among
seven explicit multiples of 256. -/
theorem cumulativeTwelveHighResidualOrders_subset :
    cumulativeTwelveHighResidualOrders ⊆ {2304, 2560, 2816, 3072, 3328, 3584, 3840} := by
  intro n hn
  obtain ⟨hn, k, rfl⟩ := mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hlo' : 9 ≤ k := by omega
  have hhi' : k ≤ 15 := by omega
  clear hn hlo hhi
  interval_cases k <;> decide

private theorem nonpower_orders_split :
    (Ico 1 4096).filter (fun n => oddPart n ≠ 1) =
      (Ico 1 2048).filter (fun n => oddPart n ≠ 1) ∪ cumulativeTwelveUpperOrders := by
  ext n
  constructor
  · intro hn
    obtain ⟨hn, hnon⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
    by_cases hsmall : n < 2048
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hsmall⟩, hnon⟩)
    have hne : n ≠ 2048 := by
      rintro rfl
      apply hnon
      simpa only [show (2 : ℕ) ^ 11 = 2048 by norm_num] using oddPart_two_pow 11
    exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hhi⟩)
  · intro hn
    rcases mem_union.mp hn with hn | hn
    · obtain ⟨hn, hnon⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, by omega⟩, hnon⟩
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hhi⟩, oddPart_ne_one_of_mem_cumulativeTwelveUpperOrders hn⟩

/-- The nonpower subtotal is bounded by the remaining upper orders plus
the verified contributions from the earlier and regular orders. -/
theorem cumulative_twelve_nonpowers_le_add_residual {B : ℕ}
    (hprefix : cumulativeWithoutPredecessor 10 ≤ 47595033716)
    (h1536 : g 1536 ≤ 2 ^ 49)
    (hupper : ∑ n ∈ (Ico 1025 2048).erase 1536, g n ≤ 2 ^ 49)
    (hresidual : (∑ n ∈ cumulativeTwelveResidualOrders cumulativeTwelveUpperOrders, g n) ≤ B) :
    (∑ n ∈ Ico 1 (2 ^ 12) with oddPart n ≠ 1, g n) ≤ 1126131558683764 + B := by
  have hd : Disjoint ((Ico 1 2048).filter (fun n => oddPart n ≠ 1)) cumulativeTwelveUpperOrders := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    have hlo := (mem_Ico.mp hn').1
    have hhi := (mem_Ico.mp (mem_filter.mp hn).1).2
    omega
  rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]
  let earlier := ∑ n ∈ Ico 1 2048 with oddPart n ≠ 1, g n
  calc
    _ = ∑ n ∈ (Ico 1 2048).filter (fun n => oddPart n ≠ 1) ∪ cumulativeTwelveUpperOrders, g n :=
      congrArg (fun s : Finset ℕ => ∑ n ∈ s, g n) nonpower_orders_split
    _ = earlier + ∑ n ∈ cumulativeTwelveUpperOrders, g n := sum_union hd
    _ = earlier + ((∑ n ∈ cumulativeTwelveRegularOrders cumulativeTwelveUpperOrders, g n) +
          ∑ n ∈ cumulativeTwelveResidualOrders cumulativeTwelveUpperOrders, g n) :=
      congrArg (earlier + ·) (cumulative_twelve_upper_split cumulativeTwelveUpperOrders)
    _ ≤ _ := (Nat.add_le_add (lower_nonpowers_le_of_subtotals hprefix h1536 hupper)
      (Nat.add_le_add cumulative_twelve_regular_sum_le hresidual)).trans_eq (by omega)

/-- The earlier comparison and the remaining upper orders suffice for the
strict comparison at exponent twelve. -/
theorem cumulative_twelve_nonpowers_le_of_residual
    (hprefix : cumulativeWithoutPredecessor 10 ≤ 47595033716)
    (h1536 : g 1536 ≤ 2 ^ 49)
    (hupper : ∑ n ∈ (Ico 1025 2048).erase 1536, g n ≤ 2 ^ 49)
    (hresidual : (∑ n ∈ cumulativeTwelveResidualOrders cumulativeTwelveUpperOrders, g n) ≤ 567137792646169364102) :
    (∑ n ∈ Ico 1 (2 ^ 12) with oddPart n ≠ 1, g n) ≤ 567138918777728047866 :=
  (cumulative_twelve_nonpowers_le_add_residual hprefix h1536 hupper hresidual).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.cumulative_twelve_nonpowers_le_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_nonpowers_le_of_residual
