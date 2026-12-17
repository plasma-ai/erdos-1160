module

public import Erdos1160.CumulativePredecessor
public import Erdos1160.DyadicThreeCarry
public import Erdos1160.HigmanMiddleComparator

/-!
# Cumulative comparison at exponents 33 through 48

The positive older dyadic orders charge to the normal Sylow three
classes. The rest of the count consists of the odd-part-three family
and the other orders. The odd-part-three family has an absolute
allowance in the first interval and a disjoint allowance in the second.
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

/-- The nonpower subtotal apart from odd part three, with order one included. -/
noncomputable def middleOtherOrderCount (m : ℕ) : ℕ :=
  g 1 + ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1 ∧ oddPart n ≠ 3, g n

/-- The mixed count with odd part three below the threshold. -/
noncomputable def middleOddPartThreeCount (m : ℕ) : ℕ :=
  ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, g n

/-- Separating out odd part three and charging the older dyadic orders
gives three halves of the odd-part-three count plus the other orders. -/
theorem two_mul_without_predecessor_le_middle_families {m : ℕ} (hm : 2 ≤ m) :
    2 * cumulativeWithoutPredecessor m ≤
      3 * middleOddPartThreeCount m + 2 * middleOtherOrderCount m := by
  have hsplit :
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n) =
        middleOddPartThreeCount m +
          ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1 ∧ oddPart n ≠ 3, g n := by
    unfold middleOddPartThreeCount
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h3 : oddPart n = 3 <;> simp [h3]
  have hnormal : (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith (HasNormalPrime 3) n) ≤
      middleOddPartThreeCount m := by
    refine sum_le_sum fun n _ => ?_
    exact Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite _)
  have htotal := two_mul_cumulative_le_of_normal_three hm
  rw [cumulative_eq_without_predecessor_add (by omega), hsplit] at htotal
  unfold middleOtherOrderCount
  omega

/-- The nonpower budgets needed for the large middle exponents. The
odd-part-three allowance changes from absolute to relative at 42. -/
def MiddleCumulativeFamilyBounds : Prop :=
  ∀ m, 33 ≤ m → m ≤ 48 →
    2 * (middleHigmanDenominator m * middleOtherOrderCount m) ≤ middleHigmanNumerator m ∧
    (if m ≤ 41 then
      16 * (middleHigmanDenominator m * middleOddPartThreeCount m) ≤ middleHigmanNumerator m
    else
      8 * middleOddPartThreeCount m ≤ g (2 ^ m) - g (2 ^ (m - 1)))

/-- The two nonpower count bounds and the verified dyadic charge give the
strict middle comparison for every exponent from 33 through 48. -/
theorem cumulative_middle_large_of_family_bounds {m : ℕ} (hm : 33 ≤ m) (hm' : m ≤ 48)
    (h : MiddleCumulativeFamilyBounds) : ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  refine cumulative_lt_of_without_predecessor_lt (by omega) ?_
  let D := middleHigmanDenominator m
  let N := middleHigmanNumerator m
  let A := D * cumulativeWithoutPredecessor m
  let T := D * middleOddPartThreeCount m
  let O := D * middleOtherOrderCount m
  let W := D * (g (2 ^ m) - g (2 ^ (m - 1)))
  have hA : 2 * A ≤ 3 * T + 2 * O := by
    have hscaled := Nat.mul_le_mul_left D (two_mul_without_predecessor_le_middle_families (m := m) (by omega))
    simpa only [A, T, O, Nat.mul_add, Nat.mul_left_comm D] using hscaled
  have hN : 0 < N := middleHigmanNumerator_pos (by omega) hm'
  have hW : 255 * N ≤ 256 * W := middle_higman_gap_bound (by omega) hm'
  have hO : 2 * O ≤ N := (h m hm hm').1
  have hT : 8 * T ≤ W := by
    have ht := (h m hm hm').2
    by_cases hearly : m ≤ 41
    · rw [ite_eq_left hearly] at ht
      change 16 * T ≤ N at ht
      omega
    · rw [ite_eq_right hearly] at ht
      have hscaled := Nat.mul_le_mul_left D ht
      simpa only [T, W, Nat.mul_left_comm D] using hscaled
  have hgap : A < W := by omega
  exact Nat.lt_of_mul_lt_mul_left hgap

/-- The previous comparison range and the large middle budgets give the
finite cumulative input up to exponent 48. -/
theorem finiteCumulative_49_of_middle_budgets (hearly : FiniteCumulative 33)
    (h : MiddleCumulativeFamilyBounds) : FiniteCumulative 49 := by
  intro m hm hm'
  by_cases hm33 : 33 ≤ m
  · exact cumulative_middle_large_of_family_bounds hm33 (by omega) h
  · exact hearly m hm (by omega)

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_49_of_middle_budgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_49_of_middle_budgets
