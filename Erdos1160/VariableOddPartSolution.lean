module

public import Erdos1160.ActualBinaryProfileSolution
public import Erdos1160.VariableOddBinaryLightTail

/-! # The moving cutoff after both variable odd-part ranges -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The two relative Higman budgets cover complementary binary exponents. -/
def VariableOddOrder (m n : ℕ) : Prop :=
  VariableOddCoreOrder m n ∨ VariableOddBinaryLightOrder m n

open Classical in
theorem eventually_mul_sum_variable_odd_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with VariableOddOrder m n, g n) ≤ g (2 ^ m) := by
  filter_upwards [eventually_mul_sum_variable_odd_core_le hpower (2 * L),
    eventually_mul_sum_variable_odd_binary_light_le hpower (2 * L)] with m hcore hlight
  let I := Ico 1 (2 ^ m)
  let A := I.filter (VariableOddCoreOrder m)
  let B := I.filter (VariableOddBinaryLightOrder m)
  have hdisjoint : Disjoint A B := by
    apply disjoint_left.mpr
    intro n hnA hnB
    have ha := (mem_filter.mp hnA).2.2.1
    have hb := (mem_filter.mp hnB).2.1
    exact (not_lt_of_ge ha) hb
  have hunion : I.filter (VariableOddOrder m) = A ∪ B := by
    ext n
    simp [I, A, B, VariableOddOrder, and_or_left]
  change L * (∑ n ∈ I.filter (VariableOddOrder m), g n) ≤ g (2 ^ m)
  rw [hunion, sum_union hdisjoint, Nat.mul_add]
  rw [Nat.mul_assoc] at hcore hlight
  change 2 * (L * ∑ n ∈ A, g n) ≤ g (2 ^ m) at hcore
  change 2 * (L * ∑ n ∈ B, g n) ≤ g (2 ^ m) at hlight
  omega

/-- Beyond one diverging cutoff, only classes outside both order ranges and the counted profiles need a bound. -/
theorem exists_odd_part_cutoff_after_variable_orders :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ (a : ℕ → ℕ → ℕ) (Q K : ℕ),
      (∀ᶠ m : ℕ in atTop, MovingNonsolvableOutsideActualProfilesAt VariableOddOrder b (a m) Q K m) →
        ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  exists_odd_part_cutoff_after_orders_and_actual_profiles VariableOddOrder
    (eventually_mul_sum_variable_odd_le powerUpperBound_effective)

end Erdos1160

/-- info: 'Erdos1160.exists_odd_part_cutoff_after_variable_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_part_cutoff_after_variable_orders
