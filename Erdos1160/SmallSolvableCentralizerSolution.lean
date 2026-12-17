module

public import Erdos1160.EdgeOddCentralizerSolution
public import Erdos1160.SmallSolvableCentralizerTail
import all Erdos1160.EdgeOddCentralizerSolution

/-! # The eventual remainder after bounded centralizer images -/

@[expose] public section

open Filter Finset

namespace Erdos1160

open Classical in
/-- The remaining classes lie outside the chosen bounded centralizer census. -/
def MovingNonsolvableOutsideSmallCentralizerAt (F : ℕ → ℕ → FiniteGrp.{0} → Prop)
    (b : ℕ → ℕ) (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  8 * (K + 1) * (∑ n ∈ (eventualRemainderAfterSolvableOrders m).filter
      (fun n => b m < oddPart n ∧ ¬ VariableOddOrder m n),
    gWith (fun G => ((((((unboundedNonsolvableSixFactorClass a Q m n G ∧
      ¬ AffordableActualBinaryProfile m n G) ∧ ¬ OddHolomorphCoreClass m n G) ∧
      ¬ BinaryLinearCoreClass m n G) ∧ ¬ BinaryCoreMixedActionClass m n G) ∧
      ¬ OddCenterExtensionClass m n G) ∧ ¬ EdgeOddAutClass m n G) ∧
      ¬ F m n G) n) ≤ K * g (2 ^ m)

abbrev MovingNonsolvableOutsideSmallSolvableCentralizerAt :=
  MovingNonsolvableOutsideSmallCentralizerAt SmallSolvableCentralizerEdgeClass

abbrev MovingNonsolvableOutsideSmallCubicCentralizerAt :=
  MovingNonsolvableOutsideSmallCentralizerAt SmallCubicCentralizerEdgeClass

open Classical in
/-- The eventual comparison reduces to the remaining classes after the solvable centralizer count. -/
theorem exists_odd_part_cutoff_after_small_solvable_centralizers :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ (a : ℕ → ℕ → ℕ) (Q K : ℕ),
      (∀ᶠ m : ℕ in atTop, MovingNonsolvableOutsideSmallSolvableCentralizerAt b (a m) Q K m) →
        ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  exists_odd_part_cutoff_after_centralizer_class SmallSolvableCentralizerEdgeClass
    (eventually_mul_sum_smallSolvableCentralizerEdge_le powerUpperBound_effective)

open Classical in
/-- Only the classes outside the shared cubic census remain in the eventual comparison. -/
theorem exists_odd_part_cutoff_after_small_cubic_centralizers :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ (a : ℕ → ℕ → ℕ) (Q K : ℕ),
      (∀ᶠ m : ℕ in atTop, MovingNonsolvableOutsideSmallCubicCentralizerAt b (a m) Q K m) →
        ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  exists_odd_part_cutoff_after_centralizer_class SmallCubicCentralizerEdgeClass
    (eventually_mul_sum_smallCubicCentralizerEdge_le powerUpperBound_effective)

end Erdos1160

/-- info: 'Erdos1160.exists_odd_part_cutoff_after_small_solvable_centralizers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_part_cutoff_after_small_solvable_centralizers

/-- info: 'Erdos1160.exists_odd_part_cutoff_after_small_cubic_centralizers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_part_cutoff_after_small_cubic_centralizers
