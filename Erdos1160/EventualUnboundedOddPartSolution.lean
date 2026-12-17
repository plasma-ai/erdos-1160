module

public import Erdos1160.EventualOddHallSolution
public import Erdos1160.UniformBoundedOddPart

/-! # Only groups of unbounded odd part remain in the eventual comparison -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The remaining groups lie above the chosen odd-part threshold and have an actual noncatalogue simple socle factor. -/
def unboundedNonsolvableSixFactorClass (a : ℕ → ℕ) (Q m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  eventualSixFactorRemainderClass eventualRemainderAfterSolvableClasses a Q m n G ∧
    max Q (2 ^ 165) < oddPart n ∧ ¬ Group.IsSolvable G ∧ HasNoncatalogueSixFactor (FiniteGrp.of (G ⧸ solvableRadical G))

def EventualUnboundedNonsolvableAt (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  8 * (K + 1) * (∑ n ∈ eventualRemainderAfterSolvableOrders m,
    gWith (unboundedNonsolvableSixFactorClass a Q m n) n) ≤ K * g (2 ^ m)

/-- The sole remaining estimate counts actual groups of large odd part and is valid for any fixed odd-part threshold. -/
theorem erdos_1160_eventually_sum_lt_of_unbounded_nonsolvable_remainder (a : ℕ → ℕ → ℕ) (Q K : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop, EventualUnboundedNonsolvableAt (a m) Q K m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  classical
  apply erdos_1160_eventually_sum_lt_of_nonsolvable_six_factor_remainder a Q (2 * K + 1)
  refine eventually_nonsolvable_six_factor_of_bounded_remainder (fun _ _ => True) (fun _ _ => True)
    (fun _ _ _ _ => True.intro) ?_ a Q K ?_
  · intro U L
    simpa only [gWith, g, and_true] using eventually_mul_sum_bounded_odd_part_diagonal_le powerUpperBound_effective U L
  · filter_upwards [hother] with m hm
    have hrow (n : ℕ) (hn : n ∈ eventualRemainderAfterSolvableOrders m) :
        gWith (eventualNonsolvableAfterBoundedClass (fun _ _ => True) (a m) Q m n) n ≤
        gWith (unboundedNonsolvableSixFactorClass (a m) Q m n) n := by
      apply Higman.gWith_le_of_order_cover
      intro G hG h
      have hq : max Q (2 ^ 165) < oddPart n := lt_of_not_ge (fun hq => h.2 ⟨hq, True.intro⟩)
      have hlog : 165 ≤ (oddPart n).log2 := (Nat.le_log2 (show oddPart n ≠ 0 by omega)).mpr ((le_max_right _ _).trans hq.le)
      exact ⟨h.1, hq, nonsolvable_of_eventual_six_factor_remainder hn h.1,
        actual_socle_factor_of_eventual_six_factor_remainder hG (mem_Ico.mp (mem_filter.mp hn).1).2 h.1 (Or.inr hlog)⟩
    exact (Nat.mul_le_mul_left (8 * (K + 1)) (sum_le_sum hrow)).trans hm

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_unbounded_nonsolvable_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_unbounded_nonsolvable_remainder
