module

public import Erdos1160.NonsolvablePrescribedSylow

import Erdos1160.EventualUnboundedOddPartSolution
import Erdos1160.HigmanSimsPowerUpperBound

/-! # The eventual sum from the nonsolvable prescribed-Sylow bound -/

@[expose] public section

set_option autoImplicit false

open Filter Finset

namespace Erdos1160

/-- The nonsolvable prescribed-Sylow bound implies the eventual sum variant
of Erdős Problem 1160. -/
theorem erdos_1160_variants_sum_of_nonsolvablePrescribedSylowBound
    (hcounts : NonsolvablePrescribedSylowBound) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) := by
  classical
  obtain ⟨Q, hQ⟩ :=
    exists_odd_part_cutoff_sum_le_of_nonsolvablePrescribedSylowBound powerUpperBound_effective hcounts
  have hresidual : ∀ᶠ m : ℕ in atTop, EventualUnboundedNonsolvableAt (fun _ => 0) Q 1 m := by
    filter_upwards [hQ] with m hm
    have h := hm (eventualRemainderAfterSolvableOrders m)
      (fun n => unboundedNonsolvableSixFactorClass (fun _ => 0) Q m n)
      (fun _ hn => (mem_filter.mp hn).1)
      (fun _ _ _ hG => ⟨(le_max_left _ _).trans_lt hG.2.1, hG.2.2.1⟩)
    simpa only [EventualUnboundedNonsolvableAt, Nat.reduceAdd, Nat.reduceMul, one_mul] using h
  exact (erdos_1160_eventually_sum_lt_of_unbounded_nonsolvable_remainder
    (fun _ _ => 0) Q 1 hresidual).mono fun _ hm => hm.le

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_variants_sum_of_nonsolvablePrescribedSylowBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_nonsolvablePrescribedSylowBound
