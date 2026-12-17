module

public import Erdos1160.BoundedOddPartVanishing
public import Erdos1160.EventualUnboundedOddPartSolution

/-! # The remaining nonsolvable odd part can be required to tend to infinity -/

@[expose] public section

open Filter Finset

namespace Erdos1160

def MovingNonsolvableSixFactorAt (b : ℕ → ℕ) (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  8 * (K + 1) * (∑ n ∈ (eventualRemainderAfterSolvableOrders m).filter (fun n => b m < oddPart n),
    gWith (unboundedNonsolvableSixFactorClass a Q m n) n) ≤ K * g (2 ^ m)

/-- There is a common diverging cutoff. Only the noncatalogue classes above it need an eventual estimate. -/
theorem exists_odd_part_cutoff_for_unrestricted_comparison :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ (a : ℕ → ℕ → ℕ) (Q K : ℕ),
      (∀ᶠ m : ℕ in atTop, MovingNonsolvableSixFactorAt b (a m) Q K m) →
        ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  classical
  obtain ⟨b, hb, hsum⟩ := exists_unbounded_odd_part_cutoff powerUpperBound_effective
  refine ⟨b, hb, ?_⟩
  intro a Q K hother
  let k := 8 * (K + 1)
  apply erdos_1160_eventually_sum_lt_of_unbounded_nonsolvable_remainder a Q (2 * K + 1)
  filter_upwards [hother, tendsto_atTop.mp hb (2 * k)] with m hm hbm
  let S := eventualRemainderAfterSolvableOrders m
  let F (n : ℕ) := gWith (unboundedNonsolvableSixFactorClass (a m) Q m n) n
  let H (n : ℕ) := b m < oddPart n
  have hsub : S.filter (fun n => ¬ H n) ⊆ (Ico 1 (2 ^ m)).filter (fun n => 33 ≤ oddPart n ∧ oddPart n ≤ b m) := by
    intro n hn
    obtain ⟨hs, hh⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1, thirty_three_le_oddPart_of_mem_eventualRemainderAfterSolvableOrders hs, le_of_not_gt hh⟩
  have hc (n : ℕ) : F n ≤ g n := Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)
  have hlow := ((sum_le_sum (s := S.filter (fun n => ¬ H n)) (fun n _ => hc n)).trans (sum_le_sum_of_subset hsub))
  have hh := (Nat.mul_le_mul hbm hlow).trans (hsum m)
  change k * (∑ n ∈ S.filter H, F n) ≤ K * g (2 ^ m) at hm
  change 8 * (2 * K + 1 + 1) * (∑ n ∈ S, F n) ≤ (2 * K + 1) * g (2 ^ m)
  rw [show 8 * (2 * K + 1 + 1) = 2 * k by dsimp [k]; ring, ← sum_filter_add_sum_filter_not S H F, Nat.mul_add]
  exact (Nat.add_le_add (show 2 * k * (∑ n ∈ S.filter H, F n) ≤ 2 * (K * g (2 ^ m)) by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm) hh).trans_eq (by ring)

end Erdos1160

/-- info: 'Erdos1160.exists_odd_part_cutoff_for_unrestricted_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_part_cutoff_for_unrestricted_comparison
