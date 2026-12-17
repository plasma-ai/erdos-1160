module

public import Erdos1160.MovingOddPartSolution
public import Erdos1160.VariableOddCoreTail

/-! # The eventual remainder beyond the enlarged variable odd-part range -/

@[expose] public section

open Filter Finset

namespace Erdos1160

open Classical in
/-- The remaining orders exceed the diverging odd-part cutoff and avoid the specified additional order family. -/
def MovingNonsolvableOutsideOrdersAt (T : ℕ → ℕ → Prop) (b : ℕ → ℕ) (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  8 * (K + 1) * (∑ n ∈ (eventualRemainderAfterSolvableOrders m).filter (fun n => b m < oddPart n ∧ ¬ T m n),
    gWith (unboundedNonsolvableSixFactorClass a Q m n) n) ≤ K * g (2 ^ m)

open Classical in
/-- Any extra order family with vanishing aggregate count can be removed from the conditional comparison. -/
theorem exists_odd_part_cutoff_after_negligible_orders (T : ℕ → ℕ → Prop)
    (hT : ∀ L, ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with T m n, g n) ≤ g (2 ^ m)) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ (a : ℕ → ℕ → ℕ) (Q K : ℕ),
      (∀ᶠ m : ℕ in atTop, MovingNonsolvableOutsideOrdersAt T b (a m) Q K m) →
        ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  classical
  obtain ⟨b,hb,hs⟩ := exists_odd_part_cutoff_for_unrestricted_comparison
  refine ⟨b,hb,?_⟩
  intro a Q K hother
  let k := 8 * (K + 1)
  apply hs a Q (2 * K + 1)
  filter_upwards [hother, hT (2 * k)] with m hm ht
  let S := (eventualRemainderAfterSolvableOrders m).filter (fun n => b m < oddPart n)
  let F (n : ℕ) := gWith (unboundedNonsolvableSixFactorClass (a m) Q m n) n
  have hsub : S.filter (T m) ⊆ (Ico 1 (2 ^ m)).filter (T m) := by
    apply filter_subset_filter
    exact (filter_subset _ _).trans (filter_subset _ _)
  have hc (n : ℕ) : F n ≤ g n := Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)
  have hl := (Nat.mul_le_mul_left (2 * k) ((sum_le_sum (s := S.filter (T m)) (fun n _ => hc n)).trans (sum_le_sum_of_subset hsub))).trans ht
  have hK : k * (∑ n ∈ S.filter (fun n => ¬ T m n), F n) ≤ K * g (2 ^ m) := by
    simpa only [S, F, k, filter_filter, MovingNonsolvableOutsideOrdersAt] using hm
  change 8 * (2 * K + 1 + 1) * (∑ n ∈ S, F n) ≤ (2 * K + 1) * g (2 ^ m)
  rw [show 8 * (2 * K + 1 + 1) = 2 * k by dsimp [k]; ring, ← sum_filter_add_sum_filter_not S (T m) F, Nat.mul_add]
  exact (Nat.add_le_add hl (show 2 * k * (∑ n ∈ S.filter (fun n => ¬ T m n), F n) ≤ 2 * (K * g (2 ^ m)) by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hK)).trans_eq (by ring)

/-- All surviving groups outside the expanding range still have a noncatalogue simple factor in their actual socle. -/
theorem exists_odd_part_cutoff_after_variable_binary_core :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ (a : ℕ → ℕ → ℕ) (Q K : ℕ),
      (∀ᶠ m : ℕ in atTop, MovingNonsolvableOutsideOrdersAt VariableOddCoreOrder b (a m) Q K m) →
        ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  exists_odd_part_cutoff_after_negligible_orders VariableOddCoreOrder (eventually_mul_sum_variable_odd_core_le powerUpperBound_effective)

end Erdos1160
