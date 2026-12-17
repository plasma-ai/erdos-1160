module

public import Erdos1160.TernaryCoreNoNormalThree
public import Erdos1160.TernaryPlaneDeterminantKernel
public import Erdos1160.TernaryPlaneImageGroups

/-!
# The two solvable mixed ternary core orders at odd part twenty-seven
-/

@[expose] public section

namespace Erdos1160

variable {Q : Type*} [Group Q] [Finite Q]

local instance ternaryPlaneMixedCorePrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The nonnormal Sylow three case has binary exponent three or four,
has no normal subgroup of order three, and has an index-two subgroup
in the order `432` branch. -/
theorem solvable_odd_twenty_seven_nonnormal_sylow_three_order_cases
    [Group.IsSolvable Q] {u : ℕ} (S : Sylow 3 Q) (hQ : Nat.card Q = 2 ^ u * 27)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    (hS : ¬ S.toSubgroup.Normal) :
    (u = 3 ∨ u = 4) ∧
      (∀ N : Subgroup Q, N.Normal → Nat.card N ≠ 3) ∧
      (u = 4 → ∃ K : Subgroup Q, K.Normal ∧ K.index = 2 ∧ Nat.card K = 216) := by
  obtain ⟨hR, _, hcentral, hcard, _, hnon, f, hf⟩ :=
    ternary_plane_core_of_solvable_odd_twenty_seven_of_nonnormal_sylow_three S hQ hcore hS
  let T : Sylow 3 (Q ⧸ S.normalCore) := Classical.choice inferInstance
  have hu : u = 3 ∨ u = 4 := by
    rcases ternary_plane_model_of_nonnormal_sylow_three hcard f hf T (hnon T) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have h24 : 24 ≤ Nat.card (Q ⧸ S.normalCore) := by
    rw [hcard]
    rcases hu with rfl | rfl <;> decide
  refine ⟨hu, not_card_three_of_normal_of_selfCentralizing_ternary_sylow_core S hR hcentral h24, ?_⟩
  intro hu4
  have h432 : Nat.card Q = 432 := by rw [hQ, hu4]; decide
  exact exists_normal_index_two_of_nonnormal_sylow_three_of_card_four_hundred_thirty_two S h432 hcore hS

end Erdos1160

/-- info: 'Erdos1160.solvable_odd_twenty_seven_nonnormal_sylow_three_order_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvable_odd_twenty_seven_nonnormal_sylow_three_order_cases
