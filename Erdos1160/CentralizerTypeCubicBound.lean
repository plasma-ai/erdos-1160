module

public import Erdos1160.RegularPermutationCensus
public import Erdos1160.SolvableChiefFactorCubicBound

/-! # A shared class count for solvable and regular-action centralizer types -/

@[expose] public section

namespace Erdos1160

/-- A solvable centralizer uses the chief-factor count. Otherwise its order must fit the
regular-action tuple budget. -/
def CentralizerTypeWithinCubicBudget (s : ℕ) (W : FiniteGrp.{0}) : Prop :=
  Group.IsSolvable W ∨
    Nat.clog 2 (Nat.card W) * Nat.card W * (Nat.card W).primeFactorsList.length ≤ s ^ 3 + 2 * s

/-- The order fixes the tuple budget, so the two methods share one cubic allowance. -/
theorem gWith_centralizerTypeWithinCubicBudget_le {w s : ℕ} (hpos : 0 < w) (hw : w ≤ 2 ^ s) :
    gWith (CentralizerTypeWithinCubicBudget s) w ≤ 2 ^ (s ^ 3 + 2 * s) := by
  by_cases h : Nat.clog 2 w * w * w.primeFactorsList.length ≤ s ^ 3 + 2 * s
  · calc
      _ ≤ g w := by
        rw [gWith, g]
        exact Set.ncard_le_ncard (Set.image_mono fun _ hW => hW.1) (classes_finite _)
      _ ≤ _ := g_le_binary_cubic_of_prime_factor_tuple_budget h
  · calc
      _ ≤ gWith (fun W => Group.IsSolvable W) w := by
        rw [gWith, gWith]
        refine Set.ncard_le_ncard (Set.image_mono ?_) (classesWith_finite _ _)
        intro W hW
        obtain ⟨hord, htype⟩ := hW
        exact ⟨hord, htype.resolve_right (fun hh => h (hord ▸ hh))⟩
      _ ≤ _ := gWith_solvable_le_binary_cubic_of_order_le hpos hw

end Erdos1160

/-- info: 'Erdos1160.gWith_centralizerTypeWithinCubicBudget_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_centralizerTypeWithinCubicBudget_le
