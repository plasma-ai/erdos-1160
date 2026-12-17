module

public import Erdos1160.EventualSixFactorSolution
public import Erdos1160.BoundedOddHallCoreTail
public import Erdos1160.TerminalOddHallLifting
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Ring

/-! # The bounded residual radical quotient has no odd Hall subgroup -/

@[expose] public section

open Filter Finset

namespace Erdos1160

def eventualNonsolvableAfterOddHallClass (a : ℕ → ℕ) (Q m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  eventualSixFactorRemainderClass eventualRemainderAfterSolvableClasses a Q m n G ∧
    ¬ (oddPart n ≤ max Q (2 ^ 165) ∧ HasTerminalOddHall (G ⧸ solvableRadical G))

def EventualNonsolvableAfterOddHallAt (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  8 * (K + 1) * (∑ n ∈ eventualRemainderAfterSolvableOrders m,
    gWith (eventualNonsolvableAfterOddHallClass a Q m n) n) ≤ K * g (2 ^ m)

def eventualNonsolvableAfterBoundedClass (D : ℕ → FiniteGrp.{0} → Prop) (a : ℕ → ℕ) (Q m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  eventualSixFactorRemainderClass eventualRemainderAfterSolvableClasses a Q m n G ∧
    ¬ (oddPart n ≤ max Q (2 ^ 165) ∧ D n G)

def EventualNonsolvableAfterBoundedAt (D : ℕ → FiniteGrp.{0} → Prop) (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  8 * (K + 1) * (∑ n ∈ eventualRemainderAfterSolvableOrders m,
    gWith (eventualNonsolvableAfterBoundedClass D a Q m n) n) ≤ K * g (2 ^ m)

open Classical in
theorem eventually_nonsolvable_six_factor_of_bounded_remainder (D F : ℕ → FiniteGrp.{0} → Prop) (hincl : ∀ n (G : FiniteGrp.{0}), Nat.card G = n → D n G → F (oddPart n) G)
    (hcounted : ∀ Q L, ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddHallDiagonal Q m n,
      gWith (F (oddPart n)) n) ≤ g (2 ^ m))
    (a : ℕ → ℕ → ℕ) (Q K : ℕ) (hother : ∀ᶠ m : ℕ in atTop, EventualNonsolvableAfterBoundedAt D (a m) Q K m) :
    ∀ᶠ m : ℕ in atTop, EventualNonsolvableSixFactorAt (a m) Q (2 * K + 1) m := by
  classical
  let U := max Q (2 ^ 165)
  let k := 8 * (K + 1)
  filter_upwards [hother, hcounted U (2 * k)] with m ho hh
  let S := eventualRemainderAfterSolvableOrders m
  let P := eventualSixFactorRemainderClass eventualRemainderAfterSolvableClasses (a m) Q m
  let R := eventualNonsolvableAfterBoundedClass D (a m) Q m
  let f (n : ℕ) := if BoundedOddHallDiagonal U m n then gWith (F (oddPart n)) n else 0
  have hrow (n : ℕ) (hn : n ∈ S) : gWith (P n) n ≤ gWith (R n) n + f n := by
    have hI := (mem_filter.mp hn).1
    by_cases hd : BoundedOddHallDiagonal U m n
    · let X : Fin 2 → FiniteGrp.{0} → Prop := ![R n, F (oddPart n)]
      have hx := Higman.gWith_le_sum_of_order_cover X (n := n) (P := P n) (by
        intro G hG h
        by_cases hterm : D n G
        · exact ⟨1, hincl n G hG hterm⟩
        · exact ⟨0, h, fun h' => hterm h'.2⟩)
      simpa [X, Fin.sum_univ_two, f, hd] using hx
    · have hx := Higman.gWith_le_of_order_cover (P := P n) (Q := R n) (n := n) (by
        intro G _ h
        refine ⟨h, fun hterm => hd ?_⟩
        have hbound := bounded_odd_survivor_actual_height (mem_Ico.mp hI).1 (mem_Ico.mp hI).2 hterm.1 h
        exact ⟨thirty_three_le_oddPart_of_mem_eventualRemainderAfterSolvableOrders hn, hterm.1, hbound.2.1⟩)
      simpa [f, hd] using hx
  have hsum := sum_le_sum (s := S) hrow
  rw [sum_add_distrib] at hsum
  have hsub : S.filter (BoundedOddHallDiagonal U m) ⊆ (Ico 1 (2 ^ m)).filter (BoundedOddHallDiagonal U m) :=
    filter_subset_filter _ (filter_subset _ _)
  have hcount : 2 * k * (∑ n ∈ S, f n) ≤ g (2 ^ m) := by
    have hs := sum_le_sum_of_subset hsub (f := fun n => gWith (F (oddPart n)) n)
    rw [sum_filter] at hs
    exact (Nat.mul_le_mul_left _ hs).trans hh
  change k * (∑ n ∈ S, gWith (R n) n) ≤ K * g (2 ^ m) at ho
  change 8 * (2 * K + 1 + 1) * (∑ n ∈ S, gWith (P n) n) ≤ (2 * K + 1) * g (2 ^ m)
  rw [show 8 * (2 * K + 1 + 1) = 2 * k by dsimp [k]; ring]
  calc
    _ ≤ 2 * k * ((∑ n ∈ S, gWith (R n) n) + ∑ n ∈ S, f n) := Nat.mul_le_mul_left _ hsum
    _ = 2 * (k * (∑ n ∈ S, gWith (R n) n)) + (2 * k * (∑ n ∈ S, f n)) := by ring
    _ ≤ 2 * (K * g (2 ^ m)) + g (2 ^ m) := Nat.add_le_add (Nat.mul_le_mul_left _ ho) hcount
    _ = _ := by ring

theorem eventually_nonsolvable_six_factor_of_odd_hall_remainder {M C : ℕ} (hpower : PowerUpperBound M C)
    (a : ℕ → ℕ → ℕ) (Q K : ℕ) (hother : ∀ᶠ m : ℕ in atTop, EventualNonsolvableAfterOddHallAt (a m) Q K m) :
    ∀ᶠ m : ℕ in atTop, EventualNonsolvableSixFactorAt (a m) Q (2 * K + 1) m :=
  eventually_nonsolvable_six_factor_of_bounded_remainder (fun _ G => HasTerminalOddHall (G ⧸ solvableRadical G))
    HasOddHallInBinaryCore (fun _ G hG h => hG ▸ hasOddHallInBinaryCore_of_terminal G h)
    (eventually_mul_sum_bounded_hall_diagonal_le hpower) a Q K hother

/-- The unrestricted eventual comparison follows from the remaining groups whose bounded terminals lack an odd Hall subgroup. -/
theorem erdos_1160_eventually_sum_lt_of_nonsolvable_odd_hall_remainder (a : ℕ → ℕ → ℕ) (Q K : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop, EventualNonsolvableAfterOddHallAt (a m) Q K m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_eventually_sum_lt_of_nonsolvable_six_factor_remainder a Q (2 * K + 1)
    (eventually_nonsolvable_six_factor_of_odd_hall_remainder powerUpperBound_effective a Q K hother)

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_nonsolvable_odd_hall_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_nonsolvable_odd_hall_remainder
