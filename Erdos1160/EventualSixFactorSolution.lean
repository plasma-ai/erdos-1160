module

public import Erdos1160.EventualSixFactorRemainder
public import Erdos1160.HigmanSimsPowerUpperBound
import Erdos1160.FifteenTail
import Erdos1160.MixedOddThreeFixedSquareEventual
import Erdos1160.MixedOddThreeTotalBound
import Erdos1160.Reduction
import Erdos1160.SmallPrimeTail
import Erdos1160.SolvableNineFifteenTail

/-! # The effective power count leaves one eventual nonsolvable remainder -/

@[expose] public section

open Filter Finset

namespace Erdos1160

private theorem effective_rate {k : ℕ} (hk : 16 ≤ k) : 8 * 9 * (k + 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

/-- The effective power count and the full large odd-part estimate give a strict eventual comparison. -/
theorem erdos_1160_eventually_sum_lt_of_effective_large_odd_part {T : ℕ} (hlarge : LargeOddPartBound T) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let M := 6000000000001
  have hp : PowerUpperBound M 9 := powerUpperBound_effective
  let B := max (T + M + 1000) (max (mixedFixedSquareEventualCutoff M 9)
    (max (smallPrimeTailCutoff M 9) (solvableNineFifteenKernelWeightCutoff M 9 25)))
  have hTB : T + M + 1000 ≤ B := le_max_left _ _
  have hmix : mixedFixedSquareEventualCutoff M 9 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hsmall : smallPrimeTailCutoff M 9 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsolv : solvableNineFifteenKernelWeightCutoff M 9 25 ≤ B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hthree : OddPartThreeBound B := by
    apply oddPartThreeBound_of_mixed_count hp (by omega) (by omega) (by
      have hlog : Nat.log 2 (128 * 9 * 9) = 13 := by decide
      omega) (three_pow_budget_mono (k₀ := 32) (by omega) (by decide))
    intro m hm
    have h := mixed_odd_three_bound_of_powerUpperBound hp m (hmix.trans hm)
    omega
  have hodd : OddPartBounds B := ⟨hthree, fun m hm => smallPrimeOddPartBound_of_powerUpperBound hp m (hsmall.trans hm),
    fun m hm => solvableNineFifteenBound_of_powerUpperBound hp m (hsolv.trans hm),
    fun m hm => nonsolvableNineFifteenBound_of_powerUpperBound hp m (by omega), fun m hm => hlarge m (by omega)⟩
  have hpower : PowerUpperBound B 9 := fun k hk => hp k (by omega)
  exact eventually_atTop.2 ⟨B, fun m hm => cumulative_tail hodd hpower (fun _ hk => effective_rate (by omega)) (by omega) hm⟩

/-- A single eventual count of the surviving nonsolvable classes suffices for the strict comparison. -/
theorem erdos_1160_eventually_sum_lt_of_nonsolvable_six_factor_remainder (a : ℕ → ℕ → ℕ) (Q K : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop, EventualNonsolvableSixFactorAt (a m) Q K m) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  obtain ⟨T, hT⟩ := exists_largeOddPartBound_of_eventual_nonsolvable_six_factor powerUpperBound_effective
    (by decide) a Q K hother
  exact erdos_1160_eventually_sum_lt_of_effective_large_odd_part hT

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_eventually_sum_lt_of_nonsolvable_six_factor_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_eventually_sum_lt_of_nonsolvable_six_factor_remainder
