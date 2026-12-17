module

public import Erdos1160.LargeOddPartAfterPrimeFourths

/-!
# The eventual comparison using the remainder after prime fourth powers
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The effective rank count and the large odd-part remainder give the
strict comparison from exponent 368 or the remainder's cutoff. -/
theorem erdos_1160_sum_lt_of_middle_rank_and_remainder_after_prime_fourths {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterPrimeFourthsBound T) :
    ∀ m, max 368 T ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let U := max 368 T
  have hU : 368 ≤ U := le_max_left _ _
  have hTU : T ≤ U := le_max_right _ _
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  have hbudget : 64 * 16 ≤ 2 ^ U :=
    (show 64 * 16 ≤ 2 ^ 10 by decide).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hlargeU : LargeOddPartBound U :=
    largeOddPartBound_of_remainder_after_prime_fourths hpower (by omega) (by omega) hbudget
      (fun m hm => hlarge m (hTU.trans hm))
  have hsmall : smallPrimeTailCutoff 257 16 ≤ 368 := by decide
  have hfifteen : max (257 + 6) (max 132 (16 + 7)) ≤ 368 := by decide
  have hodd : OddPartBounds U :=
    ⟨fun m hm => oddPartThreeBound_from_262_of_powerUpperBound hpower le_rfl le_rfl m (by omega),
      fun m hm => smallPrimeOddPartBound_of_powerUpperBound hpower m (hsmall.trans (hU.trans hm)),
      fun m hm => solvableNineFifteenBound_of_powerUpperBound_257 hpower le_rfl m (by omega),
      fun m hm => nonsolvableNineFifteenBound_of_powerUpperBound hpower m (hfifteen.trans (hU.trans hm)),
      hlargeU⟩
  have hpowerU : PowerUpperBound U 16 := fun n hn => hpower n (by omega)
  have hrate (k : ℕ) (hk : U ≤ k + 1) : 8 * 16 * (k + 1) < 2 ^ k := by
    have hr := dyadic_power_rate_mono (C := 16) (K := 20) (m := k + 1)
      (by decide) (by omega) (by decide)
    rw [Nat.add_sub_cancel] at hr
    exact (Nat.mul_le_mul_right _ (by decide : 8 * 16 ≤ 64 * 16)).trans_lt hr
  intro m hm
  change U ≤ m at hm
  exact cumulative_tail hodd hpowerU hrate (by omega) hm

/-- The two residual counts imply Question 22.18 independently of the
finite comparison. -/
theorem erdos_1160_variants_sum_of_middle_rank_and_remainder_after_prime_fourths {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterPrimeFourthsBound T) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) :=
  eventually_atTop.2 ⟨max 368 T, fun m hm =>
    (erdos_1160_sum_lt_of_middle_rank_and_remainder_after_prime_fourths hrank hlarge m hm).le⟩

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_prime_fourths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_prime_fourths
