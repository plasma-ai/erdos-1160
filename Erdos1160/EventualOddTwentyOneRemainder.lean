module

public import Erdos1160.EventualPrimeFourthRemainder
public import Erdos1160.OddTwentyOneEventualTail
public import Erdos1160.NormalSylowTwoSolvableComplementTail

/-!
# Removing odd part twenty-one from the eventual remainder
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The eventual large odd-part remainder excludes odd part twenty-one
as well as the previously counted prime powers. -/
abbrev LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneAt (m : ℕ) : Prop :=
  LargeOddPartRemainderAfterPrimeCubesAndAt
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m

/-- The narrowed large odd-part remainder at every exponent above the
specified cutoff. -/
def LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneAt m

/-- The q21 and prime-power remainder with a specified normal Sylow two family. -/
abbrev LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAt
    (normalTwoClasses : ℕ → FiniteGrp.{0} → Prop) (m : ℕ) : Prop :=
  LargeOddPartRemainderAfterPrimeCubesWithAt normalTwoClasses
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m

/-- The eventual remainder with a specified normal Sylow two family and
an additional family of counted orders. -/
abbrev LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAndAt
    (normalTwoClasses : ℕ → FiniteGrp.{0} → Prop) (extra : ℕ → Prop) (m : ℕ) : Prop :=
  LargeOddPartRemainderAfterPrimeCubesWithAt normalTwoClasses
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n ∨ extra n) m

/-- The known orders and a further order family share the per-order
allowance in the eventual large odd-part comparison. -/
theorem large_odd_part_bound_at_of_remainder_after_prime_fourths_and_twenty_one_with_and
    {M C m : ℕ} (normalTwoClasses : ℕ → FiniteGrp.{0} → Prop)
    (hsub : ∀ b G, HasNormalSylowTwoWithNilpotentComplement b G → normalTwoClasses b G)
    (extra : ℕ → Prop) (hpower : PowerUpperBound M C) (hm : 2 ^ 31 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 2 * 64 * C ≤ 2 ^ m)
    (hnormalTwoClasses : 32 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (normalTwoClasses (oddPart n)) n) ≤ g (2 ^ m))
    (hextra : ∀ n, 1 ≤ n → n < 2 ^ m → extra n →
      64 * 2 ^ m * gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
        ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n ≤ g (2 ^ m))
    (hother : LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAndAt normalTwoClasses extra m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  have hm' : 256 ≤ m := (by decide : 256 ≤ 2 ^ 31).trans hm
  have hbudget' : 64 * C ≤ 2 ^ m :=
    (Nat.mul_le_mul_right C (by decide : 64 ≤ 2 * 64)).trans hbudget
  apply large_odd_part_bound_at_of_remainder_after_prime_cubes_with normalTwoClasses hsub
    (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n ∨ extra n)
    hpower hm' hM hbudget' hnormalTwoClasses ?_ hother
  intro n hn₁ hn hs
  rcases hs with h21 | h27 | ⟨p, hp, hp5, hodd⟩ | he
  · have hc : gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
        ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n ≤ g n :=
      Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)
    have heq : 2 ^ n.factorization 2 * 21 = n := h21 ▸ two_pow_mul_oddPart n
    have hL : 2 * 64 ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide : 0 < 2) ((by decide : 7 ≤ 2 ^ 31).trans hm)
    exact (Nat.mul_le_mul_left _ hc).trans
      (heq ▸ mul_odd_twenty_one_eventual_order_le (L := 64) hpower hm hM hbudget hL (heq.symm ▸ hn))
  · have heq : 2 ^ n.factorization 2 * 27 = n := h27 ▸ two_pow_mul_oddPart n
    simp only [h27]
    rw [← heq]
    exact mul_odd_part_twenty_seven_order_le hpower hm' hM hbudget' (heq.symm ▸ hn)
      (gWith_odd_part_twenty_seven_residual_le _)
  · have heq : 2 ^ n.factorization 2 * p ^ 4 = n := hodd ▸ two_pow_mul_oddPart n
    simp only [hodd]
    rw [← heq]
    exact mul_prime_fourth_residual_order_count_le hpower hm' hM hbudget' hp hp5 (heq.symm ▸ hn)
  · exact hextra n hn₁ hn he

/-- The full odd-part-twenty-one count feeds the existing large odd-part
assembler at the eventual threshold. -/
theorem large_odd_part_bound_at_of_remainder_after_prime_fourths_and_twenty_one_with
    {M C m : ℕ} (normalTwoClasses : ℕ → FiniteGrp.{0} → Prop)
    (hsub : ∀ b G, HasNormalSylowTwoWithNilpotentComplement b G → normalTwoClasses b G)
    (hpower : PowerUpperBound M C) (hm : 2 ^ 31 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 2 * 64 * C ≤ 2 ^ m)
    (hnormalTwoClasses : 32 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (normalTwoClasses (oddPart n)) n) ≤ g (2 ^ m))
    (hother : LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAt normalTwoClasses m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  apply large_odd_part_bound_at_of_remainder_after_prime_fourths_and_twenty_one_with_and
    normalTwoClasses hsub (fun _ => False) hpower hm hM hbudget hnormalTwoClasses
    (fun _ _ _ h => h.elim)
  simpa only [LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAndAt,
    LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAt, or_false] using hother

/-- The full odd-part-twenty-one count feeds the existing large odd-part
assembler at the eventual threshold. -/
theorem large_odd_part_bound_at_of_remainder_after_prime_fourths_and_twenty_one
    {M C m : ℕ} (hpower : PowerUpperBound M C) (hm : 2 ^ 31 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 2 * 64 * C ≤ 2 ^ m) (hother : LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneAt m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  have hm' : 256 ≤ m := (by decide : 256 ≤ 2 ^ 31).trans hm
  apply large_odd_part_bound_at_of_remainder_after_prime_fourths_and_twenty_one_with HasNormalSylowTwoWithNilpotentComplement
    (fun _ _ h => h) hpower hm hM hbudget
    (mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le hpower hm' (by omega) (by omega))
  simpa only [LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneAt,
    LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAt,
    LargeOddPartRemainderAfterPrimeCubesAndAt, LargeOddPartRemainderAfterPrimeCubesWithAt] using hother

/-- The effective rank bound and the narrowed remainder imply the
strict cumulative comparison above their common eventual cutoff. -/
private theorem erdos_1160_sum_lt_of_middle_rank_and_large_odd_part_after_twenty_one {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : PowerUpperBound 257 16 → LargeOddPartBound (max (2 ^ 31) T)) :
    ∀ m, max (2 ^ 31) T ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let U := max (2 ^ 31) T
  have hU : 368 ≤ U := (by decide : 368 ≤ 2 ^ 31).trans (le_max_left _ _)
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  have hlargeU : LargeOddPartBound U := hlarge hpower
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

/-- The effective rank bound and the narrowed remainder imply the
strict cumulative comparison above their common eventual cutoff. -/
theorem erdos_1160_sum_lt_of_middle_rank_and_remainder_after_twenty_one {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneBound T) :
    ∀ m, max (2 ^ 31) T ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  apply erdos_1160_sum_lt_of_middle_rank_and_large_odd_part_after_twenty_one hrank
  intro hpower m hm
  have hm31 := (le_max_left (2 ^ 31) T).trans hm
  have hbudget : 2 * 64 * 16 ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ m)
  exact large_odd_part_bound_at_of_remainder_after_prime_fourths_and_twenty_one
    hpower hm31 (by omega) hbudget (hlarge m ((le_max_right (2 ^ 31) T).trans hm))

/-- The eventual Erdős comparison from the rank count and the residual
large-odd-part count after removing all odd part twenty-one. -/
theorem erdos_1160_variants_sum_of_middle_rank_and_remainder_after_twenty_one {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneBound T) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) :=
  eventually_atTop.2 ⟨max (2 ^ 31) T, fun m hm =>
    (erdos_1160_sum_lt_of_middle_rank_and_remainder_after_twenty_one hrank hlarge m hm).le⟩

/-- The eventual remainder also excludes the classes with a normal Sylow
two-subgroup and a solvable odd complement. -/
abbrev LargeOddPartRemainderAfterSolvableComplementsAt (m : ℕ) : Prop :=
  LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAt HasNormalSylowTwoWithSolvableComplement m

/-- The narrowed large odd-part estimate above the stated cutoff. -/
def LargeOddPartRemainderAfterSolvableComplementsBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → LargeOddPartRemainderAfterSolvableComplementsAt m

/-- The solvable-complement remainder and the middle-rank count give the
strict cumulative comparison above the common eventual cutoff. -/
theorem erdos_1160_sum_lt_of_middle_rank_and_remainder_after_solvable_complements {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterSolvableComplementsBound T) :
    ∀ m, max (2 ^ 31) T ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  apply erdos_1160_sum_lt_of_middle_rank_and_large_odd_part_after_twenty_one hrank
  intro hpower m hm
  have hm31 := (le_max_left (2 ^ 31) T).trans hm
  have hm256 : 256 ≤ m := (by decide : 256 ≤ 2 ^ 31).trans hm31
  have hbudget : 2 * 64 * 16 ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ m)
  exact large_odd_part_bound_at_of_remainder_after_prime_fourths_and_twenty_one_with
    HasNormalSylowTwoWithSolvableComplement (fun _ _ h => h.to_solvable)
    hpower hm31 (by omega) hbudget
    (mul_sum_large_normal_sylow_two_solvable_complement_classes_le hpower hm256 (by omega) (by omega))
    (hlarge m ((le_max_right (2 ^ 31) T).trans hm))

/-- The two narrowed residual counts give the eventual Erdős comparison. -/
theorem erdos_1160_variants_sum_of_middle_rank_and_remainder_after_solvable_complements {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterSolvableComplementsBound T) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) :=
  eventually_atTop.2 ⟨max (2 ^ 31) T, fun m hm =>
    (erdos_1160_sum_lt_of_middle_rank_and_remainder_after_solvable_complements hrank hlarge m hm).le⟩

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_twenty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_twenty_one

/-- info: 'Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_solvable_complements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_solvable_complements
