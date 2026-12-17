module

public import Erdos1160.OddTwentyOneCayleyCoreBound

import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderThreeHundredThirtySix

/-!
# Bounds for the nonsolvable order-twenty-one core quotients
-/

@[expose] public section

namespace Erdos1160

/-- There are no nonsolvable binary-core-free classes of odd part
twenty-one outside the two possible orders. -/
theorem gWith_nonsolvable_core_free_odd_twenty_one_le (u : ℕ) :
    gWith (fun Q => ¬ Group.IsSolvable Q ∧
      ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) (2 ^ u * 21) ≤
      if u = 3 then 1400 else if u = 4 then 93864 else 0 := by
  let P (Q : FiniteGrp.{0}) := ¬ Group.IsSolvable Q ∧
    ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥
  have hle : gWith P (2 ^ u * 21) ≤ g (2 ^ u * 21) :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)
  change gWith P (2 ^ u * 21) ≤ _
  by_cases h3 : u = 3
  · subst u
    exact hle.trans g_one_hundred_sixty_eight_le_1400
  by_cases h4 : u = 4
  · subst u
    exact hle.trans g_three_hundred_thirty_six_le_93864
  have hEmpty : classesWith P (2 ^ u * 21) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨Q, ⟨hQ, hNS, hCore⟩, _⟩
    exact (binary_exponent_eq_three_or_four_of_nonsolvable_odd_twenty_one_core_free hQ hNS hCore).elim h3 h4
  change (classesWith P (2 ^ u * 21)).ncard ≤ _
  rw [hEmpty, Set.ncard_empty, ite_eq_right h3, ite_eq_right h4]

/-- All nonsolvable groups of odd part twenty-one fit the effective
per-order allowance for the two counted quotient cases. -/
theorem mul_odd_twenty_one_nonsolvable_count_le {M C a m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 2 * L * C ≤ 2 ^ m) (hn : 2 ^ a * 21 < 2 ^ m) :
    L * 2 ^ m * gWith (fun G => ¬ Group.IsSolvable G) (2 ^ a * 21) ≤ g (2 ^ m) := by
  have hsub : gWith (fun G => ¬ Group.IsSolvable G) (2 ^ a * 21) ≤
      gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven (2 ^ a * 21) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, hNS⟩
    exact ⟨hG, has_eight_sylow_seven_core_quotient_of_nonsolvable_odd_twenty_one hG hNS⟩
  exact (Nat.mul_le_mul_left _ hsub).trans
    (mul_odd_twenty_one_eight_sylow_seven_core_count_le hpower hm hM hbudget hn)

end Erdos1160

/-- info: 'Erdos1160.mul_odd_twenty_one_nonsolvable_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_nonsolvable_count_le
