module

public import Erdos1160.OddNineRanks

import all Erdos1160.OddNineRanks
import all Erdos1160.Order9216CoreCount
import Erdos1160.Order6144PositiveQuotientCount
import Erdos1160.DyadicThreeCarry
import Erdos1160.Order1024ClassBound

/-! # Order 18432 with an order-nine Hall subgroup -/

@[expose] public section

namespace Erdos1160.Order18432

/-- An order-nine complement has at most two generators. Its normalized images
lie in a fixed Sylow three-subgroup. -/
theorem normal_sylow_two_odd_nine_le_eleven (a : ℕ) (ha : a ≤ 11) :
    gWith HasNormalSylowTwo (2 ^ a * 9) ≤ g (2 ^ a) * (2 * 729 ^ 2) := by
  refine OddNine.normal_two_le a 729 (by decide) ?_
  have h : ∀ r : Fin 12, 3 ^ (r.val / 2 + (r.val / 2).factorial.factorization 3) ≤ 729 :=
    by decide +kernel
  exact fun r => h ⟨r.val, by omega⟩

private def cap (n r : ℕ) : ℕ :=
  if n = 10 then 2 ^ 60 else
    order9216KernelCap ⟨(9 - n) % 4, Nat.mod_lt _ (by decide)⟩
      ⟨(r - 4) % 6, Nat.mod_lt _ (by decide)⟩

private theorem bounds : OddNine.RankBounds 11 cap := by
  intro n hn hn' r hr hr'
  unfold cap
  split
  · subst n
    exact (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 1024)).trans
      order1024_classes_le_two_pow60
  let i : Fin 4 := ⟨(9 - n) % 4, Nat.mod_lt _ (by decide)⟩
  let j : Fin 6 := ⟨(r - 4) % 6, Nat.mod_lt _ (by decide)⟩
  have hi : 10 - (i.val + 1) = n := by dsimp [i]; omega
  have hj : 4 + j.val = r := by dsimp [j]; omega
  have h := Erdos1160.kernel_cap i j (by rw [hi, hj]; exact hr')
  rw [hi, hj] at h
  exact h

/-- The three normal families and the four mixed core sizes cover every order-18432 group. -/
theorem order18432_count_le : g 18432 ≤ 154986871805083250713402008972105146425344 := by
  have hb : g 2048 ≤ 2131693436678813890783801344 := by
    have h := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 11) (by decide)
    change 2 * g 2048 ≤ g 6144 at h
    have hu := order6144_positive_quotient_count_le
    omega
  exact (OddNine.count_le (D := 729) (by decide) bounds hb
    order6144_positive_quotient_count_le (by decide) (by decide +kernel)).trans (by decide +kernel)

/-- The order-18432 solvable row of the exponent-fifteen subtotal. -/
theorem order18432_solvable_count_le :
    gWith (fun G => Group.IsSolvable G) 18432 ≤ 154986871805083250713402008972105146425344 :=
  (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 18432)).trans
    order18432_count_le

end Erdos1160.Order18432

/-- info: 'Erdos1160.Order18432.order18432_solvable_count_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order18432.order18432_solvable_count_le
