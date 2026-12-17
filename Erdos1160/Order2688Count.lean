module

public import Erdos1160.Order2688KleinQuotient
public import Erdos1160.Order2688SmallQuotientCounts
public import Erdos1160.Order1344Count

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OddTwentyOneCayleyCoreBound
import Erdos1160.Order896Count
import Erdos1160.OrderEightyFour
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.OrderThreeHundredThirtySix
import Erdos1160.PrimeTimesSmaller
import Erdos1160.SmallChiefFactorExtensionCount
import Erdos1160.SolvableChiefFactor
import Erdos1160.SolvableChiefFactorRecurrence
import Erdos1160.SolvableOddTwentyOneCore

/-!
# Groups of order 2688

The binary core contains an elementary abelian chief factor. The smaller
quotient counts and the action covers bound its possible extensions.
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance order2688PrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem order2688_binary_core_ne_bot (E : FiniteGrp.{0}) (hE : Nat.card E = 2688)
    (P : Sylow 2 E) : P.normalCore ≠ ⊥ := by
  intro hP
  have hcore (N : Subgroup E) (hN : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ := by
    let : N.Normal := hN
    have hle : N ≤ P.normalCore := Subgroup.normal_le_normalCore.mpr (hp.le_sylow_of_normal P)
    exact le_bot_iff.mp (hP ▸ hle)
  have hE' : Nat.card E = 2 ^ 7 * 21 := hE
  by_cases hsolv : Group.IsSolvable E
  · let : Group.IsSolvable E := hsolv
    have h := (normal_hall_oddTwentyOne_and_exponent_le_two_of_solvable hE' hcore).1
    omega
  · rcases binary_exponent_eq_three_or_four_of_nonsolvable_odd_twenty_one_core_free
      hE' hsolv hcore with h | h <;> omega

private theorem order2688_prime_power_parameters {p r q s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : 0 < r) (hs : 0 < s) (h : p ^ r = q ^ s) : p = q ∧ r = s := by
  have he : p = q := (hp.pow_minFac hr.ne').symm.trans
    ((congrArg Nat.minFac h).trans (hq.pow_minFac hs.ne'))
  subst q
  exact ⟨rfl, Nat.pow_right_injective hp.one_lt h⟩

private def order2688ChiefCost (d q : ℕ) : ℕ :=
  (if d = 2 then 1 else if d = 3 then 2 ^ q.factorization 2 else
    if d = 4 ∧ q = 672 then 96 else q) * d ^ (q.factorization d.minFac + 1).choose 2

private theorem order2688_chief_cost :
    ElementaryChiefFactorQuotientBounds (fun _ => True) order2688ChiefCost := by
  intro p r q hp hr Q hQ _
  let : Fact p.Prime := hp
  by_cases h2 : p ^ r = 2
  · obtain ⟨rfl, rfl⟩ := order2688_prime_power_parameters hp.out Nat.prime_two hr
      (by decide : 0 < 1) (h2.trans (pow_one 2).symm)
    have h := gWith_elementary_two_extension_le_of_irreducible_action Q
    rw [hQ] at h
    simpa only [order2688ChiefCost, pow_one, ite_true, one_mul, Nat.prime_two.minFac_eq] using h
  by_cases h3 : p ^ r = 3
  · obtain ⟨rfl, rfl⟩ := order2688_prime_power_parameters hp.out Nat.prime_three hr
      (by decide : 0 < 1) (h3.trans (pow_one 3).symm)
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := gWith_elementary_three_extension_le_of_irreducible_action Q
    rw [hQ] at h
    simpa only [order2688ChiefCost, pow_one, ite_eq_right (by decide : (3 : ℕ) ≠ 2), ite_true,
      Nat.prime_three.minFac_eq] using h
  by_cases h4 : p ^ r = 4 ∧ q = 672
  · obtain ⟨rfl, rfl⟩ := order2688_prime_power_parameters hp.out Nat.prime_two hr
      (by decide : 0 < 2) (h4.1.trans (by decide : (4 : ℕ) = 2 ^ 2))
    obtain rfl := h4.2
    let K := Multiplicative (ZMod 2 × ZMod 2)
    let e : ElementaryAbelianCoordinates 2 2 ≃* K :=
      (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).toAddEquiv.toMultiplicative
    have hc : order2688ChiefCost (2 ^ 2) 672 = 96 * 4 ^ 15 := by decide +kernel
    rw [hc]
    change gWith (HasIrreducibleElementaryExtension 2 2 Q) 2688 ≤ 96 * 4 ^ 15
    refine (Higman.gWith_le_of_order_cover (Q := fun E => Nonempty (GroupExtension K E Q)) ?_).trans
      (gWith_order2688_fixed_klein_quotient_le Q hQ)
    rintro E _ ⟨S, _⟩
    exact ⟨changeKernel e.symm S⟩
  have h := gWith_elementary_abelian_extension_le_of_irreducible_action p r Q
  rw [hQ] at h
  simpa only [order2688ChiefCost, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    hp.out.pow_minFac hr.ne', pow_mul] using h

private def order2688QuotientCap : ℕ → ℕ
  | 2 => 19321873413612
  | 3 => 826518130
  | 4 => 233897440
  | 7 => 2958358
  | 8 => 93864
  | 16 => 1400
  | 32 => 27
  | 64 => 12
  | 128 => 3
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem order2688_chief_divisors :
    (2688 : ℕ).divisors.filter IsPrimePow = {2, 3, 4, 7, 8, 16, 32, 64, 128} := by
  decide +kernel

private theorem order2688_quotient_le {d : ℕ}
    (hd : d ∈ (2688 : ℕ).divisors.filter IsPrimePow) : g (2688 / d) ≤ order2688QuotientCap d := by
  rw [order2688_chief_divisors] at hd
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_order1344_le_19321873413612
  · exact order896_le
  · exact g_order672_le_233897440
  · exact g_three_hundred_eighty_four_le_2958358
  · exact g_three_hundred_thirty_six_le_93864
  · exact g_one_hundred_sixty_eight_le_1400
  · exact g_eighty_four_le_twenty_seven
  · change g (7 * 6) ≤ 6 * 2
    simpa only [g_six] using
      g_prime_mul_le_of_lt Nat.prime_seven (by decide : 0 < 6) (by decide)
  · change g (7 * 3) ≤ 3
    simpa only [g_prime Nat.prime_three, mul_one] using
      g_prime_mul_le_of_lt Nat.prime_seven (by decide : 0 < 3) (by decide)

/-- The total count at order 2688 follows from the elementary chief-factor
extension bounds and the counts for the nine smaller quotient orders. -/
theorem order2688_le : g 2688 ≤ 64664738052206876735 := by
  have hcount := gWith_le_sum_elementary_chief_factors_of_fixed_bounds
    (fun _ => True) (fun _ => True) order2688ChiefCost order2688_chief_cost 2688 (by decide)
    (fun E hE _ => by
      let P : Sylow 2 E := default
      let : Group.IsNilpotent P.normalCore := (P.isPGroup'.to_le P.normalCore_le).isNilpotent
      obtain ⟨N, p, r, hN, _, _, hmin, hp, hr, hcard, he⟩ :=
        exists_minimal_normal_elementary_abelian P.normalCore (order2688_binary_core_ne_bot E hE P)
      exact ⟨N, p, r, hN, hp, hr, hcard, he, hmin, trivial⟩)
  calc
    g 2688 ≤ ∑ d ∈ (2688 : ℕ).divisors.filter IsPrimePow,
        g (2688 / d) * order2688ChiefCost d (2688 / d) := by
      simpa only [gWith, g, and_true] using hcount
    _ ≤ ∑ d ∈ (2688 : ℕ).divisors.filter IsPrimePow,
        order2688QuotientCap d * order2688ChiefCost d (2688 / d) :=
      sum_le_sum fun d hd => Nat.mul_le_mul_right _ (order2688_quotient_le hd)
    _ = _ := by rw [order2688_chief_divisors]; decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order2688_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2688_le
