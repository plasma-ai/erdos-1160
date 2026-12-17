module

public import Erdos1160.HigmanSimsFinite8192Endpoint
public import Erdos1160.LargeSolvablePrimeTail
public import Erdos1160.OddPartTwentySevenCountBudget
public import Erdos1160.OddPartTwentySevenResidualCount
public import Erdos1160.OddTwentyOneEffectiveTail
public import Erdos1160.SolvablePrimeSquareCount

import Erdos1160.LargeNormalSolvableTail
import Erdos1160.NormalSylowTwoNilpotentActionCover
import Erdos1160.PrimeOddPartAffine
import Erdos1160.PrimeSquareRemainderRemoval
import Mathlib.Data.Nat.Log

/-!
# Pointwise tails for large prime odd parts and odd parts 21, 25 and 27
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem two_pow_mul_odd_lt_first_dyadic {a q : ℕ} (hq : Odd q) (h : 1 < q) :
    2 ^ a * q < 2 ^ (a + Nat.clog 2 q) := by
  rw [pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos a)
  refine (Nat.le_pow_clog (by decide) q).lt_of_ne ?_
  intro he
  exact hq.not_two_dvd_nat (he ▸ dvd_pow (by decide : 2 ∣ 2)
    (Nat.clog_pos (by decide : 1 < 2) h).ne')

private theorem g_le_of_large_odd_part_residual {n m : ℕ} (hn : 1 ≤ n) (hnm : n < 2 ^ m)
    (hq : 17 ≤ oddPart n) (hm : 25473 ≤ m) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → ¬ HasNormalSolvable (oddPart n) G →
      ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G → P G)
    (hcount : 4 * gWith P n ≤ g (2 ^ m)) : g n ≤ g (2 ^ m) := by
  let p := oddPart n
  have hmem : n ∈ (Ico 1 (2 ^ m)).filter (fun k => 17 ≤ oddPart k) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hn, hnm⟩, hq⟩
  have hbudget : 4 * 9 ≤ 2 ^ m :=
    (by decide : 4 * 9 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hodd : 4 * gWith (HasNormalSolvable p) n ≤ g (2 ^ m) :=
    (Nat.mul_le_mul_left 4 (single_le_sum
      (f := fun k => gWith (HasNormalSolvable (oddPart k)) k) (fun _ _ => Nat.zero_le _) hmem)).trans
      (mul_sum_large_normal_solvable_classes_le powerUpperBound_finite_6144_endpoint
        (by omega) (by omega) hbudget)
  have htwo : 4 * gWith (HasNormalSylowTwoWithNilpotentComplement p) n ≤ g (2 ^ m) :=
    (Nat.mul_le_mul_left 4 (single_le_sum
      (f := fun k => gWith (HasNormalSylowTwoWithNilpotentComplement (oddPart k)) k)
      (fun _ _ => Nat.zero_le _) hmem)).trans
      (mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le
        powerUpperBound_finite_6144_endpoint (by omega) (by omega) hbudget)
  have hsub : classesWith (fun G => ¬ HasNormalSolvable p G) n ⊆
      classesWith (HasNormalSylowTwoWithNilpotentComplement p) n ∪ classesWith P n := by
    rintro _ ⟨G, ⟨hG, hGodd⟩, rfl⟩
    by_cases hGtwo : HasNormalSylowTwoWithNilpotentComplement p G
    · exact Or.inl ⟨G, ⟨hG, hGtwo⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hcover G hG hGodd hGtwo⟩, rfl⟩
  have hother : gWith (fun G => ¬ HasNormalSolvable p G) n ≤
      gWith (HasNormalSylowTwoWithNilpotentComplement p) n + gWith P n :=
    (Set.ncard_le_ncard hsub ((classesWith_finite _ _).union
      (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)
  rw [g_eq_normal_solvable_add_other p n]
  omega

/-- Even orders with prime odd part at least seventeen satisfy the first dyadic
comparison from dyadic exponent 25473. -/
theorem g_two_pow_mul_large_prime_le_at_first_dyadic {a q : ℕ} (ha : 0 < a) (hq : q.Prime)
    (hq17 : 17 ≤ q) (hm : 25473 ≤ a + Nat.clog 2 q) :
    g (2 ^ a * q) ≤ g (2 ^ (a + Nat.clog 2 q)) := by
  let n := 2 ^ a * q
  let m := a + Nat.clog 2 q
  let f (k : ℕ) := if oddPart k % 4 = 3 then
    gWith (fun G => ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart k) G) k
    else gWith (SolvablePrimeResidual (oddPart k)) k
  let P (G : FiniteGrp.{0}) := if q % 4 = 3 then
    ¬ HasNormalSylowTwoWithNilpotentComplement q G else SolvablePrimeResidual q G
  have hq2 : q ≠ 2 := by omega
  have ho := hq.odd_of_ne_two hq2
  have hn : 1 ≤ n := Nat.mul_pos (Nat.two_pow_pos a) hq.pos
  have hnm : n < 2 ^ m := two_pow_mul_odd_lt_first_dyadic ho (by omega)
  have hodd : oddPart n = q := by
    change oddPart (2 ^ a * q) = q
    rw [oddPart, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two ho.not_two_dvd_nat]
  have hdvd : 2 ∣ n := (dvd_pow (by decide : 2 ∣ 2) ha.ne').trans (dvd_mul_right _ _)
  have hmem : n ∈ (Ico 1 (2 ^ m)).filter (fun k => 17 ≤ oddPart k ∧ (oddPart k).Prime ∧ 2 ∣ k) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hn, hnm⟩, hodd ▸ hq17, hodd ▸ hq, hdvd⟩
  have hbudget : 4 * 9 ≤ 2 ^ m :=
    (by decide : 4 * 9 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hcount : 4 * f n ≤ g (2 ^ m) :=
    (Nat.mul_le_mul_left 4 (single_le_sum (fun _ _ => Nat.zero_le _) hmem)).trans
      (mul_sum_large_prime_mixed_classes_le powerUpperBound_finite_6144_endpoint
        (by omega) (by omega) hbudget)
  have hrow : gWith P n = f n := by
    by_cases h4 : q % 4 = 3 <;> simp only [P, f, hodd, h4, ite_true, ite_false]
  apply g_le_of_large_odd_part_residual hn hnm (hodd ▸ hq17) hm P _ (hrow.symm ▸ hcount)
  intro G hG hGodd hGtwo
  rw [hodd] at hGodd hGtwo
  by_cases h4 : q % 4 = 3
  · simpa only [P, h4, ite_true] using hGtwo
  · simpa only [P, h4, ite_false, SolvablePrimeResidual] using
      And.intro (isSolvable_of_card_two_pow_mul_prime hq hq2 hG) (And.intro hGodd hGtwo)

/-- Orders with odd part twenty-one satisfy the first dyadic comparison from
dyadic exponent 35740. -/
theorem g_two_pow_mul_twenty_one_le_at_first_dyadic {a : ℕ} (ha : 35740 ≤ a + 5) :
    g (2 ^ a * 21) ≤ g (2 ^ (a + 5)) := by
  have hnm : 2 ^ a * 21 < 2 ^ (a + 5) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos a)
  have hbudget : 8 * 1 * 9 ≤ 2 ^ (a + 5) :=
    (by decide : 8 * 1 * 9 ≤ 2 ^ 7).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hcount := mul_odd_twenty_one_order_le (L := 1) powerUpperBound_finite_6144_endpoint
    (by omega) (by omega) hbudget hnm
  exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (by simpa only [one_mul] using hcount)

/-- Orders with odd part twenty-five satisfy the first dyadic comparison from
dyadic exponent 34748. -/
theorem g_two_pow_mul_twenty_five_le_at_first_dyadic {a : ℕ} (ha : 34748 ≤ a + 5) :
    g (2 ^ a * 25) ≤ g (2 ^ (a + 5)) := by
  have hnm : 2 ^ a * 25 < 2 ^ (a + 5) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos a)
  have hodd : oddPart (2 ^ a * 25) = 25 := by
    rw [oddPart, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two (by decide : ¬ 2 ∣ 25)]
  have hlarge : 17 ≤ oddPart (2 ^ a * 25) := by rw [hodd]; decide
  have hbudget : 4 * 9 ≤ 2 ^ (a + 5) :=
    (by decide : 4 * 9 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hcount := mul_solvable_prime_square_order_count_le (L := 4) (p := 5)
    powerUpperBound_finite_6144_endpoint (by omega) (by omega) hbudget (by decide) le_rfl hnm
  rw [mul_assoc] at hcount
  apply g_le_of_large_odd_part_residual (Nat.mul_pos (Nat.two_pow_pos a) (by decide))
    hnm hlarge (by omega) (SolvablePrimeSquareResidual 5) _
    ((Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans hcount)
  intro G hG hGodd hGtwo
  rw [hodd] at hGodd hGtwo
  exact ⟨isSolvable_of_prime_square_odd_part_order hG ⟨5, by decide, hodd⟩, hGodd, hGtwo⟩

/-- Orders with odd part twenty-seven satisfy the first dyadic comparison from
dyadic exponent 35740. -/
theorem g_two_pow_mul_twenty_seven_le_at_first_dyadic {a : ℕ} (ha : 35740 ≤ a + 5) :
    g (2 ^ a * 27) ≤ g (2 ^ (a + 5)) := by
  have hnm : 2 ^ a * 27 < 2 ^ (a + 5) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos a)
  have hodd : oddPart (2 ^ a * 27) = 27 := by
    rw [oddPart, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two (by decide : ¬ 2 ∣ 27)]
  have hlarge : 17 ≤ oddPart (2 ^ a * 27) := by rw [hodd]; decide
  have hbudget : 4 * 9 ≤ 2 ^ (a + 5) :=
    (by decide : 4 * 9 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hcount := mul_odd_part_twenty_seven_order_le (L := 4) powerUpperBound_finite_6144_endpoint
    (by omega) (by omega) hbudget hnm (gWith_odd_part_twenty_seven_residual_le a)
  rw [mul_assoc] at hcount
  apply g_le_of_large_odd_part_residual (Nat.mul_pos (Nat.two_pow_pos a) (by decide))
    hnm hlarge (by omega) OddPartTwentySevenResidual _
    ((Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans hcount)
  intro G _ hGodd hGtwo
  rw [hodd] at hGodd hGtwo
  exact ⟨hGodd, hGtwo⟩

end Erdos1160

/-- info: 'Erdos1160.g_two_pow_mul_large_prime_le_at_first_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_large_prime_le_at_first_dyadic

/-- info: 'Erdos1160.g_two_pow_mul_twenty_one_le_at_first_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_twenty_one_le_at_first_dyadic

/-- info: 'Erdos1160.g_two_pow_mul_twenty_five_le_at_first_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_twenty_five_le_at_first_dyadic

/-- info: 'Erdos1160.g_two_pow_mul_twenty_seven_le_at_first_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_twenty_seven_le_at_first_dyadic
