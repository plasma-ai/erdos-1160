module

public import Erdos1160.OddPartInterval
public import Erdos1160.SylowLiftOrders
public import Erdos1160.SeedFourteenSolvableChiefRecurrence

import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import all Erdos1160.IntervalChief
import Erdos1160.Order5120Count
import Erdos1160.Order7168Count
import Erdos1160.Order10240Count
import Erdos1160.Order14336Count
import Erdos1160.Order20480SharpCount
import Erdos1160.Order28672Count
import all Erdos1160.SeedFourteenSolvableChiefRecurrence
import Erdos1160.SimpleSylowDivisorSolvability
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount

/-!
# Binary chief factors in solvable groups

When the image of the conjugation action on a binary chief factor must
be a two-group, irreducibility forces the factor to have order two.
Apply this test at each divisor and use independent bounds on the
quotients with prime odd part.
-/

@[expose] public section

namespace Erdos1160.SolvableInterval

open Finset SeedThirteen SeedFourteen ChiefFactors

def counts : List (ℕ × ℕ) := [
  (5120, 3824822854140189900537856),
  (7168, 2747655179291009530986496),
  (10240, 10181084262772810319921642229370880),
  (14336, 24539118532651510916805587741073408),
  (20480, 2 ^ 138),
  (28672, 2 ^ 138)] ++ smallCounts

private theorem counts_le : ∀ x ∈ counts, g x.1 ≤ x.2 := by
  simp only [counts, List.cons_append, List.nil_append, List.forall_mem_cons]
  exact ⟨order5120_le, order7168_count_le, order10240_le, order14336_count_le,
    order20480_le_two_pow_138, order28672_count_le_two_pow_138, smallCounts_le⟩

def row (C : ℕ → ℕ) (t : ℕ) : ℕ :=
  match counts.lookup t with
  | some b => b
  | none => ∑ d ∈ radicalChiefDivisors t,
      if binaryChiefExcluded d (t / d) then 0 else C (t / d) * chiefWeight t d

def bound (n : ℕ) : ℕ → ℕ :=
  countAt ((divisorsOf n).foldl (fun xs t =>
    (t, if t = 1 then 1 else row (countAt xs) t) :: xs) [])

theorem solvable_le {n : ℕ} (hn : 0 < n) (C : ℕ → ℕ) (h₁ : 1 ≤ C 1)
    (hc : ∀ t ∈ socleFactoredDivisors n, 1 < t → row C t ≤ C t) :
    ∀ t, t ∣ n → gWith (fun G => Group.IsSolvable G) t ≤ C t := by
  rw [socleFactoredDivisors_eq] at hc
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have hle : gWith (fun G => Group.IsSolvable G) t ≤ g t := by
      simpa only [gWith, and_true, g] using
        (Higman.gWith_le_of_order_cover (n := t) (P := fun G => Group.IsSolvable G)
          (Q := fun _ => True) (fun _ _ _ => trivial))
    have ht₀ := Nat.pos_of_dvd_of_pos ht hn
    by_cases he : t = 1
    · exact hle.trans (by rw [he, g_one]; exact h₁)
    have hgt : 1 < t := by omega
    apply le_trans _ (hc t (Nat.mem_divisors.mpr ⟨ht, hn.ne'⟩) hgt)
    unfold row
    split
    · rename_i b he
      obtain ⟨l, r, hl, _⟩ := List.lookup_eq_some_iff.mp he
      exact hle.trans (counts_le (t, b) (by rw [hl]; simp))
    rw [radicalChiefDivisors_eq]
    refine (gWith_solvable_le_sum_chief_factors_of_fixed_bounds
      SeedFourteen.chiefCost chiefCost_bound t hgt).trans (sum_le_sum fun d hd => ?_)
    obtain ⟨hm, hp⟩ := mem_filter.mp hd
    have hd' := Nat.dvd_of_mem_divisors hm
    have hq := ih _ (Nat.div_lt_self ht₀ hp.one_lt) ((Nat.div_dvd_of_dvd hd').trans ht)
    by_cases hx : binaryChiefExcluded d (t / d)
    · simp [SeedFourteen.chiefCost, hx]
    simpa only [SeedFourteen.chiefCost, ite_eq_right hx, chiefWeight, refinedChiefActionCount,
      Nat.factorization_def (t / d) (Nat.minFac_prime hp.one_lt.ne')] using
      Nat.mul_le_mul_right (chiefWeight t d) hq

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem check :
    1 ≤ bound 143360 1 ∧
    (∀ t ∈ socleFactoredDivisors 143360, 1 < t →
      row (bound 143360) t ≤ bound 143360 t) ∧
    bound 143360 35840 < Higman.higmanLowerBoundEval 16 ∧
    bound 143360 71680 < Higman.higmanLowerBoundEval 17 ∧
    bound 143360 143360 < Higman.higmanLowerBoundEval 18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem excluded : ∀ s ∈ socleFactoredDivisors 143360,
    s.primeFactors.card ≤ 2 ∨ noCharacter s 7 ∨ Excluded s := by
  decide +kernel

private theorem comparison {n m : ℕ} (hd : n ∣ 143360)
    (hb : bound 143360 n < Higman.higmanLowerBoundEval m) : g n < g (2 ^ m) := by
  have hs := excluded
  rw [socleFactoredDivisors_eq] at hs
  have hsol : g n ≤ gWith (fun G => Group.IsSolvable G) n := by
    suffices gWith (fun _ => True) n ≤ gWith (fun G => Group.IsSolvable G) n by
      simpa only [gWith, and_true, g] using this
    apply Higman.gWith_le_of_order_cover
    intro G hG _
    refine isSolvable_of_simple_divisor_orders ?_ G hG
    intro H hd' hi
    let : IsSimpleGroup H := hi
    by_contra hns
    have ho := socleOrder_of_simple H hns
    rcases hs _ (Nat.mem_divisors.mpr ⟨hd'.trans hd, by decide⟩) with h | h | h
    · exact ho.divisor (Or.inr (Or.inl h))
    · exact character_test ho h
    exact not_excluded ho h
  exact lt_of_le_of_lt (hsol.trans (solvable_le (by decide : 0 < 143360)
    _ check.1 check.2.1 _ hd)) (hb.trans_le (Higman.higmanLowerBoundEval_le m))

theorem thirty_five {a m : ℕ} (ha : a ≤ 12) (hm : 16 ≤ m) (hn : 2 ^ a * 35 ≤ 2 ^ m) :
    g (2 ^ a * 35) < g (2 ^ m) := by
  refine strict_of_odd_part_bounds (b := 5) (lo := 10) (by decide) (by decide) ha hm hn ?_
  intro i hi hi'
  interval_cases i
  · exact comparison (by decide) check.2.2.1
  · exact comparison (by decide) check.2.2.2.1
  · exact comparison dvd_rfl check.2.2.2.2

/-- The six products of distinct odd primes strictly between 32 and 64. -/
def primeProducts : Finset ℕ := {33, 35, 39, 51, 55, 57}

theorem interval {a m u : ℕ} (hu : u ∈ primeProducts)
    (ha : a ≤ 12) (hm : 16 ≤ m) (hn : 2 ^ a * u ≤ 2 ^ m) :
    g (2 ^ a * u) < g (2 ^ m) := by
  by_cases h : u = 35
  · subst u
    exact thirty_five ha hm hn
  refine SylowLift.interval ?_ ha hm hn
  simp only [primeProducts, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
  tauto

end Erdos1160.SolvableInterval

/-- info: 'Erdos1160.SolvableInterval.thirty_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SolvableInterval.thirty_five

/-- info: 'Erdos1160.SolvableInterval.interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SolvableInterval.interval
