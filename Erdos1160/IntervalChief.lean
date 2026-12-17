module

public import Erdos1160.HigmanClassTwoEffective
public import Erdos1160.IntervalSoclePairs
public import Erdos1160.SeedThirteenPrimeSocleDivisors
public import Erdos1160.SolvableChiefCostCertificate

import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import Erdos1160.OrderEight
import Erdos1160.OrderEightMixedPrimeBounds
import Erdos1160.OrderEightyTight
import Erdos1160.OrderFiveHundredSixty
import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.OrderOneHundredSixtySharp
import Erdos1160.OrderOneHundredTwelve
import Erdos1160.OrderOneThousandOneHundredTwenty
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.OrderTwoHundredTwentyFourMarked
import all Erdos1160.RadicalChiefCubic
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import Erdos1160.SmallValues

/-!
# A chief factor recurrence on the divisors of one order

Each group either has trivial solvable radical or has a minimal normal
elementary abelian subgroup. For the first term use the possible simple
socles at the divisor itself. For the second, charge every smaller quotient
at the corresponding entry of the table.
-/

@[expose] public section

open Finset

namespace Erdos1160

open SeedThirteen SeedFifteen

/-- Orders of all possible nonabelian simple factors of order properly dividing `n`.
We keep the contribution of simple groups of order `n` separate. -/
structure ChiefFactors (n : ℕ) (S : Finset ℕ) : Prop where
  cover : ∀ s, s ∣ n → s ≠ n → SocleOrder s → s ∈ S
  triple : ∀ a ∈ insert n S, ∀ b ∈ insert n S, ∀ c ∈ insert n S, ¬ a * b * c ∣ n
  known : S ⊆ intervalFactorOrders

/-- Use only the factors that divide the order of this quotient. -/
def terminalCost (S : Finset ℕ) (t : ℕ) : ℕ :=
  SoclePairs.cost (S.filter (· ∣ t)) t

private theorem ChiefFactors.terminal_le {n t b : ℕ} {S : Finset ℕ} (h : ChiefFactors n S)
    (ht : t ∣ n) (ht' : 1 < t) (hn : 0 < n)
    (hb : t = n → SocleOrder n → gWith (fun G => IsSimpleGroup G) n ≤ b) :
    gWith (fun G => solvableRadical G = ⊥) t ≤ b + terminalCost S t := by
  have hsub := insert_subset_insert n (filter_subset (· ∣ t) S)
  apply SoclePairs.terminal_le ht ht' hn _ ((filter_subset _ _).trans h.known) _ hb
  · exact fun s hs he hm => mem_filter.mpr ⟨h.cover s (hs.trans ht) he hm, hs⟩
  · exact fun a ha b hb c hc => h.triple _ (hsub ha) _ (hsub hb) _ (hsub hc)

private theorem recurrence (t : ℕ) (ht : 0 < t) :
    g t ≤ gWith (fun G => solvableRadical G = ⊥) t +
      ∑ d ∈ radicalChiefDivisors t, g (t / d) * chiefWeight t d := by
  have h := count_with_radical_quotient_le (fun _ => True) (fun _ _ _ => Iff.rfl) t ht
  simp only [gWith, HasSolvableRadicalQuotientIn, and_true] at h
  rw [radicalChiefDivisors_eq]
  refine h.trans (Nat.add_le_add_left (sum_le_sum ?_) _)
  intro d hd
  have hp := (mem_filter.mp hd).2
  rw [Nat.factorization_def (t / d) (Nat.minFac_prime hp.one_lt.ne')]
  exact le_rfl

/-- Previously proved counts for small quotients in the recurrence. -/
def smallCounts : List (ℕ × ℕ) := [
  (8, 5),
  (16, 14),
  (32, 51),
  (56, 13),
  (64, 267),
  (80, 52),
  (112, 70),
  (160, 1894),
  (224, 297),
  (560, 8064),
  (1120, 278400)]

private theorem smallCounts_le : ∀ x ∈ smallCounts, g x.1 ≤ x.2 := by
  simp only [smallCounts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨g_eight_le_five,
    g_sixteen_le_fourteen,
    g_thirty_two_le_fifty_one,
    g_fifty_six_le_thirteen,
    g_sixty_four_le_267,
    g_eighty_le_fifty_two,
    g_one_hundred_twelve_le_seventy,
    g_one_hundred_sixty_le_1894,
    g_two_hundred_twenty_four_le_297,
    g_five_hundred_sixty_le,
    g_one_thousand_one_hundred_twenty_le⟩

/-- Use an independent bound when available and the chief factor estimate otherwise. -/
def chiefRow (S : Finset ℕ) (C : ℕ → ℕ) (t : ℕ) : ℕ :=
  match smallCounts.lookup t with
  | some b => b
  | none => terminalCost S t + ∑ d ∈ radicalChiefDivisors t, C (t / d) * chiefWeight t d

/-- It suffices to check one inequality per divisor. -/
theorem ChiefFactors.count_le {n b : ℕ} {S : Finset ℕ} (h : ChiefFactors n S)
    (C : ℕ → ℕ) (hn : 0 < n) (h₁ : 1 ≤ C 1)
    (hc : ∀ t ∈ socleFactoredDivisors n, 1 < t → chiefRow S C t ≤ C t)
    (hb : SocleOrder n → gWith (fun G => IsSimpleGroup G) n ≤ b) : g n ≤ b + C n := by
  rw [socleFactoredDivisors_eq] at hc
  suffices ∀ t, t ∣ n → ∀ u, (t = n → SocleOrder n → gWith (fun G => IsSimpleGroup G) n ≤ u) →
      g t ≤ u + C t from this n dvd_rfl b (fun _ => hb)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht u hu
    have ht₀ := Nat.pos_of_dvd_of_pos ht hn
    by_cases he : t = 1
    · rw [he, g_one]
      exact h₁.trans (Nat.le_add_left _ _)
    have hgt : 1 < t := by omega
    apply le_trans _ (Nat.add_le_add_left (hc t (Nat.mem_divisors.mpr ⟨ht, hn.ne'⟩) hgt) u)
    unfold chiefRow
    split
    · rename_i b he
      obtain ⟨l, r, hl, _⟩ := List.lookup_eq_some_iff.mp he
      have hm : (t, b) ∈ smallCounts := by rw [hl]; simp
      exact (smallCounts_le _ hm).trans (Nat.le_add_left _ _)
    apply (recurrence t ht₀).trans
    rw [← Nat.add_assoc]
    refine Nat.add_le_add (h.terminal_le ht hgt hn hu) (sum_le_sum ?_)
    intro d hd
    rw [radicalChiefDivisors_eq] at hd
    obtain ⟨hm, hp⟩ := mem_filter.mp hd
    have hd' := Nat.dvd_of_mem_divisors hm
    have hlt := Nat.div_lt_self ht₀ hp.one_lt
    have hne := (hlt.trans_le (Nat.le_of_dvd hn ht)).ne
    have hq := ih _ hlt ((Nat.div_dvd_of_dvd hd').trans ht) 0 (fun he => (hne he).elim)
    rw [zero_add] at hq
    exact Nat.mul_le_mul_right _ hq

/-- A bound for the simple groups at the full order is needed only when the
order passes all the necessary conditions for simplicity. -/
theorem ChiefFactors.pointwise {n m b : ℕ} {S : Finset ℕ} (h : ChiefFactors n S)
    (C : ℕ → ℕ) (hn : 0 < n) (h₁ : 1 ≤ C 1)
    (hc : ∀ t ∈ socleFactoredDivisors n, 1 < t → chiefRow S C t ≤ C t)
    (hb : SocleOrder n → gWith (fun G => IsSimpleGroup G) n ≤ b)
    (hlt : b + C n < Higman.higmanLowerBoundEval m) : g n < g (2 ^ m) :=
  lt_of_le_of_lt (h.count_le C hn h₁ hc hb)
    (lt_of_lt_of_le hlt (Higman.higmanLowerBoundEval_le m))

namespace ChiefFactors

/-- Read the stored bound at a quotient order. -/
def countAt (table : List (ℕ × ℕ)) (n : ℕ) : ℕ :=
  (table.lookup n).getD 0

/-- Add one row to the table of divisor bounds. -/
def fill (S : Finset ℕ) (table : List (ℕ × ℕ)) (n : ℕ) : List (ℕ × ℕ) :=
  (n, if n = 1 then 1 else chiefRow S (countAt table) n) :: table

/-- Adjoin the new divisors at each prime factor. -/
def divisorsOf (n : ℕ) : List ℕ :=
  n.primeFactorsList.foldl (fun ds p => ds ++ (ds.map (· * p)).filter (!ds.contains ·)) [1]

/-- Start with the trivial group and process each divisor after its proper divisors.
The proof checks every row independently of the order used to build this table. -/
def cap (n : ℕ) (S : Finset ℕ) : ℕ → ℕ :=
  countAt ((divisorsOf n).foldl (fill S) [])

/-- The numerical checks for the table and the comparison at the top order. -/
def Fits (m n : ℕ) (S : Finset ℕ) (b : ℕ) : Prop :=
  1 ≤ cap n S 1 ∧
    (∀ t ∈ socleFactoredDivisors n, 1 < t → chiefRow S (cap n S) t ≤ cap n S t) ∧
    b + cap n S n < Higman.higmanLowerBoundEval m

instance (m n : ℕ) (S : Finset ℕ) (b : ℕ) : Decidable (Fits m n S b) := by
  unfold Fits
  infer_instance

end ChiefFactors

/-- For orders ruled out by the tests for simplicity, one may take `b = 0`. -/
def ChiefComparison (m n : ℕ) : Prop :=
  ∃ S b, ChiefFactors n S ∧ ChiefFactors.Fits m n S b ∧
    (SocleOrder n → gWith (fun G => IsSimpleGroup G) n ≤ b)

theorem pointwise_of_chief_comparison {n m : ℕ} (hn : 0 < n) (h : ChiefComparison m n) :
    g n < g (2 ^ m) := by
  obtain ⟨S, b, hS, ⟨h₁, hc, hlt⟩, hb⟩ := h
  exact hS.pointwise _ hn h₁ hc hb hlt

end Erdos1160

/-- info: 'Erdos1160.ChiefFactors.pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ChiefFactors.pointwise

/-- info: 'Erdos1160.pointwise_of_chief_comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_chief_comparison
