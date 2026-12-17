module

public import Erdos1160.FifteenCandidateOrders
public import Erdos1160.FifteenExtendedFactorBounds
public import Erdos1160.FifteenPaidNonsolvableRows
public import Erdos1160.FifteenZeroFactorInventory
import all Erdos1160.SeedFourteenSingleSocleLiftCount

/-!
# Proper simple factors below the fifteenth power of two

For a group of order `n`, the order of the socle of its quotient by the
solvable radical divides `n`. The single-socle lift bound sums over the
possible proper divisors. Nine orders need more than `2^143` for this sum.
-/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen Erdos1160.FiniteRange

namespace Erdos1160.SeedFifteen

/-- Upper bound on the contribution from proper simple socles at a single order. -/
def properSocleCap (n : ℕ) : ℕ :=
  match n with
  | 23040 => 9 * 2 ^ 149
  | 25920 | 30240 => 2 ^ 149
  | 23520 => 2 ^ 148
  | 17280 | 25200 | 32400 => 2 ^ 146
  | 21600 => 2 ^ 145
  | 28224 => 2 ^ 144
  | _ => 2 ^ 143

def properOrders (n : ℕ) := extendedFactorOrders.filter (· ∣ n)

def ProperDivisorTest (n : ℕ) : Prop :=
  ∀ m ∈ socleFactoredDivisors n, m = n ∨ Odd m ∨ m.primeFactors.card ≤ 2 ∨
    m ∈ extendedFactorOrders ∨ m ∈ zeroFactorInventory ∨ ExcludedByDivisorTest m

noncomputable instance (n : ℕ) : Decidable (ProperDivisorTest n) := by
  unfold ProperDivisorTest
  infer_instance

/-- The three orders counted separately need no estimate here. -/
def ProperSocleCheck (n : ℕ) : Prop :=
  n ∈ fifteenPaidNonsolvableOrders ∨ (ProperDivisorTest n ∧
    singleSocleLiftCharge (properOrders n) n 10 extendedAutCap extendedFactorCap ≤ properSocleCap n)

noncomputable instance (n : ℕ) : Decidable (ProperSocleCheck n) := by
  unfold ProperSocleCheck
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem single_socle_le_simple_add_cap {n : ℕ} (hn : n ∈ fifteenCandidates)
    (hp : n ∉ fifteenPaidNonsolvableOrders) (ht : ProperSocleCheck n) :
    gWith HasSimpleRadicalSocle n ≤ gWith (fun G => IsSimpleGroup G) n + properSocleCap n := by
  obtain ⟨htest, hcharge⟩ := ht.resolve_left hp
  have hn' : 0 < n := (show ∀ k ∈ fifteenCandidates, 0 < k by decide +kernel) n hn
  refine (single_radical_socle_lift_bound hn' _ _ _ ?_ ?_ ?_ ?_).trans
    (Nat.add_le_add_left hcharge _)
  · intro H hi hns hd
    let : IsSimpleGroup H := hi
    have h := htest _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, hn'.ne'⟩)
    rcases h with h | h | h | h | h | h
    · exact Or.inl h
    · exact (excludedByDivisorTest_false H hns (Or.inl h)).elim
    · exact (excludedByDivisorTest_false H hns (Or.inr (Or.inl h))).elim
    · exact Or.inr (mem_filter.mpr ⟨h, hd⟩)
    · exact (zeroFactorInventory_false H hns h).elim
    · exact (excludedByDivisorTest_false H hns h).elim
  · intro H hi hna hs
    exact (extended_factor_bounds (mem_filter.mp hs).1).1 H hi hna rfl
  · intro s hs
    exact (extended_factor_bounds (mem_filter.mp hs).1).2
  · intro s hs
    have hmin : ∀ k ∈ extendedFactorOrders, 60 ≤ k := by decide +kernel
    have hmax : ∀ k ∈ fifteenCandidates, k < 32768 := by decide +kernel
    have := hmin s (mem_filter.mp hs).1
    have := hmax n hn
    omega

/-- Split the checks for the 285 candidate orders into successive blocks of eight. -/
def properSocleBlock (i : ℕ) : List ℕ := (fifteenCandidateList.drop (8 * i)).take 8

end Erdos1160.SeedFifteen
