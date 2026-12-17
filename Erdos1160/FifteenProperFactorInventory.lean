module

public import Erdos1160.FiniteOddOrderTheoremCount
public import Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.Order16128NonsolvableCount
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedThirteenTransferRows

/-! # Possible orders of proper simple factors at exponent fifteen -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

def zeroFactorInventory : Finset ℕ := [
  2808, 3168, 3648, 3744, 4320, 4928, 5148, 5460, 5472, 6336, 6600, 6864, 7296, 7488, 8160,
  8288, 8320, 8424, 8580, 8624, 8800, 8840, 8960, 9000, 9408, 9504, 9520, 9568, 9600, 9672,
  9720, 9800, 9856, 9900, 9920, 10080, 10208, 10224, 10296, 10400, 10472, 10500, 10584, 10692,
  10800, 11016, 11088, 11100, 11232, 11448, 11628, 11700, 11704, 11856, 12144, 12240, 12312,
  12320, 12348, 12432, 12636, 12640, 12672, 12880, 13520, 13552, 13572, 13728, 13776, 13944,
  14000, 14080, 14400, 14560, 14592, 14700, 14904, 14976, 15200, 15288, 15312, 15444, 15680,
  15708, 15876, 15960, 16020, 16200, 16320].toFinset

def namedDivisorExclusions : Finset ℕ := [
  120, 420, 480, 612, 756, 760, 840, 900, 960, 1040, 1200, 1232, 1260, 1440, 1800, 2080, 2200,
  2400, 2700, 2880, 2940, 3080, 3444, 3528, 3600, 3780, 4160, 4212, 4400, 4480, 4500, 4512,
  4760, 5104, 5200, 5292, 5724, 6000, 6160, 6440, 7000, 7040, 7140, 7280, 7452, 7644, 7812,
  14280, 15624, 15912].toFinset

def ExcludedByDivisorTest (m : ℕ) : Prop :=
  Odd m ∨ m.primeFactors.card ≤ 2 ∨
    (∃ p ∈ m.primeFactors, failedSylowTest m p (m.primeFactorsList.count p)) ∨
    (∃ a ∈ cumulativeTwelveSimpleDivisorOrders, m ∣ a) ∨
    (∃ p ∈ m.primeFactors, m.primeFactorsList.count p = 2 ∧
      ∀ r ∈ socleFactoredDivisors (m / p ^ 2), 1 < r → r ≡ 1 [MOD p] →
        (m / p ^ 2 / r).Coprime ((p ^ 2 - 1) * (p ^ 2 - p))) ∨
    m ∈ namedDivisorExclusions ∨ m ∈ ({1344, 2688, 5376, 10752, 16128} : Finset ℕ)

noncomputable instance divisorTestDecidable (m : ℕ) : Decidable (ExcludedByDivisorTest m) := by
  unfold ExcludedByDivisorTest
  infer_instance

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem namedDivisorExclusions_false (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (hns : ¬ Group.IsSolvable H) (hm : Nat.card H ∈ namedDivisorExclusions) : False := by
  have h : ∀ s ∈ namedDivisorExclusions, extraExcluded s := by decide +kernel
  exact extraExcluded_false H hns (h _ hm)

theorem excludedByDivisorTest_false (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (hns : ¬ Group.IsSolvable H) (h : ExcludedByDivisorTest (Nat.card H)) : False := by
  rcases h with ho | hf | ⟨p, hp, ht⟩ | ⟨a, ha, hd⟩ | ⟨p, hp, he, hf⟩ | hc | hm
  · exact false_of_no_nonsolvable (gWith_nonsolvable_eq_zero_of_odd_order ho).le H rfl hns
  · exact ((sylowNecessary_of_simple H hns).1.not_ge hf)
  · obtain ⟨r, hr, h⟩ := (sylowNecessary_of_simple H hns).2.2 p hp
    exact ht r (by simpa only [socleFactoredDivisors_eq, Nat.primeFactorsList_count_eq] using hr)
      (by simpa only [Nat.primeFactorsList_count_eq] using h)
  · exact (sylowNecessary_of_simple H hns).2.1 a ha hd
  · rw [Nat.primeFactorsList_count_eq] at he
    obtain ⟨r, hr, hgt, hmod, hn⟩ := exists_square_sylow_nontrivial_action H hns hp he
    exact hn (hf r (socleFactoredDivisors_eq _ ▸ hr) hgt hmod)
  · exact namedDivisorExclusions_false H hns hc
  · simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h | h | h
    · rcases Erdos1160.SeedFourteen.simple_odd_twenty_one_exponent (u := 6) H h hns
        with h | h <;> contradiction
    · rcases Erdos1160.SeedFourteen.simple_odd_twenty_one_exponent (u := 7) H h hns
        with h | h <;> contradiction
    · rcases Erdos1160.SeedFourteen.simple_odd_twenty_one_exponent (u := 8) H h hns
        with h | h <;> contradiction
    · rcases Erdos1160.SeedFourteen.simple_odd_twenty_one_exponent (u := 9) H h hns
        with h | h <;> contradiction
    · exact not_isSimpleGroup_of_order16128 H h inferInstance

theorem false_of_empty_count {n : ℕ} (P : FiniteGrp.{0} → Prop) (h : gWith P n ≤ 0)
    (G : FiniteGrp.{0}) (hg : Nat.card G = n) (hP : P G) : False := by
  have hm : cls G ∈ classesWith P n := ⟨G, ⟨hg, hP⟩, rfl⟩
  exact (not_lt_of_ge h) ((Set.ncard_pos (classesWith_finite P n)).mpr ⟨_, hm⟩)

end Erdos1160.SeedFifteen
