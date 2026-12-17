module

public import Erdos1160.Order15960Simple
public import Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.Order15960Simple
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedThirteenPrimeSocleCost
import all Erdos1160.SeedThirteenNormalizerIncidenceRows
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.TwiceSixtyPrimeSylowCover

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem simple_factors_of_order15960 (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hns : ¬ Group.IsSolvable H) (hd : Nat.card H ∣ 15960) :
    Nat.card H ∈ ({60, 168} : Finset ℕ) := by
  let : IsSimpleGroup H := hi
  have hdiv : ∀ m ∈ socleFactoredDivisors 15960, m ∈ ({60, 168} : Finset ℕ) ∨
      m = 2280 ∨ m = 7980 ∨ m = 15960 ∨ excludedSocleOrder m := by decide +kernel
  rcases hdiv _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h | h
  · exact h
  · rcases order2280_normal_five_or_nineteen H h with hk | hk
    · exact (false_of_proper_normal_size hk (by decide) (by rw [h]; decide)).elim
    · exact (false_of_proper_normal_size hk (by decide) (by rw [h]; decide)).elim
  · have ht : incidenceCertificate 7980 3 5 2660 1596 := by decide +kernel
    exact (false_of_prime_sylow_incidence_test 5 (by decide : 2 < 7980)
      (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
      (by decide : 7980 = 3 * 2660) (by decide : 7980 = 5 * 1596) (by decide) (by decide)
      (by decide) (by simpa only [incidenceCertificate, socleFactoredDivisors_eq] using ht) H h hns).elim
  · exact (false_of_order15960_simple H h hns).elim
  · exact (excludedSocleOrder_false H hns h).elim

/-- A nonsolvable group of order 15960 has radical-free quotient of order 60, 120, or 168. -/
theorem order15960_radical_quotient_mem (G : FiniteGrp.{0}) (hG : Nat.card G = 15960)
    (hns : ¬ Group.IsSolvable G) :
    Nat.card (G ⧸ solvableRadical G) ∈ ({60, 120, 168} : Finset ℕ) := by
  have hsub : ({60, 168} : Finset ℕ) ⊆ simpleSocleOrders := by decide +kernel
  have hpair : ∀ a ∈ ({60, 168} : Finset ℕ), ∀ b ∈ ({60, 168} : Finset ℕ), ¬ a * b ∣ 15960 := by
    decide +kernel
  obtain ⟨s, hs, hd, ha⟩ := exists_single_simple_radical_quotient_bounds
    (A := simpleAutMultiple) simple_factors_of_order15960
    (fun H hi h => @simpleAutMultiple_dvd_bound H hi (hsub h)) hpair G hG hns
  have hq : Nat.card (G ⧸ solvableRadical G) ∣ 15960 := hG ▸ (solvableRadical G).card_quotient_dvd_card
  have ht : ∀ s ∈ ({60, 168} : Finset ℕ), ∀ d ∈ socleFactoredDivisors (Nat.gcd 15960 (simpleAutMultiple s)),
      s ∣ d → d ∈ ({60, 120, 168} : Finset ℕ) := by decide +kernel
  exact ht _ hs _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨Nat.dvd_gcd hq ha, (Nat.gcd_pos_of_pos_left _ (by decide : 0 < 15960)).ne'⟩) hd

/-- The three radical-free quotients give the full nonsolvable upper bound at order 15960. -/
theorem nonsolvable_order15960_le : gWith (fun G => ¬ Group.IsSolvable G) 15960 ≤ 953942400 := by
  have hD : ({60, 120, 168} : Finset ℕ) ⊆ primeSocleTerminals := by decide +kernel
  apply (nonsolvable_le_sum_of_radical_quotient_cost (fuel := 9) (by decide : 0 < 15960)
    ({60, 120, 168} : Finset ℕ) primeSocleTerminalCap order15960_radical_quotient_mem
    (fun d hd => terminal_le (hD hd)) (by decide +kernel)).trans_eq
  decide +kernel

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order15960_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order15960_le
