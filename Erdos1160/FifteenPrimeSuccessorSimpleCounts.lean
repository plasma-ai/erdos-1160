module

public import Erdos1160.SeedFourteenPrimeSuccessorCaps
import all Erdos1160.SeedFourteenPrimeSuccessorExclusions
import Mathlib.Data.Nat.Choose.Factorization
import Erdos1160.IndexFiveMarkedSimpleCounts

import Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Equiv

namespace Erdos1160.SeedFifteen

open SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem gWith_order23112_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 23112 = 0 :=
  prime_successor_zero_of_certificate (p := 107) (a := 216) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [Nat.factorization_factorial (p := 107) (n := 108) (b := 2) (by decide) (by decide)]; decide +kernel) (by decide +kernel) (by decide)

theorem gWith_order24360_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 24360 = 0 :=
  prime_successor_zero_of_certificate (p := 29) (a := 840) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [Nat.factorization_factorial (p := 29) (n := 30) (b := 2) (by decide) (by decide)]; decide +kernel) (by decide +kernel) (by decide)

theorem gWith_order25308_simple_le :
    gWith (fun G => IsSimpleGroup G) 25308 ≤ 1589659519990672490875903 := by
  apply (simple_le_involutions_of_full_even_normalizer (n := 25308) (p := 37) (a := 684) (h := 666)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [Nat.factorization_factorial (p := 37) (n := 38) (b := 2) (by decide) (by decide)]; decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by rw [← SeedThirteen.socleFactoredDivisors_eq]; decide +kernel)).trans
  have h := card_prime_order_permutations_le_type_sum (d := 38) Nat.prime_two
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  exact h.trans (by decide +kernel)

theorem gWith_order29760_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 29760 = 0 :=
  prime_successor_zero_of_certificate (p := 31) (a := 960) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [Nat.factorization_factorial (p := 31) (n := 32) (b := 2) (by decide) (by decide)]; decide +kernel) (by decide +kernel) (by decide)

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.gWith_order24360_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order24360_simple_eq_zero

/-- info: 'Erdos1160.SeedFifteen.gWith_order25308_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order25308_simple_le

/-- info: 'Erdos1160.SeedFifteen.gWith_order29760_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order29760_simple_eq_zero

/-- info: 'Erdos1160.SeedFifteen.gWith_order23112_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order23112_simple_eq_zero
