module

public import Erdos1160.Order5760SimpleCount
public import Erdos1160.PrimeSuccessorGeneratorGrowth
public import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.Order11520NonsolvableCount
import all Erdos1160.Order5760PairedFiveObstruction
import all Erdos1160.PrimeSylowNormalizerIncidence

/-! # Automorphism bounds at order 5760 -/

@[expose] public section

open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192 in
theorem card_mulAut_order5760_le_of_four_fives (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hg : Nat.card G = 5760) (hns : ¬ Group.IsSolvable G) :
    Nat.card (MulAut G) ≤ 384 ^ 4 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have h := actual_incidence_conditions 3 (by decide : 2 < 5760) hg
    (by decide : 5760 = 5 * 1152) (by decide) hns P
  have ht : ∀ r ∈ socleFactoredDivisors 1152, primeSylowIncidenceConditions 3 5760 5 r →
      r = 36 ∨ r = 96 ∨ r = 576 := by decide +kernel
  have h96 : Nat.card (Sylow 5 G) = 96 := by
    rcases ht _ (socleFactoredDivisors_eq _ ▸ h.2.2.1) h.2.2.2 with h | h | h
    · exact (false_of_simple_order5760_thirty_six_fives hg h).elim
    · exact h
    · exact (false_of_simple_order5760_five_hundred_seventy_six_fives hg h).elim
  have hP (Q : Sylow 5 G) : Nat.card Q = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 1152) hg (by decide)).1
  have hcard := card_prime_order_elements_le_sylow_mul hP
  rw [h96] at hcard
  exact aut_le_of_successor_generator_choices (p := 5) (k := 3) Nat.prime_five (by decide)
    (by decide) hg (by rw [← socleFactoredDivisors_eq]; decide +kernel) hcard

end Erdos1160.SeedFifteen
