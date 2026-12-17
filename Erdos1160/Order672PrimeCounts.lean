module

public import Erdos1160.NormalPrime

import all Erdos1160.Order336ExtensionCount
import Erdos1160.OrderNinetySixComparison
import Erdos1160.OrderThreeHundredThirtySix
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.OrderTwoHundredTwentyFour

/-!
# Groups of order 672 with a prime-order normal subgroup
-/

@[expose] public section

namespace Erdos1160

/-- A normal subgroup of order two at order 672 contributes at most
462,176,256 classes. -/
theorem gWith_order672_normal_two_le : gWith (HasNormalPrime 2) 672 ≤ 462176256 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := normal_prime_le_of_fixed_quotient_bound 2 336 1024 fun Q hQ => by
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 2)) ≤ 1 := by
      have ha := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 2))
      rw [cyclicPrime_aut_card, show (2 : ℕ) - 1 = 1 by decide, one_pow] at ha
      exact ha
    have hext := prime_kernel_extensions_le_of_sylow_restriction 2 21 4 1 Q hQ (by decide) hAction
    rw [hQ] at hext
    exact hext
  exact h.trans (Nat.mul_le_mul_left 1024 g_three_hundred_thirty_six_le)

private theorem card_actions_on_three_at_two_hundred_twenty_four_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 224) : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 32 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let M := MulAut (CyclicPrime 3)
  have hM : Nat.card M = 2 := cyclicPrime_aut_card 3
  let : IsCyclic M := isCyclic_of_prime_card hM
  let : CommGroup M := IsCyclic.commGroup
  let P : Sylow 2 Q := default
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 7) hQ (by decide)
  have hcop : P.index.Coprime (Nat.card M) := by rw [hidx, hM]; decide
  let : Finite M := Finite.of_injective
    (fun e : M => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (P →* M) := Finite.of_injective
    (fun f : P →* M => (f : P → M)) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective _ (coprime_restriction_injective _ hcop)).trans
    ((card_actions_on_prime_le 3 P).trans_eq hP)

/-- A normal subgroup of order three at order 672 contributes at most
103,360 classes. -/
theorem gWith_order672_normal_three_le : gWith (HasNormalPrime 3) 672 ≤ 103360 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (normal_prime_classes_le_of_actions_le 3 224 32 (by decide)
    card_actions_on_three_at_two_hundred_twenty_four_le).trans
      (Nat.mul_le_mul_left 32 g_two_hundred_twenty_four_le)

/-- A normal subgroup of order seven at order 672 contributes at most
51,744 classes. -/
theorem gWith_order672_normal_seven_le : gWith (HasNormalPrime 7) 672 ≤ 51744 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact (normal_prime_classes_le 7 96 (by decide)).trans
    (Nat.mul_le_mul_left 96 g_ninety_six_le_five_hundred_thirty_nine)

end Erdos1160

/-- info: 'Erdos1160.gWith_order672_normal_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order672_normal_two_le

/-- info: 'Erdos1160.gWith_order672_normal_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order672_normal_three_le

/-- info: 'Erdos1160.gWith_order672_normal_seven_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order672_normal_seven_le
