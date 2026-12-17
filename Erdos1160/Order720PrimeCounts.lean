module

public import Erdos1160.NormalPrime

import all Erdos1160.Order336ExtensionCount
import Erdos1160.OrderOneHundredFortyFour
import Erdos1160.OrderThreeHundredSixty
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.OrderTwoHundredForty

/-!
# Prime normal kernels at order 720
-/

@[expose] public section

namespace Erdos1160

/-- A normal subgroup of order two at order 720 contributes at most
356,754,560 classes. -/
theorem gWith_order720_normal_two_le : gWith (HasNormalPrime 2) 720 ≤ 356754560 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := normal_prime_le_of_fixed_quotient_bound 2 360 64 fun Q hQ => by
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 2)) ≤ 1 := by
      have ha := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 2))
      rw [cyclicPrime_aut_card, show (2 : ℕ) - 1 = 1 by decide, one_pow] at ha
      exact ha
    have hext := prime_kernel_extensions_le_of_sylow_restriction 2 45 3 1 Q hQ (by decide) hAction
    rw [hQ] at hext
    exact hext
  exact h.trans (Nat.mul_le_mul_left 64 g_three_hundred_sixty_le)

private theorem card_actions_on_three_at_two_hundred_forty_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 240) : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let M := MulAut (CyclicPrime 3)
  have hM : Nat.card M = 2 := cyclicPrime_aut_card 3
  let : IsCyclic M := isCyclic_of_prime_card hM
  let : CommGroup M := IsCyclic.commGroup
  let P : Sylow 2 Q := default
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 15)
    hQ (by decide)
  have hcop : P.index.Coprime (Nat.card M) := by rw [hidx, hM]; decide
  let : Finite M := Finite.of_injective
    (fun e : M => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (P →* M) := Finite.of_injective
    (fun f : P →* M => (f : P → M)) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective _ (coprime_restriction_injective _ hcop)).trans
    ((card_actions_on_prime_le 3 P).trans_eq hP)

/-- A normal subgroup of order three at order 720 contributes at most
439,536 classes. -/
theorem gWith_order720_normal_three_le : gWith (HasNormalPrime 3) 720 ≤ 439536 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := normal_prime_le_of_fixed_quotient_bound 3 240 48 fun Q hQ => by
    have hAction := card_actions_on_three_at_two_hundred_forty_le Q hQ
    have hext := prime_kernel_extensions_le_of_sylow_restriction 3 80 1 16 Q hQ
      (by decide) hAction
    rw [hQ] at hext
    exact hext
  exact h.trans (Nat.mul_le_mul_left 48 g_two_hundred_forty_le_9157)

/-- A normal subgroup of order five at order 720 contributes at most
2,490,048 classes. -/
theorem gWith_order720_normal_five_le : gWith (HasNormalPrime 5) 720 ≤ 2490048 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (normal_prime_classes_le 5 144 (by decide)).trans
    (Nat.mul_le_mul_left 144 g_one_hundred_forty_four_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_order720_normal_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order720_normal_two_le

/-- info: 'Erdos1160.gWith_order720_normal_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order720_normal_three_le

/-- info: 'Erdos1160.gWith_order720_normal_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order720_normal_five_le
