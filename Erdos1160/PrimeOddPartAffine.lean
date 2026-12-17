module

public import Erdos1160.PrimeDifferenceAction
public import Erdos1160.PrimeDoubleTransitive

@[expose] public section

namespace Erdos1160

open MulAction

/-- Every faithful transitive action of odd prime degree and two-power
stabilizer has a normal Sylow subgroup of the degree prime. -/
theorem prime_sylow_normal_of_prime_degree
    {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [IsPretransitive G X] {p a : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p) (hX : Nat.card X = p)
    (x : X) (P : Sylow p G) : (P : Subgroup G).Normal := by
  by_cases h : IsMultiplyPretransitive G X 2
  · let : IsMultiplyPretransitive G X 2 := h
    exact prime_sylow_normal_of_double_transitive hp2 hG hX x P
  · exact prime_sylow_normal_of_not_two_pretransitive hp2 hG hX h x P

private theorem prime_core_quotient_and_solvable
    {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime] [Fact (Nat.Prime 2)]
    (P : Sylow 2 G) (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p) :
    (∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ∧ 2 ^ b ∣ p - 1) ∧
      Group.IsSolvable G := by
  have hp : p.Prime := Fact.out
  have hodd := (hp.odd_of_ne_two hp2).not_two_dvd_nat
  let H := (P : Subgroup G)
  let X := G ⧸ H
  let Q := G ⧸ H.normalCore
  let : MulAction Q X := MulAction.compHom X (coreQuotientAction H)
  let : FaithfulSMul Q X := ⟨fun h => coreQuotientAction_injective H (Equiv.ext h)⟩
  let : IsPretransitive Q X := ⟨fun x y => by
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨QuotientGroup.mk' H.normalCore g, hg⟩⟩
  have hindex := (sylow_card_index_of_card_eq_prime_pow_mul P hG hodd).2
  have hX : Nat.card X = p := H.index_eq_card.symm.trans hindex
  obtain ⟨b, hb, hQ, _⟩ := exists_card_sylow_core_quotient P hG hodd
  let x : X := QuotientGroup.mk (1 : G)
  let N : Sylow p Q := default
  let : (N : Subgroup Q).Normal :=
    prime_sylow_normal_of_prime_degree hp2 hQ hX x N
  let : Group.IsSolvable Q := isSolvable_of_normal_sylow_of_index_eq_prime_pow N
    (sylow_card_index_of_card_eq_two_pow_mul_prime N hp2 hQ).2
  obtain ⟨_, _, _, _, hqd⟩ := normal_cyclic_complement_and_order_of_solvable_prime_degree
    (G := Q) x hp hX
  rw [hQ, mul_comm (2 ^ b) p, Nat.mul_dvd_mul_iff_left hp.pos] at hqd
  exact ⟨⟨b, hb, hQ, hqd⟩, (isSolvable_iff_sylow_core_quotient P).mpr inferInstance⟩

/-- With prime odd part, the Sylow-two core quotient has two-part dividing
`p - 1`. -/
theorem prime_sylow_two_core_quotient
    {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime] [Fact (Nat.Prime 2)]
    (P : Sylow 2 G) (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p) :
    ∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ∧ 2 ^ b ∣ p - 1 :=
  (prime_core_quotient_and_solvable P hp2 hG).1

/-- A finite group of order `2^a * p` with `p` an odd prime is solvable. -/
theorem isSolvable_of_card_two_pow_mul_prime
    {G : Type*} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hG : Nat.card G = 2 ^ a * p) : Group.IsSolvable G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  exact (prime_core_quotient_and_solvable P hp2 hG).2

/-- info: 'Erdos1160.prime_sylow_normal_of_prime_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_sylow_normal_of_prime_degree

/-- info: 'Erdos1160.prime_sylow_two_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_sylow_two_core_quotient

/-- info: 'Erdos1160.isSolvable_of_card_two_pow_mul_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isSolvable_of_card_two_pow_mul_prime

end Erdos1160
