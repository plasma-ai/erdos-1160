module

public import Erdos1160.PrimeCubeBinaryValuation
public import Erdos1160.PrimePowerAutLinearEmbedding

/-!
# Binary automorphism order at odd prime-cube order
-/

@[expose] public section

namespace Erdos1160

local instance primeCubeAutOrderPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The order of a Sylow two-subgroup of automorphisms of a group of order
`p ^ 3` is at most `2 * p ^ 3` for every odd prime. -/
theorem card_sylow_two_mulAut_odd_prime_cube_le {H : Type*} [Group H] [Finite H]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hH : Nat.card H = p ^ 3)
    (S : Sylow 2 (MulAut H)) : Nat.card S ≤ 2 * p ^ 3 := by
  obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding_of_card_prime_pow hp2 hH S
  exact (Nat.card_le_card_of_injective f hf).trans (card_sylow_two_gl_three_le hp2 T)

/-- The binary automorphism order bound for primes at least five. -/
theorem card_sylow_two_mulAut_prime_cube_le {H : Type*} [Group H] [Finite H]
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hH : Nat.card H = p ^ 3)
    (S : Sylow 2 (MulAut H)) : Nat.card S ≤ 2 * p ^ 3 :=
  card_sylow_two_mulAut_odd_prime_cube_le (by omega) hH S

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_mulAut_prime_cube_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_prime_cube_le

/-- info: 'Erdos1160.card_sylow_two_mulAut_odd_prime_cube_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_odd_prime_cube_le
