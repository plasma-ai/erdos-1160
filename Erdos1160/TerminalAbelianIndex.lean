module

public import Erdos1160.AbelianSubgroupBinaryImbalance
public import Erdos1160.SolvableOddCoreQuotient

/-! # Abelian subgroup indices in a terminal Sylow core quotient -/

public section

namespace Erdos1160

/-- A large binary valuation in the actual Sylow core quotient forces every abelian
binary subgroup to have large index in a Sylow subgroup of that quotient. -/
theorem lt_abelian_index_exponent_sylowCore_quotient {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {u e q t : ℕ} (hD : Nat.card (G ⧸ P.normalCore) = 2^u*q)
    (hq : Odd q) (hqt : q ≤ 2^(t+1)) (hu : 8*(t+1) < u)
    (A : Subgroup (G ⧸ P.normalCore)) [IsMulCommutative A]
    (hA : Nat.card A * 2^e = 2^u) : 3*(t+1) < e := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he := binary_exponent_le_of_abelian_subgroup hD hq
    (fun N _ hN => normal_pgroup_eq_bot_sylowCore_quotient P N hN) A hA
  have htwo : 2^u ≤ 2^(2*e+2*(t+1)) := by
    rw [pow_add, Nat.mul_comm 2 (t+1), pow_mul 2 (t+1) 2]
    exact he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqt 2))
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp htwo
  omega

end Erdos1160

/-- info: 'Erdos1160.lt_abelian_index_exponent_sylowCore_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.lt_abelian_index_exponent_sylowCore_quotient
