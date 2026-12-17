module

public import Erdos1160.PrimeCubeAutOrder
public import Erdos1160.PrimeCubeLinearRank

/-!
# Ranks of binary automorphism subgroups at prime-cube order
-/

@[expose] public section

namespace Erdos1160

local instance primeCubeAutRankPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime]

local instance primeCubeAutRankFiniteMulAut : Finite (MulAut H) :=
  Finite.of_injective (fun f : MulAut H => (f : H → H)) DFunLike.coe_injective

private theorem rank_subgroup_sylow_two_mulAut_prime_cube_le_of_gl_three
    (hp2 : p ≠ 2) (hH : Nat.card H = p ^ 3) (S : Sylow 2 (MulAut H)) (L : Subgroup S)
    {d : ℕ} (hGL : ∀ T : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)),
      IsPGroup 2 T → Group.rank T ≤ d) :
    Group.rank L ≤ d := by
  obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding_of_card_prime_pow hp2 hH S
  let j := T.toSubgroup.subtype.comp f
  let D := L.map j
  let e : L ≃* D := L.equivMapOfInjective j (T.toSubgroup.subtype_injective.comp hf)
  have hD : IsPGroup 2 D := (S.isPGroup'.to_subgroup L).map j
  exact (Group.rank_congr e).trans_le (hGL D hD)

/-- Every subgroup of an automorphism Sylow two-subgroup at odd prime-cube
order has rank at most four. -/
theorem rank_subgroup_sylow_two_mulAut_odd_prime_cube_le_four (hp2 : p ≠ 2)
    (hH : Nat.card H = p ^ 3) (S : Sylow 2 (MulAut H)) (L : Subgroup S) : Group.rank L ≤ 4 :=
  rank_subgroup_sylow_two_mulAut_prime_cube_le_of_gl_three hp2 hH S L
    (rank_two_pgroup_gl_three_le_four hp2)

/-- The binary automorphism subgroup rank bound for primes at least five. -/
theorem rank_subgroup_sylow_two_mulAut_prime_cube_le_four (hp5 : 5 ≤ p) (hH : Nat.card H = p ^ 3)
    (S : Sylow 2 (MulAut H)) (L : Subgroup S) : Group.rank L ≤ 4 :=
  rank_subgroup_sylow_two_mulAut_odd_prime_cube_le_four (by omega) hH S L

/-- When the characteristic is congruent to three modulo four, three
generators suffice for each subgroup of an automorphism Sylow two-subgroup. -/
theorem rank_subgroup_sylow_two_mulAut_prime_cube_le_three_of_three_mod_four
    (hp4 : p % 4 = 3) (hH : Nat.card H = p ^ 3)
    (S : Sylow 2 (MulAut H)) (L : Subgroup S) : Group.rank L ≤ 3 :=
  rank_subgroup_sylow_two_mulAut_prime_cube_le_of_gl_three (by omega) hH S L
    (rank_two_pgroup_gl_three_le_three_of_three_mod_four hp4)

/-- Every 2-subgroup acting on a group of prime-cube order has rank at most four. -/
theorem rank_two_pgroup_mulAut_prime_cube_le_four (hp5 : 5 ≤ p) (hH : Nat.card H = p ^ 3)
    (T : Subgroup (MulAut H)) (hT : IsPGroup 2 T) : Group.rank T ≤ 4 := by
  obtain ⟨S, hS⟩ := hT.exists_le_sylow
  let L := T.subgroupOf S.toSubgroup
  let e : L ≃* T := Subgroup.subgroupOfEquivOfLe hS
  exact (Group.rank_congr e).symm.trans_le
    (rank_subgroup_sylow_two_mulAut_prime_cube_le_four hp5 hH S L)

end Erdos1160

/-- info: 'Erdos1160.rank_subgroup_sylow_two_mulAut_prime_cube_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_sylow_two_mulAut_prime_cube_le_four

/-- info: 'Erdos1160.rank_subgroup_sylow_two_mulAut_prime_cube_le_three_of_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_sylow_two_mulAut_prime_cube_le_three_of_three_mod_four

/-- info: 'Erdos1160.rank_two_pgroup_mulAut_prime_cube_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_pgroup_mulAut_prime_cube_le_four

/-- info: 'Erdos1160.rank_subgroup_sylow_two_mulAut_odd_prime_cube_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_sylow_two_mulAut_odd_prime_cube_le_four
