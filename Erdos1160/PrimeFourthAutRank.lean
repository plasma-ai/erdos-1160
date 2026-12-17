module

public import Erdos1160.PrimeFourthLinearRank
public import Erdos1160.PrimePowerAutLinearEmbedding

/-!
# Binary automorphism subgroups at fourth-power order
-/

@[expose] public section

namespace Erdos1160

variable {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime]

local instance primeFourthAutRankPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance primeFourthAutRankFiniteMulAut : Finite (MulAut H) :=
  Finite.of_injective (fun f : MulAut H => (f : H → H)) DFunLike.coe_injective

/-- The binary automorphism Sylow order at fourth-power order is at most
eight times the fourth power of the size of the base field units. -/
theorem card_sylow_two_mulAut_prime_fourth_le (hp5 : 5 ≤ p)
    (hH : Nat.card H = p ^ 4) (S : Sylow 2 (MulAut H)) :
    Nat.card S ≤ 8 * (p - 1) ^ 4 := by
  obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding_of_card_prime_pow (by omega : p ≠ 2) hH S
  exact (Nat.card_le_card_of_injective f hf).trans (card_sylow_two_gl_four_le hp5 T)

private theorem rank_subgroup_sylow_two_mulAut_prime_fourth_le_of_gl_four
    (hp2 : p ≠ 2) (hH : Nat.card H = p ^ 4) (S : Sylow 2 (MulAut H)) (L : Subgroup S)
    {d : ℕ} (hGL : ∀ T : Subgroup (Matrix.GeneralLinearGroup (Fin 4) (ZMod p)),
      IsPGroup 2 T → Group.rank T ≤ d) :
    Group.rank L ≤ d := by
  obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding_of_card_prime_pow hp2 hH S
  let j := T.toSubgroup.subtype.comp f
  let D := L.map j
  let e : L ≃* D := L.equivMapOfInjective j (T.toSubgroup.subtype_injective.comp hf)
  have hD : IsPGroup 2 D := (S.isPGroup'.to_subgroup L).map j
  exact (Group.rank_congr e).trans_le (hGL D hD)

/-- Every binary automorphism subgroup of a group of order `p^4`
has rank at most six when `p` is odd. -/
theorem rank_subgroup_sylow_two_mulAut_odd_prime_fourth_le_six (hp2 : p ≠ 2)
    (hH : Nat.card H = p ^ 4) (S : Sylow 2 (MulAut H)) (L : Subgroup S) :
    Group.rank L ≤ 6 :=
  rank_subgroup_sylow_two_mulAut_prime_fourth_le_of_gl_four hp2 hH S L
    (rank_two_pgroup_gl_four_le_six hp2)

/-- If the odd prime is three modulo four, the same subgroups have rank
at most four. -/
theorem rank_subgroup_sylow_two_mulAut_prime_fourth_le_four_of_three_mod_four
    (hp4 : p % 4 = 3) (hH : Nat.card H = p ^ 4) (S : Sylow 2 (MulAut H)) (L : Subgroup S) :
    Group.rank L ≤ 4 :=
  rank_subgroup_sylow_two_mulAut_prime_fourth_le_of_gl_four (by omega) hH S L
    (rank_two_pgroup_gl_four_le_four_of_three_mod_four hp4)

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_mulAut_prime_fourth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_prime_fourth_le

/-- info: 'Erdos1160.rank_subgroup_sylow_two_mulAut_odd_prime_fourth_le_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_sylow_two_mulAut_odd_prime_fourth_le_six

/-- info: 'Erdos1160.rank_subgroup_sylow_two_mulAut_prime_fourth_le_four_of_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_sylow_two_mulAut_prime_fourth_le_four_of_three_mod_four
