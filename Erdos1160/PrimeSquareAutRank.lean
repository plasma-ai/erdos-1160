module

public import Erdos1160.PrimeSquareAutRankReduction
public import Erdos1160.PrimeSquareBinaryValuation
public import Erdos1160.PrimeSquareNonsplitTorus
public import Erdos1160.SplitTorusRank

/-!
# Generator and order bounds for binary actions on odd prime-square groups
-/

@[expose] public section

namespace Erdos1160

variable {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime]

local instance primeSquareAutGeneratorPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance primeSquareAutGeneratorFiniteMulAut : Finite (MulAut H) :=
  Finite.of_injective (fun f : MulAut H => (f : H → H)) DFunLike.coe_injective

private theorem exists_generating_tuple_of_rank_le {G : Type*} [Group G] [Finite G]
    {d : ℕ} (hd : Group.rank G ≤ d) :
    ∃ q : Fin d → G, Subgroup.closure (Set.range q) = ⊤ := by
  classical
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec G
  have hcard : Nat.card s = Group.rank G := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hs
  let i : s ↪ Fin d := (Finite.equivFin s).toEmbedding.trans (Fin.castLEEmb (hcard ▸ hd))
  let q : Fin d → G := Function.extend i Subtype.val fun _ => 1
  refine ⟨q, top_unique ?_⟩
  rw [← hgen]
  apply Subgroup.closure_mono
  intro x hx
  exact ⟨i ⟨x, hx⟩, i.injective.extend_apply Subtype.val (fun _ => 1) ⟨x, hx⟩⟩

/-- Every 2-subgroup acting on an odd prime-square group has rank at most three. -/
theorem rank_two_pgroup_mulAut_prime_square_le_three (hp2 : p ≠ 2) (hH : Nat.card H = p ^ 2)
    (T : Subgroup (MulAut H)) (hT : IsPGroup 2 T) : Group.rank T ≤ 3 := by
  refine rank_two_pgroup_mulAut_prime_square_le_of_gl_two hp2 hH (by decide) ?_ T hT
  intro D hD
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · exact rank_two_pgroup_gl_two_le_three_of_one_mod_four hp4 D hD
  · exact (rank_two_pgroup_gl_two_le_two_of_three_mod_four hp4 D hD).trans (by decide)

/-- For a prime congruent to three modulo four, two generators suffice
for every 2-subgroup acting on a group of prime-square order. -/
theorem rank_two_pgroup_mulAut_prime_square_le_two_of_three_mod_four (hp4 : p % 4 = 3)
    (hH : Nat.card H = p ^ 2) (T : Subgroup (MulAut H)) (hT : IsPGroup 2 T) :
    Group.rank T ≤ 2 :=
  rank_two_pgroup_mulAut_prime_square_le_of_gl_two (by omega) hH (by decide)
    (rank_two_pgroup_gl_two_le_two_of_three_mod_four hp4) T hT

/-- A binary automorphism subgroup at odd prime-square order has a
generating triple, with identities allowed. -/
theorem exists_generating_triple_of_two_pgroup_mulAut_prime_square (hp2 : p ≠ 2)
    (hH : Nat.card H = p ^ 2) (T : Subgroup (MulAut H)) (hT : IsPGroup 2 T) :
    ∃ q : Fin 3 → T, Subgroup.closure (Set.range q) = ⊤ :=
  exists_generating_tuple_of_rank_le (rank_two_pgroup_mulAut_prime_square_le_three hp2 hH T hT)

/-- For a prime congruent to three modulo four, a binary automorphism
subgroup at prime-square order has a generating pair. -/
theorem exists_generating_pair_of_two_pgroup_mulAut_prime_square_of_three_mod_four
    (hp4 : p % 4 = 3) (hH : Nat.card H = p ^ 2)
    (T : Subgroup (MulAut H)) (hT : IsPGroup 2 T) :
    ∃ q : Fin 2 → T, Subgroup.closure (Set.range q) = ⊤ :=
  exists_generating_tuple_of_rank_le
    (rank_two_pgroup_mulAut_prime_square_le_two_of_three_mod_four hp4 hH T hT)

/-- Subgroups of a fixed Sylow two-subgroup at odd prime-square order
have rank at most three. -/
theorem rank_subgroup_sylow_two_mulAut_prime_square_le_three (hp2 : p ≠ 2)
    (hH : Nat.card H = p ^ 2) (S : Sylow 2 (MulAut H)) (T : Subgroup S) :
    Group.rank T ≤ 3 := by
  let i := S.toSubgroup.subtype
  let D := T.map i
  let e : T ≃* D := T.equivMapOfInjective i S.toSubgroup.subtype_injective
  have hD : IsPGroup 2 D := (S.isPGroup'.to_subgroup T).map i
  exact (Group.rank_congr e).trans_le (rank_two_pgroup_mulAut_prime_square_le_three hp2 hH D hD)

/-- The subgroups of a fixed Sylow two-subgroup at odd prime-square order
are covered by the closures of its ordered triples. -/
theorem exists_generating_triple_subgroup_sylow_two_mulAut_prime_square (hp2 : p ≠ 2)
    (hH : Nat.card H = p ^ 2) (S : Sylow 2 (MulAut H)) (T : Subgroup S) :
    ∃ q : Fin 3 → S, Subgroup.closure (Set.range q) = T := by
  obtain ⟨q, hq⟩ := exists_generating_tuple_of_rank_le
    (rank_subgroup_sylow_two_mulAut_prime_square_le_three hp2 hH S T)
  refine ⟨T.subtype ∘ q, ?_⟩
  rw [Set.range_comp, ← MonoidHom.map_closure, hq, Subgroup.map_top, Subgroup.range_subtype]

/-- The split-torus case bounds the binary automorphism order by
twice the square of the order of the base field's units. -/
theorem card_sylow_two_mulAut_prime_square_le_of_mod_four_eq_one (hp4 : p % 4 = 1)
    (hH : Nat.card H = p ^ 2) (S : Sylow 2 (MulAut H)) :
    Nat.card S ≤ 2 * (p - 1) ^ 2 := by
  let T : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := Classical.choice inferInstance
  exact (Nat.le_of_dvd Nat.card_pos (card_sylow_two_mulAut_prime_square_dvd_card_gl_two hH S T)).trans
    (card_sylow_two_gl_two_le_of_mod_four_eq_one hp4 T)

/-- The nonsplit-torus case bounds the binary automorphism order by
four times one more than the characteristic. -/
theorem card_sylow_two_mulAut_prime_square_le_of_mod_four_eq_three (hp4 : p % 4 = 3)
    (hH : Nat.card H = p ^ 2) (S : Sylow 2 (MulAut H)) :
    Nat.card S ≤ 4 * (p + 1) := by
  let T : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := Classical.choice inferInstance
  exact (Nat.le_of_dvd Nat.card_pos (card_sylow_two_mulAut_prime_square_dvd_card_gl_two hH S T)).trans
    (card_sylow_two_gl_two_le_of_mod_four_eq_three hp4 T)

end Erdos1160

/-- info: 'Erdos1160.rank_two_pgroup_mulAut_prime_square_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_pgroup_mulAut_prime_square_le_three

/-- info: 'Erdos1160.rank_two_pgroup_mulAut_prime_square_le_two_of_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_pgroup_mulAut_prime_square_le_two_of_three_mod_four

/-- info: 'Erdos1160.exists_generating_triple_of_two_pgroup_mulAut_prime_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generating_triple_of_two_pgroup_mulAut_prime_square

/-- info: 'Erdos1160.exists_generating_pair_of_two_pgroup_mulAut_prime_square_of_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generating_pair_of_two_pgroup_mulAut_prime_square_of_three_mod_four

/-- info: 'Erdos1160.card_sylow_two_mulAut_prime_square_le_of_mod_four_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_prime_square_le_of_mod_four_eq_one

/-- info: 'Erdos1160.card_sylow_two_mulAut_prime_square_le_of_mod_four_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_prime_square_le_of_mod_four_eq_three

/-- info: 'Erdos1160.exists_generating_triple_subgroup_sylow_two_mulAut_prime_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_generating_triple_subgroup_sylow_two_mulAut_prime_square

/-- info: 'Erdos1160.rank_subgroup_sylow_two_mulAut_prime_square_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_sylow_two_mulAut_prime_square_le_three
