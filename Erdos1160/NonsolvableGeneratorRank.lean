module

public import Erdos1160.GroupExtensionRank
public import Mathlib.Data.Nat.Factors
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Subgroup.Simple

import Erdos1160.SylowCore
import all Erdos1160.FullIndexPrimeSylowCount
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# A generator saving in nonsolvable groups
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

private theorem rank_le_coatom_rank_add_one {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) (hM : IsCoatom M) : Group.rank G ≤ Group.rank M + 1 := by
  classical
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec M
  let A := s.image M.subtype
  have hA : closure (A : Set G) = M := by
    change closure (↑(s.image M.subtype) : Set G) = M
    rw [Finset.coe_image, ← MonoidHom.map_closure, hgen, Subgroup.map_top, Subgroup.range_subtype]
  obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top M hM.1
  let B := insert x A
  have hAB : M ≤ closure (B : Set G) := hA ▸ closure_mono
    (Finset.coe_subset.mpr (Finset.subset_insert x A))
  have hne : M ≠ closure (B : Set G) := by
    intro he
    exact hx (he.symm ▸ subset_closure (Finset.mem_insert_self x A))
  exact (Group.rank_le (hM.2 _ (lt_of_le_of_ne hAB hne))).trans
    ((Finset.card_insert_le x A).trans (Nat.add_le_add_right (Finset.card_image_le.trans_eq hs) 1))

/-- A maximal subgroup over a Sylow subgroup for the largest prime has
composite index in a nonabelian simple group. -/
theorem exists_coatom_of_composite_index_of_simple {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hns : ¬ Group.IsSolvable G) :
    ∃ M : Subgroup G, IsCoatom M ∧ 2 ≤ M.index.primeFactorsList.length := by
  classical
  let n := Nat.card G
  have hpos : 0 < n := Nat.card_pos
  have hn : 1 < n := Finite.one_lt_card
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
  have hset : n.primeFactors.Nonempty := ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrd, hpos.ne'⟩⟩
  let p := n.primeFactors.max' hset
  have hp_mem : p ∈ n.primeFactors := Finset.max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors hp_mem
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have hproper : P.toSubgroup ≠ ⊤ := by
    intro h
    have hpg : IsPGroup p (⊤ : Subgroup G) := h ▸ P.isPGroup'
    let : Group.IsNilpotent G := (hpg.of_equiv Subgroup.topEquiv).isNilpotent
    exact hns inferInstance
  obtain ⟨M, hM, hPM⟩ := (eq_top_or_exists_le_coatom P.toSubgroup).resolve_left hproper
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal M.normalCore).resolve_right
    (fun he => hM.1 (top_le_iff.mp (he ▸ M.normalCore_le)))
  have hdiv := card_core_quotient_dvd_factorial M
  rw [← Subgroup.index_eq_card, hcore, Subgroup.index_bot] at hdiv
  have hp_le : p ≤ M.index := hp.dvd_factorial.mp ((Nat.dvd_of_mem_primeFactors hp_mem).trans hdiv)
  have hidx := M.one_lt_index_of_ne_top hM.1
  have hlen : 0 < M.index.primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr hidx)
  refine ⟨M, hM, ?_⟩
  by_contra h
  have hprime : M.index.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp
    (show M.index.primeFactorsList.length = 1 by omega)
  have hmem : M.index ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hprime, M.index_dvd_card, hpos.ne'⟩
  have he := Nat.le_antisymm hp_le (Finset.le_max' _ _ hmem)
  exact P.not_dvd_index ((dvd_of_eq he).trans (Subgroup.index_dvd_of_le hPM))

private theorem rank_add_one_le_length_of_simple {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hns : ¬ Group.IsSolvable G) :
    Group.rank G + 1 ≤ (Nat.card G).primeFactorsList.length := by
  obtain ⟨M, hM, hi⟩ := exists_coatom_of_composite_index_of_simple hns
  have h := rank_le_coatom_rank_add_one M hM
  have hR := rank_le_prime_factor_length M
  have hlen := (Nat.perm_primeFactorsList_mul (Nat.card_pos (α := M)).ne'
    M.index_ne_zero_of_finite).length_eq
  rw [M.card_mul_index, List.length_append] at hlen
  omega

/-- At least one generator is saved against the prime multiplicity of
the group order whenever the group is nonsolvable. -/
theorem rank_add_one_le_primeFactorsList_length_of_nonsolvable (G : Type*) [Group G] [Finite G]
    (hns : ¬ Group.IsSolvable G) : Group.rank G + 1 ≤ (Nat.card G).primeFactorsList.length := by
  classical
  rcases subsingleton_or_nontrivial G with h | h
  · let : Subsingleton G := h
    exact (hns inferInstance).elim
  let : Nontrivial G := h
  by_cases hs : IsSimpleGroup G
  · let : IsSimpleGroup G := hs
    exact rank_add_one_le_length_of_simple hns
  obtain ⟨N, hn, hbot, htop⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    by_contra he
    exact hs ⟨fun H hH => by
      by_contra hh
      push Not at hh
      exact he ⟨H, hH, hh.1, hh.2⟩⟩
  let : N.Normal := hn
  let q := QuotientGroup.mk' N
  have hker : Group.rank q.ker = Group.rank N := Subgroup.rank_congr (QuotientGroup.ker_mk' N)
  have hrange : Group.rank q.range = Group.rank (G ⧸ N) :=
    (Subgroup.rank_congr (MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N))).trans
      (Group.rank_congr (Subgroup.topEquiv (G := G ⧸ N)))
  have hr := rank_le_rank_ker_add_rank_range q
  rw [hker, hrange] at hr
  have hlen := (Nat.perm_primeFactorsList_mul (Nat.card_pos (α := G ⧸ N)).ne'
    (Nat.card_pos (α := N)).ne').length_eq
  rw [← N.card_eq_card_quotient_mul_card_subgroup, List.length_append] at hlen
  by_cases hsN : Group.IsSolvable N
  · let : Group.IsSolvable N := hsN
    have hsQ : ¬ Group.IsSolvable (G ⧸ N) := fun h => by
      let : Group.IsSolvable (G ⧸ N) := h
      exact hns (Group.isSolvable_of_subgroup_quotient N)
    have hQ := rank_add_one_le_primeFactorsList_length_of_nonsolvable (G ⧸ N) hsQ
    have hN := rank_le_prime_factor_length N
    omega
  · have hN := rank_add_one_le_primeFactorsList_length_of_nonsolvable N hsN
    have hQ := rank_le_prime_factor_length (G ⧸ N)
    omega
termination_by Nat.card G
decreasing_by
  · rw [N.card_eq_card_quotient_mul_card_subgroup]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (N.one_lt_card_iff_ne_bot.mpr hbot)
  · rw [← N.card_mul_index]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (N.one_lt_index_of_ne_top htop)

end Erdos1160
