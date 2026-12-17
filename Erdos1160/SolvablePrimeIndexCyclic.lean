module

public import Erdos1160.PSubgroupLift
public import Mathlib.GroupTheory.Solvable

import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.QuotientGroup.Simple

@[expose] public section

open Subgroup

namespace Erdos1160

/-- A nontrivial finite solvable group of odd order has a normal subgroup of odd prime
index and a cyclic subgroup of prime-power order that together generate the group. -/
theorem exists_normal_prime_index_with_p_generator {H : Type*} [Group H] [Finite H]
    [Group.IsSolvable H] [Nontrivial H] (hodd : Odd (Nat.card H)) :
    ∃ (p : ℕ) (K : Subgroup H), p.Prime ∧ Odd p ∧ K.Normal ∧ K.index = p ∧
      ∃ x : H, IsPGroup p (zpowers x) ∧ K ⊔ zpowers x = ⊤ := by
  let : WellFoundedGT (Subgroup H) := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨K, hK, hcomm⟩ := (eq_top_or_exists_le_coatom (commutator H)).resolve_left
    (Group.IsSolvable.commutator_lt_top_of_nontrivial H).ne
  let hnormal : K.Normal := Subgroup.Normal.of_commutator_le H hcomm
  let : IsMulCommutative (H ⧸ K) := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm
  let : IsSimpleGroup (H ⧸ K) := Group.isSimpleGroup_of_isCoatom hK
  have hprime : K.index.Prime := K.index_eq_card.symm ▸
    Group.is_simple_iff_prime_card.mp (inferInstance : IsSimpleGroup (H ⧸ K))
  let : Fact K.index.Prime := ⟨hprime⟩
  have hQ : IsPGroup K.index (H ⧸ K) := IsPGroup.of_card (n := 1) (by rw [pow_one, K.index_eq_card])
  obtain ⟨P, hP, hmap⟩ := exists_pSubgroup_map_eq_of_surjective
    (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K) (⊤ : Subgroup (H ⧸ K)) (hQ.to_subgroup _)
  obtain ⟨q, hq⟩ := exists_ne (1 : H ⧸ K)
  have hqmap : q ∈ P.map (QuotientGroup.mk' K) := hmap.symm ▸ Subgroup.mem_top q
  obtain ⟨x, hx, hxq⟩ := Subgroup.mem_map.mp hqmap
  have hxK : x ∉ K := by
    intro hxK
    apply hq
    rw [← hxq]
    exact (QuotientGroup.eq_one_iff x).mpr hxK
  have hle : zpowers x ≤ P := zpowers_le.mpr hx
  refine ⟨K.index, K, hprime, hodd.of_dvd_nat K.index_dvd_card, hnormal, rfl, x,
    hP.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle), hK.2 _ ?_⟩
  refine lt_of_le_of_ne le_sup_left ?_
  intro h
  exact hxK (h.symm ▸ (le_sup_right : zpowers x ≤ K ⊔ zpowers x) (mem_zpowers x))

end Erdos1160

/-- info: 'Erdos1160.exists_normal_prime_index_with_p_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_prime_index_with_p_generator
