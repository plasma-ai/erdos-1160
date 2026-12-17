module

public import Erdos1160.FrattiniSquareParentRank
public import Erdos1160.ExponentTwoLayerChainCoverage
import all Erdos1160.FrattiniSquareParentRank
import all Erdos1160.FrattiniSquareParent
import all Erdos1160.FrattiniCoordinates
import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem eq_of_sup_relative_frattini {G : Type*} [Group G] [Finite G] (hp : IsPGroup 2 G)
    {N : Subgroup G} [N.Normal] (t : ℕ) {C : Subgroup G} [C.Normal] (hCN : C ≤ N)
    (hr : C.relIndex N = 2 ^ t) (hs : C ⊔ exponentTwoLayer N = N) : C = N := by
  induction t generalizing C with
  | zero => exact le_antisymm hCN (relIndex_eq_one.mp hr)
  | succ t ih =>
    have heven : 2 ∣ C.relIndex N := by rw [hr, pow_succ]; exact dvd_mul_left _ _
    obtain ⟨M, hM, hCM, hMN, hindex, hT⟩ := exists_exponentTwoLayerCardTwoAbove hCN
      (hp.to_quotient C) heven
    let _ := hM
    have hMindex : M.relIndex N = 2 ^ t := by
      have h := relIndex_mul_relIndex C M N hCM hMN
      rw [hindex, hr, pow_succ'] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide) h
    have hsM : M ⊔ exponentTwoLayer N = N := le_antisymm (sup_le hMN (exponentTwoLayer_le N))
      (hs.symm.le.trans (sup_le_sup_right hCM _))
    have he := ih hMN hMindex hsM
    rw [he] at hT
    rwa [sup_eq_left.mpr hT] at hs

/-- The exponent-two layer inside the Frattini subgroup does not contribute
to the number of square roots needed in an index-two parent. -/
theorem exists_index_two_same_frattini_of_layer_index {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (k : ℕ)
    (hk : (exponentTwoLayer (frattini P)).relIndex (frattini P) = 2 ^ k)
    (hr : k < Group.rank P) :
    ∃ H : Subgroup P, H.index = 2 ∧ (frattini H).map H.subtype = frattini P := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent P := hp.isNilpotent
  let N := frattini P
  let T := exponentTwoLayer N
  let q := QuotientGroup.mk' T
  let A := N.map q
  let f (x : P) : A := ⟨q (x ^ 2), mem_map_of_mem q (sq_mem_frattini_of_isPGroup_two hp x)⟩
  have hA : Nat.card A = 2 ^ k := by
    exact (relIndex_ker N q).symm.trans ((congrArg (fun U : Subgroup P => U.relIndex N)
      (QuotientGroup.ker_mk' T)).trans hk)
  have hgen : closure (Set.range f) = ⊤ := by
    apply Subgroup.map_injective (f := A.subtype) A.subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, Subgroup.range_subtype]
    change closure (Set.range (q ∘ fun x : P => x ^ 2)) = N.map q
    rw [Set.range_comp, ← MonoidHom.map_closure, ← frattini_eq_square_closure hp]
  obtain ⟨S, hS, hs⟩ := exists_small_generating_subfamily f hgen k hA
  have hne : closure (S : Set P) ≠ ⊤ := fun h => (Nat.not_le_of_lt hr) ((Group.rank_le h).trans hS)
  obtain ⟨H, hH, hSH⟩ := (eq_top_or_exists_le_coatom (closure (S : Set P))).resolve_left hne
  have hi := hp.isCoatom_iff_index_eq_prime.mp hH
  let : H.Normal := H.normal_of_index_eq_two hi
  let C := (frattini H).map H.subtype
  let : C.Normal := ConjAct.normal_of_characteristic_of_normal
  have hC : C ≤ N := by
    change (frattini H).map H.subtype ≤ N
    rw [frattini_eq_square_closure (hp.to_subgroup H), MonoidHom.map_closure]
    apply (closure_le _).2
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact sq_mem_frattini_of_isPGroup_two hp (x : P)
  have hm : A ≤ C.map q := by
    intro x hx
    have hb : (C.map q).comap A.subtype = ⊤ := by
      apply top_unique
      rw [← hs, closure_le]
      rintro _ ⟨x, hx, rfl⟩
      let y : H := ⟨x, hSH (subset_closure hx)⟩
      exact ⟨x ^ 2, ⟨y ^ 2, sq_mem_frattini_of_isPGroup_two (hp.to_subgroup H) y, rfl⟩, rfl⟩
    exact show (⟨x, hx⟩ : A) ∈ (C.map q).comap A.subtype from hb ▸ mem_top _
  have hsC : C ⊔ T = N := by
    apply le_antisymm (sup_le hC (exponentTwoLayer_le N))
    have hh := comap_mono (f := q) hm
    rw [show A = N.map q from rfl, comap_map_eq, comap_map_eq,
      show q.ker = T from QuotientGroup.ker_mk' T, sup_eq_left.mpr (exponentTwoLayer_le N)] at hh
    exact hh
  obtain ⟨t, ht⟩ := (hp.to_subgroup N).to_quotient (C.subgroupOf N) |>.exists_card_eq
  have hrel : C.relIndex N = 2 ^ t := ht
  exact ⟨H, hi, eq_of_sup_relative_frattini hp t hC hrel hsC⟩

end Erdos1160
