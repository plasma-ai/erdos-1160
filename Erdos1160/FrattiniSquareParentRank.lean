module

public import Erdos1160.FrattiniSquareParent
import all Erdos1160.FrattiniSquareParent
import all Erdos1160.FrattiniCoordinates

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem exists_small_generating_subfamily {ι V : Type*} [Group V] [Finite V]
    (f : ι → V) (hgen : closure (Set.range f) = ⊤)
    (t : ℕ) (ht : Nat.card V = 2 ^ t) :
    ∃ S : Finset ι, S.card ≤ t ∧ closure (f '' (S : Set ι)) = ⊤ := by
  classical
  let K (S : Finset ι) := closure (f '' (S : Set ι))
  have step (i : ℕ) : ∃ S : Finset ι, S.card ≤ i ∧ (K S = ⊤ ∨ 2 ^ i ≤ Nat.card (K S)) := by
    induction i with
    | zero => exact ⟨∅, by simp, Or.inr (by rw [pow_zero]; exact Nat.card_pos)⟩
    | succ i ih =>
      obtain ⟨S, hS, he | hcard⟩ := ih
      · exact ⟨S, by omega, Or.inl he⟩
      by_cases he : K S = ⊤
      · exact ⟨S, by omega, Or.inl he⟩
      obtain ⟨x, hx⟩ : ∃ x : ι, f x ∉ K S := by
        by_contra! hall
        apply he
        apply top_unique
        rw [← hgen]
        exact (closure_le _).2 (by rintro _ ⟨x, rfl⟩; exact hall x)
      have hle : K S ≤ K (insert x S) := closure_mono (Set.image_mono (by simp))
      have hlt : K S < K (insert x S) := lt_of_le_of_ne hle (by
        intro h
        apply hx
        rw [h]
        exact subset_closure ⟨x, Finset.mem_insert_self _ _, rfl⟩)
      have hstrict := Subgroup.card_lt_of_lt hlt
      obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hle
      have hm2 : 2 ≤ m := by
        by_contra! h
        interval_cases m <;> simp_all
      refine ⟨insert x S, (Finset.card_insert_le _ _).trans (by omega), Or.inr ?_⟩
      rw [pow_succ, hm]
      exact Nat.mul_le_mul hcard hm2
  obtain ⟨S, hS, he | hcard⟩ := step t
  · exact ⟨S, hS, he⟩
  · refine ⟨S, hS, ?_⟩
    by_contra h
    have hh := Subgroup.card_lt_of_lt (lt_of_le_of_ne le_top h)
    rw [Subgroup.card_top] at hh
    change Nat.card (K S) < Nat.card V at hh
    omega

/-- The squares generating the Frattini subgroup can be chosen with one root
per generator of that subgroup. -/
theorem exists_frattini_generating_square_roots {P : Type*} [Group P] [Finite P] (hp : IsPGroup 2 P) :
    ∃ S : Finset P, S.card ≤ Group.rank (frattini P) ∧
      closure ((fun x : P => x ^ 2) '' (S : Set P)) = frattini P := by
  classical
  let N := frattini P
  let f (x : P) : N := ⟨x ^ 2, sq_mem_frattini_of_isPGroup_two hp x⟩
  have hgen : closure (Set.range f) = ⊤ := by
    apply Subgroup.map_injective (f := N.subtype) N.subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, Subgroup.range_subtype]
    exact (frattini_eq_square_closure hp).symm
  let q := QuotientGroup.mk' (frattini N)
  have hg : closure (Set.range (q ∘ f)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hgen,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  obtain ⟨S, hS, hs⟩ := exists_small_generating_subfamily (q ∘ f) hg (Group.rank N)
    (card_frattini_quotient_two_pow_rank (hp.to_subgroup N))
  have h : closure (f '' (S : Set P)) = ⊤ := by
    apply frattini_nongenerating
    have hm : (closure (f '' (S : Set P))).map q = ⊤ := by
      rw [MonoidHom.map_closure, Set.image_image]
      exact hs
    rw [sup_comm, ← QuotientGroup.comap_map_mk', hm, comap_top]
  refine ⟨S, hS, ?_⟩
  have he := congrArg (Subgroup.map N.subtype) h
  rw [MonoidHom.map_closure, Set.image_image, Subgroup.map_top, Subgroup.range_subtype] at he
  exact he

/-- An index-two subgroup keeps the same Frattini subgroup when its generator
rank is smaller than the generator rank of the ambient group. -/
theorem exists_index_two_same_frattini_of_frattini_rank {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (hr : Group.rank (frattini P) < Group.rank P) :
    ∃ H : Subgroup P, H.index = 2 ∧ (frattini H).map H.subtype = frattini P := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent P := hp.isNilpotent
  obtain ⟨S, hS, hs⟩ := exists_frattini_generating_square_roots hp
  have hne : closure (S : Set P) ≠ ⊤ := fun h => (Nat.not_le_of_lt hr) ((Group.rank_le h).trans hS)
  obtain ⟨H, hH, hSH⟩ := (eq_top_or_exists_le_coatom (closure (S : Set P))).resolve_left hne
  refine ⟨H, hp.isCoatom_iff_index_eq_prime.mp hH, le_antisymm ?_ ?_⟩
  · rw [frattini_eq_square_closure (hp.to_subgroup H), MonoidHom.map_closure]
    apply (closure_le _).2
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact sq_mem_frattini_of_isPGroup_two hp (x : P)
  · rw [← hs]
    apply (closure_le _).2
    rintro _ ⟨x, hx, rfl⟩
    let y : H := ⟨x, hSH (subset_closure hx)⟩
    exact ⟨y ^ 2, sq_mem_frattini_of_isPGroup_two (hp.to_subgroup H) y, rfl⟩

end Erdos1160
