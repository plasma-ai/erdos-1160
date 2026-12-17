module

public import Erdos1160.ElementaryFrattiniSquareAction
import all Erdos1160.FrattiniCoordinates

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem frattini_eq_square_closure {P : Type*} [Group P] [Finite P] (hp : IsPGroup 2 P) :
    frattini P = closure (Set.range fun x : P => x ^ 2) := by
  let K := closure (Set.range fun x : P => x ^ 2)
  have hs (x : P) : x ^ 2 ∈ K := subset_closure ⟨x, rfl⟩
  let : K.Normal := ⟨fun x hx g => by
    have h := K.mul_mem (K.mul_mem (hs (g * x)) (K.inv_mem hx)) (K.inv_mem (hs g))
    simpa only [pow_two, mul_inv_rev, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel_right] using h⟩
  exact le_antisymm (frattini_le_normal_of_squares_mem hp K hs)
    ((closure_le _).2 (by rintro _ ⟨x, rfl⟩; exact sq_mem_frattini_of_isPGroup_two hp x))

private theorem exists_frattini_square_roots {P : Type*} [Group P] [Finite P] (hp : IsPGroup 2 P)
    (t : ℕ) (ht : Nat.card (frattini P) = 2 ^ t) :
    ∃ S : Finset P, S.card ≤ t ∧ closure ((fun x : P => x ^ 2) '' (S : Set P)) = frattini P := by
  classical
  let K (S : Finset P) := closure ((fun x : P => x ^ 2) '' (S : Set P))
  have hk (S : Finset P) : K S ≤ frattini P := by
    apply (closure_le _).2
    rintro _ ⟨x, _, rfl⟩
    exact sq_mem_frattini_of_isPGroup_two hp x
  have step (i : ℕ) : ∃ S : Finset P, S.card ≤ i ∧ (K S = frattini P ∨ 2 ^ i ≤ Nat.card (K S)) := by
    induction i with
    | zero => exact ⟨∅, by simp, Or.inr (by rw [pow_zero]; exact Nat.card_pos)⟩
    | succ i ih =>
      obtain ⟨S, hS, he | hcard⟩ := ih
      · exact ⟨S, by omega, Or.inl he⟩
      by_cases he : K S = frattini P
      · exact ⟨S, by omega, Or.inl he⟩
      obtain ⟨x, hx⟩ : ∃ x : P, x ^ 2 ∉ K S := by
        by_contra! hall
        apply he
        apply le_antisymm (hk S)
        rw [frattini_eq_square_closure hp]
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
    have hh := Subgroup.card_lt_of_lt (lt_of_le_of_ne (hk S) h)
    omega

/-- A finite binary group of rank greater than the logarithm of the order of
its Frattini subgroup has an index-two subgroup with the same Frattini subgroup. -/
theorem exists_index_two_same_frattini {P : Type*} [Group P] [Finite P] (hp : IsPGroup 2 P)
    (t : ℕ) (ht : Nat.card (frattini P) = 2 ^ t) (hr : t < Group.rank P) :
    ∃ H : Subgroup P, H.index = 2 ∧ (frattini H).map H.subtype = frattini P := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent P := hp.isNilpotent
  obtain ⟨S, hS, hs⟩ := exists_frattini_square_roots hp t ht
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
