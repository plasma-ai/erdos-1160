module

public import Erdos1160.SharedSylowDegreeBound
public import Erdos1160.Order8640FiveOvergroups
import Erdos1160.Order6048SmallAction

@[expose] public section

open Equiv Subgroup
namespace Erdos1160.Order8640

theorem small_or_index_forty_five {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 8640) :
    (∃ f : G →* Perm (Fin 27), Function.Injective f) ∨
      (∃ K : Subgroup G, K ≠ ⊤ ∧ K.index = 45 ∧ Nat.card K = 192) := by
  obtain ⟨K,hK,h64,h45⟩ := exists_subgroup_of_shared_sylow_bound
    (p := 2) (a := 6) (m := 135) (u := 64) (v := 32) (D := 45)
    Nat.prime_two hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hm := K.card_mul_index
  rw [hG] at hm
  have hd : K.index ∣ 135 := by
    obtain ⟨k,hk⟩ := h64
    rw [hk,Nat.mul_assoc] at hm
    exact ⟨k,(show k*K.index=135 by omega).symm.trans (Nat.mul_comm _ _)⟩
  have ht : ∀ d ∈ (135 : ℕ).divisors, d ≤ 45 → d ≤ 27 ∨ d = 45 := by decide
  rcases ht _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) h45 with hi | hi
  · exact Or.inl (exists_embedding_perm_of_le hi (exists_embedding_of_simple_subgroup_index K hK rfl))
  · exact Or.inr ⟨K,hK,hi,by rw [hi] at hm; omega⟩

end Erdos1160.Order8640
