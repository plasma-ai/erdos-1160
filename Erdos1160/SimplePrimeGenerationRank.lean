module

public import Erdos1160.AlternatingSimpleOuterCount
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup

/-!
# The prime-order generator bound for finite simple groups
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem prime_order_outside {G : Type*} [Group G] [IsSimpleGroup G] {p : ℕ}
    (hp : p.Prime) (x : G) (hx : orderOf x = p) (H : Subgroup G) (hn : H ≠ ⊤) :
    ∃ y : G, orderOf y = p ∧ y ∉ H := by
  have hb := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => hn (top_le_iff.mp (h ▸ H.normalCore_le)))
  by_contra! h
  have hxH : x ∈ H.normalCore := fun g => h ((MulAut.conj g) x) (((MulAut.conj g).orderOf_eq x).trans hx)
  have ho := (Subgroup.mem_bot.mp (hb ▸ hxH) : x = 1)
  rw [ho, orderOf_one] at hx
  exact hp.ne_one hx.symm

private theorem card_mul_prime_le_of_adjoin {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {H K : Subgroup G} (hHK : H ≤ K) {y : G} (hy : orderOf y = p)
    (hyn : y ∉ H) (hyK : y ∈ K) : Nat.card H * p ≤ Nat.card K := by
  let C := zpowers y
  have hC : Nat.card C = p := (Nat.card_zpowers y).trans hy
  have hd : Nat.card (H ⊓ C : Subgroup G) ∣ p := hC ▸ card_dvd_of_le (show H ⊓ C ≤ C from inf_le_right)
  have h1 := (Nat.dvd_prime hp).mp hd
  have hb : H ⊓ C = ⊥ := (eq_bot_iff_card _).mpr (h1.resolve_right fun h => by
    have he : H ⊓ C = C := eq_of_le_of_card_ge inf_le_right (hC.trans h.symm).le
    exact hyn ((show C ≤ H from inf_eq_right.mp he) (mem_zpowers y)))
  have hrel := H.relIndex_mul_card C
  rw [hb, card_bot, mul_one, hC] at hrel
  have hn : H.relIndex K ≠ 0 := by
    change Nat.card (K ⧸ H.subgroupOf K) ≠ 0
    exact Nat.card_pos.ne'
  have hr : p ≤ H.relIndex K := hrel ▸ Subgroup.relIndex_le_of_le_right (H := H)
    (show C ≤ K from zpowers_le.mpr hyK) hn
  have ht := H.relIndex_mul_card K
  rw [inf_of_le_left hHK] at ht
  calc
    _ ≤ Nat.card H * H.relIndex K := Nat.mul_le_mul_left _ hr
    _ = _ := (Nat.mul_comm _ _).trans ht

/-- Successive prime-order conjugates enlarge a proper generated subgroup by at least `p`. -/
theorem prime_pow_rank_le_card_of_simple {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) : p ^ Group.rank G ≤ Nat.card G := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hd
  have step (k : ℕ) (hk : k ≤ Group.rank G) :
      ∃ T : Finset G, T.card ≤ k ∧ p ^ k ≤ Nat.card (closure (T : Set G)) := by
    induction k with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨T, hT, hg⟩ := ih (by omega)
      let H := closure (T : Set G)
      have hn : H ≠ ⊤ := fun he => (by omega : ¬ Group.rank G ≤ k) ((Group.rank_le he).trans hT)
      obtain ⟨y, hy, hyn⟩ := prime_order_outside hp x hx H hn
      let U := insert y T
      let K := closure (U : Set G)
      have hHK : H ≤ K := closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
      have hyK : y ∈ K := subset_closure (Finset.mem_insert_self _ _)
      exact ⟨U, (Finset.card_insert_le _ _).trans (by omega), by
        rw [pow_succ]
        exact (Nat.mul_le_mul_right p hg).trans (card_mul_prime_le_of_adjoin hp hHK hy hyn hyK)⟩
  obtain ⟨T, _, hT⟩ := step (Group.rank G) le_rfl
  exact hT.trans (card_le_card_group _)

end Erdos1160
