module

public import Erdos1160.SylowCore
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Fixed points of commuting automorphisms on a group of order 25

Fix a nonidentity automorphism with a nontrivial fixed subgroup.
Every commuting nonidentity automorphism has all its fixed points
in the kernel or the image of the difference map.
-/

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160

theorem card_le_of_commuting_plane_actions {S : Type} [Group S] [Finite S]
    [IsMulCommutative S] (hs : Nat.card S = 25) (E : Set S) (hE : ∀ x ∈ E, x ≠ 1)
    (A : Subgroup (MulAut S)) (hc : ∀ a ∈ A, ∀ b ∈ A, Commute a b)
    (h : ∀ x ∈ E, ∃ a ∈ A, a ≠ 1 ∧ a x = x) : Nat.card E ≤ 10 := by
  classical
  rcases E.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he, Nat.card_coe_set_eq, Set.ncard_empty]
    decide
  let f (a : MulAut S) : S →* S := {
    toFun y := a y * y⁻¹
    map_one' := by simp
    map_mul' := fun y z => by simp only [map_mul, mul_inv_rev]; ac_rfl }
  have hfix (a : MulAut S) (y : S) : y ∈ (f a).ker ↔ a y = y := by
    change a y * y⁻¹ = 1 ↔ _
    exact mul_inv_eq_one
  have hsize (a : MulAut S) (ha : a ≠ 1) (y : S) (hy : y ≠ 1) (hay : a y = y) :
      Nat.card (f a).ker = 5 := by
    have hn : (f a).ker ≠ ⊥ := fun he =>
      hy (mem_bot.mp (he ▸ (hfix a y).mpr hay))
    have ht : (f a).ker ≠ ⊤ := by
      intro he
      apply ha
      ext z
      exact (hfix a z).mp (he.symm ▸ mem_top _)
    have hd := (f a).ker.card_subgroup_dvd_card
    have hl := (f a).ker.one_lt_card_iff_ne_bot.mpr hn
    have hu := card_lt_of_lt (lt_top_iff_ne_top.mpr ht)
    rw [card_top, hs] at hu
    rw [hs] at hd
    exact (by decide : ∀ n ∈ (25 : ℕ).divisors, 1 < n → n < 25 → n = 5) _
      (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hl hu
  obtain ⟨a, ha, hne, hax⟩ := h x hx
  have hk := hsize a hne x (hE x hx) hax
  have hr : Nat.card (f a).range = 5 := by
    have hm := card_ker_mul_card_range (f a)
    rw [hk, hs] at hm
    omega
  have hsub : E ⊆ ((f a).ker : Set S) ∪ ((f a).range : Set S) := by
    intro y hy
    by_cases hm : y ∈ (f a).ker
    · exact Or.inl hm
    obtain ⟨b, hb, hne', hby⟩ := h y hy
    have hb' := hsize b hne' y (hE y hy) hby
    have hcomm : b (a y) = a (b y) := DFunLike.congr_fun (hc b hb a ha).eq y
    have hmem : f a y ∈ (f b).ker := by
      apply (hfix b _).mpr
      change b (a y * y⁻¹) = a y * y⁻¹
      rw [map_mul, map_inv, hcomm, hby]
    have hd := (f b).ker.orderOf_dvd_natCard hmem
    rw [hb'] at hd
    have ho := ((Nat.dvd_prime Nat.prime_five).mp hd).resolve_left
      (fun he => hm (MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp he)))
    have he : zpowers (f a y) = (f b).ker :=
      eq_of_le_of_card_ge (zpowers_le.mpr hmem) (by rw [Nat.card_zpowers, ho, hb'])
    exact Or.inr ((zpowers_le.mpr (show f a y ∈ (f a).range from ⟨y, rfl⟩))
      (he.symm ▸ (hfix b y).mpr hby))
  rw [Nat.card_coe_set_eq]
  apply (Set.ncard_le_ncard hsub).trans
  apply (Set.ncard_union_le _ _).trans
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.add_le_add hk.le hr.le

end Erdos1160
