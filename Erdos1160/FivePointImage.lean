module

public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Five-point permutation groups with order divisible by sixty

Such a group has index one or two in the symmetric group. The alternating
group is the unique subgroup of index two.
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- A group of order divisible by sixty with a faithful five-point action is
isomorphic to either the alternating or the symmetric group. -/
theorem nonempty_mulEquiv_alternating_or_symmetric_five_of_sixty_dvd_card
    {G : Type*} [Group G] (hG : 60 ∣ Nat.card G)
    (f : G →* Perm (Fin 5)) (hf : Function.Injective f) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) ∨ Nonempty (G ≃* Perm (Fin 5)) := by
  let e := MonoidHom.ofInjective hf
  have hmul := f.range.card_mul_index
  rw [← Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin] at hmul
  obtain ⟨k, hk⟩ := hG
  have hd : f.range.index ∣ 2 := by
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 60) ?_⟩
    calc
      60 * 2 = Nat.card G * f.range.index := hmul.symm
      _ = 60 * (f.range.index * k) := by rw [hk]; ac_rfl
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with hi | hi
  · exact Or.inr ⟨e.trans ((MulEquiv.subgroupCongr (Subgroup.index_eq_one.mp hi)).trans
      Subgroup.topEquiv)⟩
  · exact Or.inl ⟨e.trans (MulEquiv.subgroupCongr (Perm.eq_alternatingGroup_of_index_eq_two hi))⟩

end Erdos1160

/-- info: 'Erdos1160.nonempty_mulEquiv_alternating_or_symmetric_five_of_sixty_dvd_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonempty_mulEquiv_alternating_or_symmetric_five_of_sixty_dvd_card
