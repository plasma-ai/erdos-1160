module

public import Erdos1160.TernaryDisplacementFrattini
import all Erdos1160.TernaryDisplacementFrattini

/-! # The index of the fixed subgroup of a ternary rotation -/

public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160

/-- If the rotation fixes the Frattini subgroup pointwise, the index of
its fixed subgroup is two to the generator rank of its displacement subgroup. -/
theorem card_fixed_mul_two_pow_displacement_rank {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (a : MulAut N) (ha3 : a ^ 3 = 1)
    (hfix : ∀ x ∈ frattini N, a x = x) :
    Nat.card (a.toMonoidHom.eqLocus (MonoidHom.id N)) *
      2 ^ Group.rank (displacementSubgroup a) = Nat.card N := by
  let F := a.toMonoidHom.eqLocus (MonoidHom.id N)
  let D := displacementSubgroup a
  let : D.Normal := displacementSubgroup_normal a
  have hsup : F ⊔ D = ⊤ := fixed_sup_displacementSubgroup_eq_top hN a ha3 hfix
  have hindex : D.relIndex F = D.index := by
    rw [← relIndex_sup_right F D, hsup, relIndex_top_right]
  have hD : Nat.card D = Nat.card (frattini D) * 2 ^ Group.rank D := by
    rw [← (frattini D).card_mul_index, index_eq_card,
      card_frattini_quotient_two_pow_rank (hN.to_subgroup D)]
  have hFD : Nat.card (D ⊓ F : Subgroup N) = Nat.card (frattini D) := by
    let e := subgroupOfEquivOfLe (show F ⊓ D ≤ D from inf_le_right)
    have he := Nat.card_congr e.toEquiv
    rw [inf_subgroupOf_right, displacementSubgroup_fixed_eq_frattini hN a ha3 hfix] at he
    rw [inf_comm]
    exact he.symm
  change Nat.card F * 2 ^ Group.rank D = Nat.card N
  have hF := D.relIndex_mul_card F
  rw [hindex, hFD] at hF
  calc
    _ = (Nat.card (frattini D) * 2 ^ Group.rank D) * D.index := by rw [← hF]; ac_rfl
    _ = Nat.card N := by rw [← hD, D.card_mul_index]

/-- The Frattini subgroup used to glue the displacement group embeds in
the fixed subgroup. -/
theorem card_displacement_frattini_le_fixed {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (a : MulAut N) (ha3 : a ^ 3 = 1)
    (hfix : ∀ x ∈ frattini N, a x = x) :
    Nat.card (frattini (displacementSubgroup a)) ≤
      Nat.card (a.toMonoidHom.eqLocus (MonoidHom.id N)) := by
  let F := a.toMonoidHom.eqLocus (MonoidHom.id N)
  let D := displacementSubgroup a
  rw [← displacementSubgroup_fixed_eq_frattini hN a ha3 hfix]
  let f : F.subgroupOf D → F := fun x => ⟨x.val.val, x.property⟩
  apply Nat.card_le_card_of_injective f
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun z : F => (z : N)) h))

end Erdos1160

/-- info: 'Erdos1160.card_fixed_mul_two_pow_displacement_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixed_mul_two_pow_displacement_rank
