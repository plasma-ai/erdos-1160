module

public import Erdos1160.Order720RadicalFree

import all Erdos1160.OrderThreeHundredSixtySolvableNormal
import Mathlib.GroupTheory.Nilpotent

/-!
# The normal subgroup of order 360 in the radical-free case
-/

@[expose] public section

namespace Erdos1160

private theorem sylow_normalCore_characteristic {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) : (P : Subgroup G).normalCore.Characteristic := by
  let R := (P : Subgroup G).normalCore
  have hR : IsPGroup p R := P.isPGroup'.to_le (Subgroup.normalCore_le _)
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  let S := R.map e.toMonoidHom
  let : S.Normal := (inferInstance : R.Normal).map _ e.surjective
  have hSP : S ≤ P.toSubgroup := (hR.map e.toMonoidHom).le_sylow_of_normal P
  have hSR : S ≤ R := Subgroup.normal_le_normalCore.mpr hSP
  exact hSR ⟨x, hx, rfl⟩

/-- A normal order-360 subgroup of a group with trivial solvable radical is simple. -/
theorem order720_normal_360_isSimpleGroup {G : Type*} [Group G] [Finite G]
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 360) : IsSimpleGroup N := by
  rcases order_three_hundred_sixty_simple_or_normal_solvable hN with h | ⟨K, hKn, hK, hKs⟩
  · exact h
  let : K.Normal := hKn
  let : Group.IsSolvable K := hKs
  obtain ⟨L, p, r, hLn, hp, hr, hL, _⟩ := exists_normal_prime_exponent_of_nontrivial_solvable_normal K hK
  let : Fact p.Prime := ⟨hp⟩
  let : L.Normal := hLn
  let P : Sylow p N := default
  let R := (P : Subgroup N).normalCore
  let : R.Characteristic := sylow_normalCore_characteristic P
  have hLp : IsPGroup p L := IsPGroup.of_card hL
  have hLR : L ≤ R := Subgroup.normal_le_normalCore.mpr (hLp.le_sylow_of_normal P)
  have hRpos : 1 < Nat.card R := by
    have hLpos : 1 < Nat.card L := by
      rw [hL, ← pow_zero p]
      exact Nat.pow_lt_pow_right hp.one_lt hr
    exact hLpos.trans_le (Nat.card_le_card_of_injective _
      (Subgroup.inclusion_injective hLR))
  let : Group.IsNilpotent R := (P.isPGroup'.to_le (Subgroup.normalCore_le _)).isNilpotent
  let e := R.equivMapOfInjective N.subtype N.subtype_injective
  let S := R.map N.subtype
  let : Group.IsSolvable S := Group.isSolvable_of_isSolvable_injective
    (f := e.symm.toMonoidHom) e.symm.injective
  have hS := hrad S inferInstance inferInstance
  have hcard : Nat.card S = Nat.card R := Subgroup.card_subtype N R
  rw [hS, Subgroup.card_bot] at hcard
  omega

end Erdos1160

/-- info: 'Erdos1160.order720_normal_360_isSimpleGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order720_normal_360_isSimpleGroup
