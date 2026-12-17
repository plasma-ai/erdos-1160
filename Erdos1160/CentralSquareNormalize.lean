module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Normalizing the square of a lift across a central factor of order four
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- For a central kernel with a cyclic factor of order four, one may choose a lift
whose square has coordinate zero or one in that factor. -/
theorem exists_quotient_lift_low_square {G T : Type*} [Group G] [Group T]
    {N : Subgroup G} [N.Normal] (hN : N ≤ center G)
    (e : N ≃* (Multiplicative (ZMod 4) × T)) (x : G) (hx : x ^ 2 ∈ N) :
    ∃ y : G, QuotientGroup.mk' N y = QuotientGroup.mk' N x ∧
      ∃ hy : y ^ 2 ∈ N, (e ⟨y ^ 2, hy⟩).1.toAdd.val < 2 := by
  by_cases hlow : (e ⟨x ^ 2, hx⟩).1.toAdd.val < 2
  · exact ⟨x, rfl, hx, hlow⟩
  let c := e.symm (Multiplicative.ofAdd (1 : ZMod 4), (1 : T))
  have hc : Commute x (c : G) := mem_center_iff.mp (hN c.property) x
  have hsq : (x * (c : G)) ^ 2 ∈ N := by
    rw [hc.mul_pow]
    exact N.mul_mem hx (N.pow_mem c.property 2)
  refine ⟨x * (c : G), ?_, hsq, ?_⟩
  · have hq : QuotientGroup.mk' N (c : G) = 1 := (QuotientGroup.eq_one_iff _).mpr c.property
    rw [map_mul, hq, mul_one]
  have hs : (⟨(x * (c : G)) ^ 2, hsq⟩ : N) = ⟨x ^ 2, hx⟩ * c ^ 2 :=
    Subtype.ext (hc.mul_pow 2)
  have hec : e c = (Multiplicative.ofAdd (1 : ZMod 4), (1 : T)) :=
    e.apply_symm_apply _
  rw [hs, map_mul, map_pow, hec]
  change ((e ⟨x ^ 2, hx⟩).1.toAdd + (2 : ZMod 4)).val < 2
  have htoggle : ∀ z : ZMod 4, ¬ z.val < 2 → (z + 2).val < 2 := by decide
  exact htoggle _ hlow

end Erdos1160

/-- info: 'Erdos1160.exists_quotient_lift_low_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_quotient_lift_low_square
