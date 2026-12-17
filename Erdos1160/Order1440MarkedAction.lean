module

public import Erdos1160.Order1440DegreeTenCount

import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Constructing a degree-ten chart from a marked action
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

/-- A faithful ten-point action which is transitive away from a marked point
under that point's stabilizer supplies the order-1440 chart. -/
theorem order1440_degree_ten_chart_of_marked_action
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1440) (X : Type) [Finite X]
    [MulAction G X] [MulAction.IsPretransitive G X] (hX : Nat.card X = 10)
    (hu : Function.Injective (MulAction.toPermHom G X)) (a b : X) (hb : b ≠ a)
    (htrans : ∀ c ≠ a, ∃ x ∈ MulAction.stabilizer G a, x • b = c) :
    HasOrder1440DegreeTenChart G := by
  classical
  let u := MulAction.toPermHom G X
  let v : X ≃ Fin 10 := (Finite.equivFin _).trans (finCongr hX)
  let f := v.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := v.permCongrHom.injective.comp hu
  let N := MulAction.stabilizer G a
  have hindex : N.index = 10 := by
    change (MulAction.stabilizer G a).index = 10
    rw [index_stabilizer, orbit_eq_univ, Set.ncard_univ, hX]
  have hN : Nat.card N = 144 := by
    have h := N.card_mul_index
    rw [hindex, hG] at h
    omega
  have hact (x : G) (c : X) : f x (v c) = v (x • c) := by
    change v (x • v.symm (v c)) = _
    rw [v.symm_apply_apply]
  have hp : Order360NormalizerAction (N.map f) := by
    refine ⟨v a, v b, fun h => hb (v.injective h), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [hact, MulAction.mem_stabilizer_iff.mp hx]
    · intro c hc
      obtain ⟨x, hx, hxc⟩ := htrans (v.symm c) (fun he => hc (by
        rw [← v.apply_symm_apply c, he]))
      exact ⟨f x, ⟨x, hx, rfl⟩, by rw [hact, hxc, v.apply_symm_apply]⟩
  obtain ⟨s, hs⟩ := MulAction.exists_smul_eq G a b
  let L := Subgroup.closure ((N : Set G) ∪ {s})
  have hNL : N ≤ L := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have hsL : s ∈ L := Subgroup.subset_closure (Or.inr rfl)
  have hL : L = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x • a = a
    · exact hNL (MulAction.mem_stabilizer_iff.mpr hx)
    · obtain ⟨n, hn, he⟩ := htrans (x • a) hx
      have hfix : ((n * s)⁻¹ * x) • a = a := by
        rw [mul_smul, ← he, ← hs, ← mul_smul n s a,
          ← mul_smul (n * s)⁻¹ (n * s) a, inv_mul_cancel, one_smul]
      have hnx := hNL (MulAction.mem_stabilizer_iff.mpr hfix)
      have hns := L.mul_mem (hNL hn) hsL
      simpa only [mul_inv_cancel_left] using L.mul_mem hns hnx
  refine ⟨f, hf, N.map f, (Subgroup.card_map_of_injective hf).trans hN, hp, f s, ?_⟩
  rw [← Subgroup.map_top, ← hL, MonoidHom.map_closure]
  simp only [Set.image_union, Set.image_singleton, Subgroup.coe_map]

end Erdos1160

/-- info: 'Erdos1160.order1440_degree_ten_chart_of_marked_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1440_degree_ten_chart_of_marked_action
