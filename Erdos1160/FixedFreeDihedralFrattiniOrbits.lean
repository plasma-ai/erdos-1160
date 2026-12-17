module

public import Erdos1160.FrattiniLinearOrbitLifts
public import Erdos1160.BinaryTernaryInverterBounds
public import Erdos1160.FrattiniOrbitCentralizer
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.FixedFreeCubeOrderSixteen

import all Erdos1160.BinaryFixedFreeInverters

/-!
# Generating orbits for fixed-point-free dihedral rotations

A fixed-point-free rotation and an involutive Frattini inverter give a
basis in the inverter fixed space and its rotated image. The fixed-space
basis lifts to half as many orbit seeds as the generator rank.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Lift the fixed-space basis for an involutive inverter to rotation-orbit seeds. -/
theorem exists_frattini_orbit_generators_fixed_mod_of_fixed_free_dihedral
    {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    (a b : MulAut N) (ha : orderOf a = 3) (hf : ∀ x : N, a x = x → x = 1)
    (hbs : (frattiniQuotientMulAut N b) ^ 2 = 1) (hba : b * a = a⁻¹ * b) :
    ∃ (m : ℕ) (u : Fin m → N), Group.rank N = 2 * m ∧
      (∀ i, frattiniQuotientMulAut N b (QuotientGroup.mk' (frattini N) (u i)) =
        QuotientGroup.mk' (frattini N) (u i)) ∧
      Subgroup.closure (Set.range (fun i : Fin 3 × Fin m => (a ^ (i.1 : ℕ)) (u i.2))) = ⊤ := by
  classical
  let d := Group.rank N
  let V := Fin d → ZMod 2
  let Q := N ⧸ frattini N
  obtain ⟨e⟩ := frattini_binary_coordinates hN
  let q := frattiniQuotientMulAut N
  let ρ : MulAut Q ≃* (V ≃ₗ[ZMod 2] V) :=
    (MulAut.congr e).trans (binaryMulAutLinearEquiv V)
  let α := ρ (q a)
  have ha3 : a ^ 3 = 1 := ha ▸ pow_orderOf_eq_one a
  have hα : α ^ 3 = 1 := by change (ρ (q a)) ^ 3 = 1; rw [← map_pow, ← map_pow, ha3, map_one, map_one]
  let β : BinaryInverters α := ⟨ρ (q b), by rw [← map_pow, hbs, map_one], by
    change ρ (q b) * ρ (q a) = (ρ (q a))⁻¹ * ρ (q b)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hba]⟩
  have hcoord (x : Q) : e (q a x) = Multiplicative.ofAdd (α (e x).toAdd) := by
    change e (q a x) = e (q a (e.symm (e x)))
    rw [e.symm_apply_apply]
  have hαf (x : V) (hx : α x = x) : x = 0 := by
    let y := e.symm (Multiplicative.ofAdd x)
    have hy : e y = Multiplicative.ofAdd x := e.apply_symm_apply _
    have hyq : q a y = y := e.injective (by
      rw [hcoord, hy]
      exact congrArg Multiplicative.ofAdd hx)
    obtain ⟨z, hz, hza⟩ := exists_frattini_fixed_lift hN a ha y hyq
    have hy1 : y = 1 := by rw [← hz, hf z hza, map_one]
    exact Multiplicative.ofAdd.injective (by rw [← hy, hy1, map_one]; rfl)
  let F := inverterFixedSpace β.val
  let m := Module.finrank (ZMod 2) F
  let basis := Module.finBasis (ZMod 2) F
  let w (i : Fin m) : V := basis i
  have hwspan : Submodule.span (ZMod 2) (Set.range w) = F := by
    change Submodule.span (ZMod 2) (Set.range (F.subtype ∘ basis)) = F
    rw [Set.range_comp, Submodule.span_image, basis.span_eq, Submodule.map_top, Submodule.range_subtype]
  let T := Submodule.span (ZMod 2) (Set.range fun i : Fin m × ℕ => (α ^ i.2) (w i.1))
  have hF : F ≤ T := by
    rw [← hwspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨(i, 0), rfl⟩
  have hFα : F.map α.toLinearMap ≤ T := by
    rw [← hwspan, Submodule.map_span, ← Set.range_comp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨(i, 1), by simp⟩
  have hT : T = ⊤ := top_unique ((fixedSpace_sup_rotation hα hαf β) ▸ sup_le hF hFα)
  have hspan : Submodule.span (ZMod 2) (Set.range (Empty.elim : Empty → V) ∪
      Set.range (fun i : Fin m × ℕ => (α ^ i.2) (w i.1))) = ⊤ := by
    rw [Set.range_eq_empty, Set.empty_union]
    exact hT
  obtain ⟨v, u, _, _, hu, hgen⟩ := exists_frattini_linear_orbit_generating_lifts
    hN a ha e α hcoord (Empty.elim : Empty → V) w (fun i => i.elim) hspan
  have hm := inverterFixedSpace_finrank hα hαf β
  have hd : Module.finrank (ZMod 2) V = d := by simp [V, Module.finrank_fintype_fun_eq_card]
  refine ⟨m, u, hd.symm.trans hm, ?_, ?_⟩
  · intro i
    apply e.injective
    have hbcoord (x : Q) : e (q b x) = Multiplicative.ofAdd (β.val (e x).toAdd) := by
      change e (q b x) = e (q b (e.symm (e x)))
      rw [e.symm_apply_apply]
    rw [hbcoord, hu i]
    exact congrArg Multiplicative.ofAdd (mem_inverterFixedSpace_iff.mp (basis i).property)
  · rw [Set.range_eq_empty, Set.empty_union] at hgen
    exact hgen

/-- Half as many orbit seeds as quotient generators suffice for a fixed-point-free
rotation admitting an involutive Frattini inverter. -/
theorem exists_frattini_orbit_generators_of_fixed_free_dihedral
    {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    (a b : MulAut N) (ha : orderOf a = 3) (hf : ∀ x : N, a x = x → x = 1)
    (hbs : (frattiniQuotientMulAut N b) ^ 2 = 1) (hba : b * a = a⁻¹ * b) :
    ∃ (m : ℕ) (u : Fin m → N), Group.rank N = 2 * m ∧
      Subgroup.closure (Set.range (fun i : Fin 3 × Fin m => (a ^ (i.1 : ℕ)) (u i.2))) = ⊤ := by
  obtain ⟨m, u, hm, _, hu⟩ :=
    exists_frattini_orbit_generators_fixed_mod_of_fixed_free_dihedral hN a b ha hf hbs hba
  exact ⟨m, u, hm, hu⟩

end Erdos1160

/-- info: 'Erdos1160.exists_frattini_orbit_generators_of_fixed_free_dihedral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_frattini_orbit_generators_of_fixed_free_dihedral
