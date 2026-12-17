module

public import Erdos1160.TernaryDisplacementQuadraticCover
public import Erdos1160.BinaryTernaryMovingUniform
import Mathlib.Tactic.Group

/-! # Reflections reversing an intrinsic ternary displacement rotation -/

@[expose] public section

namespace Erdos1160

open Subgroup

variable {G : Type*} [Group G] [Finite G]

private theorem eq_one_of_displacementSubgroup_centralizing_frattini_trivial
    (hG : IsPGroup 2 G) (a : MulAut G) (ha3 : a ^ 3 = 1)
    (ha : ∀ x ∈ frattini G, a x = x) (e : MulAut (displacementSubgroup a))
    (he : frattiniQuotientMulAut (displacementSubgroup a) e = 1)
    (hc : Commute e (displacementSubgroupAction a)) : e = 1 := by
  let M := displacementSubgroup a
  let b := displacementSubgroupAction a
  have hcentral := displacementSubgroup_frattini_le_center hG a ha
  have hgen := displacementSubgroupAction_displacementSubgroup_eq_top hG a ha3 ha
  have hcomm (x : M) : e (b x) = b (e x) := DFunLike.congr_fun hc.eq x
  have hhom : e.toMonoidHom = MonoidHom.id M := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨x, rfl⟩
    let t := x⁻¹ * e x
    have ht : t ∈ frattini M := by
      apply (QuotientGroup.eq_one_iff t).mp
      have he' := DFunLike.congr_fun he (QuotientGroup.mk x)
      rw [frattiniQuotientMulAut_apply_mk, MulAut.one_apply] at he'
      change QuotientGroup.mk' (frattini M) (x⁻¹ * e x) = 1
      rw [map_mul, map_inv]
      exact inv_mul_eq_one.mpr he'.symm
    have hbt : b t = t := by
      apply Subtype.ext
      apply ha _ _
      change t ∈ (frattini G).subgroupOf M
      rw [displacementSubgroup_ambient_frattini_eq_frattini hG a ha3 ha]
      exact ht
    have hex : e x = x * t := by simp [t]
    have htC := mem_center_iff.mp (hcentral ht) (x⁻¹ * b x)
    change e (x⁻¹ * b x) = x⁻¹ * b x
    calc
      _ = (x * t)⁻¹ * (b x * t) := by rw [map_mul, map_inv, hcomm, hex, map_mul, hbt]
      _ = t⁻¹ * ((x⁻¹ * b x) * t) := by group
      _ = _ := by rw [htC, inv_mul_cancel_left]
  exact MulEquiv.ext (fun x => DFunLike.congr_fun hhom x)

/-- An intrinsic reflection is determined by its linear action on the moving
Frattini quotient. The resulting bound has no extra factor for Frattini lifts. -/
theorem card_displacementSubgroup_inverters_le_gaussProduct
    (hG : IsPGroup 2 G) (a : MulAut G) (ha3 : a ^ 3 = 1)
    (ha : ∀ x ∈ frattini G, a x = x) {x : ℕ} (hx : Group.rank (displacementSubgroup a) = 2 * x) :
    Nat.card {e : MulAut (displacementSubgroup a) // e ^ 2 = 1 ∧
      e * displacementSubgroupAction a = (displacementSubgroupAction a)⁻¹ * e} ≤
    Higman.gaussProduct (2 * x) x := by
  let M := displacementSubgroup a
  let b := displacementSubgroupAction a
  let V := Fin (2 * x) → ZMod 2
  let q := frattiniQuotientMulAut M
  have hr : Group.rank M = 2 * x := hx
  obtain ⟨e⟩ := frattini_binary_coordinates (hG.to_subgroup M)
  rw [hr] at e
  let f := (binaryMulAutLinearEquiv V).toMonoidHom.comp ((MulAut.congr e).toMonoidHom.comp q)
  let B := f b
  have hB3 : B ^ 3 = 1 := by rw [← map_pow, displacementSubgroupAction_cube a ha3, map_one]
  have hBfree (v : V) (hv : B v = v) : v = 0 := by
    let z := e.symm (Multiplicative.ofAdd v)
    have hg : q b z = z := by
      apply e.injective
      apply Multiplicative.toAdd.injective
      change (e (q b (e.symm (Multiplicative.ofAdd v)))).toAdd = (e (e.symm (Multiplicative.ofAdd v))).toAdd
      rw [e.apply_symm_apply]
      exact hv
    have he := congrArg e (displacementSubgroup_quotient_fixed_eq_one hG a ha3 ha z hg)
    rw [map_one] at he
    exact congrArg Multiplicative.toAdd ((e.apply_symm_apply _).symm.trans he)
  let I := {u : MulAut M // u ^ 2 = 1 ∧ u * b = b⁻¹ * u}
  let code (u : I) : BinaryInverters B := ⟨f u, by rw [← map_pow, u.property.1, map_one], by
    rw [← map_mul, u.property.2, map_mul, map_inv]⟩
  let : Finite (V ≃ₗ[ZMod 2] V) :=
    Finite.of_injective (fun e : V ≃ₗ[ZMod 2] V => (e : V → V)) DFunLike.coe_injective
  refine (Nat.card_le_card_of_injective code ?_).trans
    (card_binary_inverters_le_gaussProduct hB3 hBfree
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))
  intro u v he
  have hq : q (u : MulAut M) = q (v : MulAut M) :=
    (MulAut.congr e).injective ((binaryMulAutLinearEquiv V).injective (congrArg Subtype.val he))
  have hq' : q ((u : MulAut M)⁻¹ * v) = 1 := by rw [map_mul, map_inv, hq, inv_mul_cancel]
  have hswap : b * (u : MulAut M)⁻¹ = (u : MulAut M)⁻¹ * b⁻¹ := by
    calc
      _ = (u : MulAut M)⁻¹ * (u * b) * (u : MulAut M)⁻¹ := by group
      _ = _ := by rw [u.property.2]; group
  have hc : Commute ((u : MulAut M)⁻¹ * v) b := by
    change ((u : MulAut M)⁻¹ * v) * b = b * ((u : MulAut M)⁻¹ * v)
    rw [mul_assoc, v.property.2, ← mul_assoc, ← hswap, mul_assoc]
  have hf := eq_one_of_displacementSubgroup_centralizing_frattini_trivial hG a ha3 ha _ hq' hc
  exact Subtype.ext (inv_mul_eq_one.mp hf)

end Erdos1160

/-- info: 'Erdos1160.card_displacementSubgroup_inverters_le_gaussProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_displacementSubgroup_inverters_le_gaussProduct
