module

public import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-! # Conjugacy of complements to a normal abelian Hall subgroup -/

public section

open Finset
open scoped BigOperators IsMulCommutative

namespace Erdos1160

/-- Complements to a normal abelian Hall subgroup are conjugate by an element
of that subgroup. The product of the differences between two sections gives
a principal crossed homomorphism after taking a coprime root. -/
theorem exists_conj_map_eq_of_coprime_complements {G : Type*} [Group G] [Finite G]
    (K R S : Subgroup G) [K.Normal] [IsMulCommutative K]
    (hR : K.IsComplement' R) (hS : K.IsComplement' S)
    (hcop : Nat.Coprime (Nat.card K) (Nat.card R)) :
    ∃ w : K, R.map (MulAut.conj (w:G)).toMonoidHom = S := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let e : R ≃* S := hR.symm.QuotientMulEquiv.symm.trans hS.symm.QuotientMulEquiv
  let π := QuotientGroup.mk' K
  have he (x : R) : π (e x : G) = π (x : G) := by
    change hS.symm.QuotientMulEquiv.symm (hS.symm.QuotientMulEquiv _) = _
    exact hS.symm.QuotientMulEquiv.symm_apply_apply _
  let δ (x : R) : K := ⟨(e x : G)*(x : G)⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change π ((e x : G)*(x : G)⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]⟩
  let α (x : R) := MulAut.conjNormal (H := K) (x : G)
  have hδ (x y : R) : δ (x*y) = δ x * α x (δ y) := by
    apply Subtype.ext
    change (e (x*y) : G)*((x:G)*(y:G))⁻¹ =
      ((e x : G)*(x : G)⁻¹) * (α x (δ y) : G)
    rw [map_mul]
    change ((e x:G)*(e y:G))*((x:G)*(y:G))⁻¹ =
      ((e x:G)*(x:G)⁻¹) * ((x:G)*((e y:G)*(y:G)⁻¹)*(x:G)⁻¹)
    group
  let B := ∏ x : R, δ x
  have hprod (x : R) : B = (δ x)^Nat.card R * α x B := by
    calc
      _ = ∏ y : R, δ (x*y) := (Fintype.prod_equiv (Equiv.mulLeft x) _ _ (fun _ => rfl)).symm
      _ = ∏ y : R, δ x * α x (δ y) := Finset.prod_congr rfl fun y _ => hδ x y
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
        rw [show α x B = ∏ y : R, α x (δ y) from map_prod (α x) _ _]
  let w := (powCoprime hcop).symm B
  have hw : w^Nat.card R = B := (powCoprime hcop).apply_symm_apply B
  have hfix (x : R) : δ x * α x w = w := by
    apply (powCoprime hcop).injective
    change (δ x * α x w)^Nat.card R = w^Nat.card R
    rw [mul_pow, ← map_pow, hw, ← hprod]
  have hconj (x : R) : (e x : G) = (w:G)*(x:G)*(w:G)⁻¹ := by
    have h := congrArg (fun k : K => (k:G)) (hfix x)
    change ((e x:G)*(x:G)⁻¹) * ((x:G)*(w:G)*(x:G)⁻¹) = (w:G) at h
    convert congrArg (fun g : G => g*(x:G)*(w:G)⁻¹) h using 1
    group
  refine ⟨w, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hconj (⟨x,hx⟩ : R)]
    exact (e ⟨x,hx⟩).property
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    refine ⟨x,x.property,?_⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hconj, hx]

/-- The ambient normalizer of a coprime complement in a normal preimage
surjects onto the quotient by that preimage. -/
theorem normalizer_sup_eq_top_of_coprime_complement {G : Type*} [Group G] [Finite G]
    (K H : Subgroup G) [K.Normal] [H.Normal] [IsMulCommutative K] (R : Subgroup H)
    (hR : (K.subgroupOf H).IsComplement' R)
    (hcop : Nat.Coprime (Nat.card (K.subgroupOf H)) (Nat.card R)) :
    Subgroup.normalizer (R.map H.subtype : Set G) ⊔ H = ⊤ := by
  let K' := K.subgroupOf H
  refine top_le_iff.mp fun g _ => ?_
  let α := MulAut.conjNormal (H := H) g
  let S := R.map α.toMonoidHom
  have hScard : Nat.card S = Nat.card R := Subgroup.card_map_of_injective α.injective
  have hScop : Nat.Coprime (Nat.card K') (Nat.card S) := hScard.symm ▸ hcop
  have hS : K'.IsComplement' S :=
    Subgroup.isComplement'_of_coprime (hScard.symm ▸ hR.card_mul_card) hScop
  obtain ⟨w,hw⟩ := exists_conj_map_eq_of_coprime_complements K' S R hS hR hScop
  let w₀ : G := ((w : H) : G)
  rw [← inv_mul_cancel_left w₀ g, sup_comm]
  apply Subgroup.mul_mem_sup (H.inv_mem (w : H).property)
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  calc
    _ = (S.map (MulAut.conj (w:H)).toMonoidHom).map H.subtype := by
      dsimp [S]
      simp only [Subgroup.map_map]
      congr 1
      ext x
      change (w₀*g)*(x:G)*(w₀*g)⁻¹ = w₀*(g*(x:G)*g⁻¹)*w₀⁻¹
      group
    _ = _ := congrArg (fun T : Subgroup H => T.map H.subtype) hw

end Erdos1160

/-- info: 'Erdos1160.exists_conj_map_eq_of_coprime_complements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_conj_map_eq_of_coprime_complements

/-- info: 'Erdos1160.normalizer_sup_eq_top_of_coprime_complement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normalizer_sup_eq_top_of_coprime_complement
