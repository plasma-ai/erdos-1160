module

public import Mathlib.GroupTheory.Sylow
import all Erdos1160.TernaryFrattini
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Sylow two-subgroups of automorphisms of groups of order 125

The automorphism action on the Frattini quotient is faithful on Sylow two.
The quotient has dimension at most three over the field of order five.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem frattini_five_coordinates {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 5 P) : ∃ d : ℕ,
      Nonempty ((P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod 5)) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let Q := P ⧸ frattini P
  let : CommGroup Q :=
    { (inferInstance : Group Q) with
      mul_comm := by
        intro a b
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) b
        rw [← map_mul, ← map_mul]
        exact QuotientGroup.eq_iff_div_mem.mpr (frattini_mul_div_mem_prime hP x y) }
  let : Module (ZMod 5) (Additive Q) := AddCommGroup.zmodModule fun a => by
    apply Additive.toMul.injective
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (frattini P) a.toMul
    change a.toMul ^ 5 = 1
    rw [← hx, ← map_pow]
    exact QuotientGroup.eq_one_iff _ |>.mpr (frattini_pow_mem_prime hP x)
  let : Module.Finite (ZMod 5) (Additive Q) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 5) (Additive Q)
  exact ⟨_, ⟨AddEquiv.toMultiplicativeRight b.equivFun.toAddEquiv⟩⟩

private def fiveMulAutToLinearEquiv (d : ℕ) :
    MulAut (Multiplicative (Fin d → ZMod 5)) →* ((Fin d → ZMod 5) ≃ₗ[ZMod 5] (Fin d → ZMod 5)) where
  toFun a :=
    { AddEquiv.toMultiplicative.symm a with
      map_smul' := ZMod.map_smul (AddEquiv.toMultiplicative.symm a) }
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

private theorem fiveMulAutToLinearEquiv_injective (d : ℕ) :
    Function.Injective (fiveMulAutToLinearEquiv d) := by
  intro a b h
  apply MulEquiv.ext
  intro x
  exact Multiplicative.toAdd.injective (LinearEquiv.congr_fun h x.toAdd)

private theorem not_dvd_gl_five_of_dim_le_three (d : ℕ) (hd : d ≤ 3) :
    ¬ 256 ∣ Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod 5)) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [Matrix.card_GL_field (𝔽 := ZMod 5), ZMod.card]
  interval_cases d <;> norm_num [Fin.prod_univ_three]

/-- A Sylow two-subgroup of the automorphism group of a group of order 125
has order at most 128. -/
theorem card_sylow_two_mulAut_order_one_hundred_twenty_five_le {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 125) (S : Sylow 2 (MulAut P)) : Nat.card S ≤ 128 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Finite (MulAut P) :=
    Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  have hp : IsPGroup 5 P := IsPGroup.of_card (n := 3) hP
  obtain ⟨d, ⟨e⟩⟩ := frattini_five_coordinates hp
  have hc : Nat.card (P ⧸ frattini P) = 5 ^ d := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin d → ZMod 5) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hdvd := (frattini P).card_quotient_dvd_card
  rw [hc, hP] at hdvd
  have hd : d ≤ 3 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 5)).mp hdvd
  let V := Fin d → ZMod 5
  let g := (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ZMod 5)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 5) V)
  let v := g.symm.toMonoidHom.comp
    ((fiveMulAutToLinearEquiv d).comp (MulAut.congr e).toMonoidHom)
  have hv : Function.Injective v := g.symm.injective.comp
    ((fiveMulAutToLinearEquiv_injective d).comp (MulAut.congr e).injective)
  let q := frattiniQuotientMulAut P
  have hq : Function.Injective (q.domRestrict S.toSubgroup) := by
    rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
    exact IsPGroup.disjoint_of_ne 5 2 (by decide) _ _
      (isPGroup_ker_frattiniQuotientMulAut P hp) S.isPGroup'
  have hs := Subgroup.card_dvd_of_injective
    (v.comp (q.domRestrict S.toSubgroup)) (hv.comp hq)
  obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
  have hkLe : k ≤ 7 := by
    by_contra! h
    have hkDvd : 256 ∣ Nat.card S := hk ▸ pow_dvd_pow 2 (show 8 ≤ k by omega)
    exact not_dvd_gl_five_of_dim_le_three d hd (hkDvd.trans hs)
  rw [hk]
  exact Nat.pow_le_pow_right (by decide) hkLe

/-- info: 'Erdos1160.card_sylow_two_mulAut_order_one_hundred_twenty_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_sylow_two_mulAut_order_one_hundred_twenty_five_le

end Erdos1160
