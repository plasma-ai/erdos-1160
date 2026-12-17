module

public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.RankTwoGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem frattini_pow_mem_prime {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) (x : P) : x ^ p ∈ frattini P := by
  let : Group.IsNilpotent P := hP.isNilpotent
  rw [frattini, Order.radical, Subgroup.mem_iInf]
  intro M
  rw [Subgroup.mem_iInf]
  intro hM
  let : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hcard : Nat.card (P ⧸ M) = p := hP.isCoatom_iff_index_eq_prime.mp hM
  apply (QuotientGroup.eq_one_iff _).mp
  change (QuotientGroup.mk' M) (x ^ p) = 1
  rw [map_pow, ← hcard]
  exact pow_card_eq_one'

private theorem frattini_mul_div_mem_prime {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) (x y : P) : x * y / (y * x) ∈ frattini P := by
  let : Group.IsNilpotent P := hP.isNilpotent
  rw [frattini, Order.radical, Subgroup.mem_iInf]
  intro M
  rw [Subgroup.mem_iInf]
  intro hM
  let : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hcard : Nat.card (P ⧸ M) = p := hP.isCoatom_iff_index_eq_prime.mp hM
  let : IsCyclic (P ⧸ M) := isCyclic_of_prime_card hcard
  let : CommGroup (P ⧸ M) := IsCyclic.commGroup
  apply (QuotientGroup.eq_one_iff _).mp
  change (QuotientGroup.mk' M) (x * y / (y * x)) = 1
  rw [map_div, map_mul, map_mul, mul_comm ((QuotientGroup.mk' M) x), div_self']

/-- The Frattini quotient of a finite three-group has ternary vector coordinates. -/
theorem frattini_ternary_coordinates {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 3 P) : ∃ d : ℕ, Nonempty ((P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod 3)) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q := P ⧸ frattini P
  let : CommGroup Q :=
    { (inferInstance : Group Q) with
      mul_comm := by
        intro a b
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) b
        rw [← map_mul, ← map_mul]
        exact QuotientGroup.eq_iff_div_mem.mpr (frattini_mul_div_mem_prime hP x y) }
  let : Module (ZMod 3) (Additive Q) := AddCommGroup.zmodModule fun a => by
    apply Additive.toMul.injective
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (frattini P) a.toMul
    change a.toMul ^ 3 = 1
    rw [← hx, ← map_pow]
    exact QuotientGroup.eq_one_iff _ |>.mpr (frattini_pow_mem_prime hP x)
  let : Module.Finite (ZMod 3) (Additive Q) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 3) (Additive Q)
  exact ⟨_, ⟨AddEquiv.toMultiplicativeRight b.equivFun.toAddEquiv⟩⟩

/-- In order twenty-seven the Frattini dimension is at most three. Dimension three
forces the entire group to be the elementary abelian model. -/
theorem order_twenty_seven_frattini_dimension {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 27) {d : ℕ}
    (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod 3)) :
    d ≤ 3 ∧ (d = 3 → Nonempty (P ≃* Multiplicative (Fin 3 → ZMod 3))) := by
  have hc : Nat.card (P ⧸ frattini P) = 3 ^ d := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin d → ZMod 3) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hd := (frattini P).card_quotient_dvd_card
  rw [hc, hP] at hd
  refine ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hd, ?_⟩
  rintro rfl
  let q := QuotientGroup.mk' (frattini P)
  have hq : Function.Bijective q := (Nat.bijective_iff_surjective_and_card q).mpr
    ⟨QuotientGroup.mk'_surjective _, hP.trans hc.symm⟩
  exact ⟨(MulEquiv.ofBijective q hq).trans e⟩

private def ternaryMulAutToLinearEquiv (d : ℕ) :
    MulAut (Multiplicative (Fin d → ZMod 3)) →* ((Fin d → ZMod 3) ≃ₗ[ZMod 3] (Fin d → ZMod 3)) where
  toFun a :=
    { AddEquiv.toMultiplicative.symm a with
      map_smul' := ZMod.map_smul (AddEquiv.toMultiplicative.symm a) }
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

private theorem ternaryMulAutToLinearEquiv_injective (d : ℕ) :
    Function.Injective (ternaryMulAutToLinearEquiv d) := by
  intro a b h
  apply MulEquiv.ext
  intro x
  exact Multiplicative.toAdd.injective (LinearEquiv.congr_fun h x.toAdd)

/-- A Sylow two-subgroup of the automorphism group of a three-group embeds in a
Sylow two-subgroup of the ternary general linear group on its Frattini quotient. -/
theorem frattini_sylow_two_gl_embedding {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 3 P) (S : Sylow 2 (MulAut P)) {d : ℕ}
    (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod 3)) :
    ∃ T : Sylow 2 (Matrix.GeneralLinearGroup (Fin d) (ZMod 3)),
      ∃ f : S →* T, Function.Injective f := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut P) := Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  let V := Fin d → ZMod 3
  let g := (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ZMod 3)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) V)
  let v := g.symm.toMonoidHom.comp
    ((ternaryMulAutToLinearEquiv d).comp (MulAut.congr e).toMonoidHom)
  have hv : Function.Injective v := g.symm.injective.comp
    ((ternaryMulAutToLinearEquiv_injective d).comp (MulAut.congr e).injective)
  let q := frattiniQuotientMulAut P
  have hq : Function.Injective (q.domRestrict S.toSubgroup) := by
    rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
    exact IsPGroup.disjoint_of_ne 3 2 (by decide) _ _
      (isPGroup_ker_frattiniQuotientMulAut P hP) S.isPGroup'
  let l := v.comp q
  obtain ⟨T, hT⟩ := (S.isPGroup'.map l).exists_le_sylow
  let f : S →* T := (l.domRestrict S.toSubgroup).codRestrict T
    (fun x => hT (Subgroup.mem_map_of_mem l x.property))
  refine ⟨T, f, fun a b h => hq (hv ?_)⟩
  exact congrArg (fun x : T => (x : Matrix.GeneralLinearGroup (Fin d) (ZMod 3))) h

end Erdos1160

/-- info: 'Erdos1160.frattini_ternary_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_ternary_coordinates

/-- info: 'Erdos1160.order_twenty_seven_frattini_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_twenty_seven_frattini_dimension

/-- info: 'Erdos1160.frattini_sylow_two_gl_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_sylow_two_gl_embedding
