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

/-- The Frattini quotient of a finite p-group has vector coordinates over the prime field. -/
theorem frattini_prime_coordinates {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) : ∃ d : ℕ, Nonempty ((P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod p)) := by
  let Q := P ⧸ frattini P
  let : CommGroup Q :=
    { (inferInstance : Group Q) with
      mul_comm := by
        intro a b
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) b
        rw [← map_mul, ← map_mul]
        exact QuotientGroup.eq_iff_div_mem.mpr (frattini_mul_div_mem_prime hP x y) }
  let : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule fun a => by
    apply Additive.toMul.injective
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (frattini P) a.toMul
    change a.toMul ^ p = 1
    rw [← hx, ← map_pow]
    exact QuotientGroup.eq_one_iff _ |>.mpr (frattini_pow_mem_prime hP x)
  let I := Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive Q)
  let fI : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin (@Fintype.card I fI) := @Fintype.equivFin I fI
  let b₀ : Module.Basis I (ZMod p) (Additive Q) := Module.Basis.ofVectorSpace _ _
  let b := b₀.reindex e
  exact ⟨_, ⟨AddEquiv.toMultiplicativeRight b.equivFun.toAddEquiv⟩⟩

private def primeMulAutToLinearEquiv (p d : ℕ) [Fact p.Prime] :
    MulAut (Multiplicative (Fin d → ZMod p)) →* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) where
  toFun a :=
    { AddEquiv.toMultiplicative.symm a with
      map_smul' := ZMod.map_smul (AddEquiv.toMultiplicative.symm a) }
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

private theorem primeMulAutToLinearEquiv_injective (p d : ℕ) [Fact p.Prime] :
    Function.Injective (primeMulAutToLinearEquiv p d) := by
  intro a b h
  apply MulEquiv.ext
  intro x
  exact Multiplicative.toAdd.injective (LinearEquiv.congr_fun h x.toAdd)

/-- A Sylow two-subgroup of the automorphism group of an odd p-group embeds in a
Sylow two-subgroup of the general linear group over the prime field on its Frattini quotient. -/
theorem frattini_odd_sylow_two_gl_embedding {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hp2 : p ≠ 2) (hP : IsPGroup p P) (S : Sylow 2 (MulAut P)) {d : ℕ}
    (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod p)) :
    ∃ T : Sylow 2 (Matrix.GeneralLinearGroup (Fin d) (ZMod p)),
      ∃ f : S →* T, Function.Injective f := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut P) := Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  let V := Fin d → ZMod p
  let g := (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ZMod p)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V)
  let v := g.symm.toMonoidHom.comp
    ((primeMulAutToLinearEquiv p d).comp (MulAut.congr e).toMonoidHom)
  have hv : Function.Injective v := g.symm.injective.comp
    ((primeMulAutToLinearEquiv_injective p d).comp (MulAut.congr e).injective)
  let q := frattiniQuotientMulAut P
  have hq : Function.Injective (q.domRestrict S.toSubgroup) := by
    rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
    exact IsPGroup.disjoint_of_ne p 2 hp2 _ _
      (isPGroup_ker_frattiniQuotientMulAut P hP) S.isPGroup'
  let l := v.comp q
  obtain ⟨T, hT⟩ := (S.isPGroup'.map l).exists_le_sylow
  let f : S →* T := (l.domRestrict S.toSubgroup).codRestrict T
    (fun x => hT (Subgroup.mem_map_of_mem l x.property))
  refine ⟨T, f, fun a b h => hq (hv ?_)⟩
  exact congrArg (fun x : T => (x : Matrix.GeneralLinearGroup (Fin d) (ZMod p))) h

/-- The size of the prime-field coordinate group divides the order of the original group. -/
theorem prime_frattini_dimension_dvd_card {p d : ℕ} [Fact p.Prime] {P : Type*} [Group P]
    [Finite P] (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod p)) :
    p ^ d ∣ Nat.card P := by
  have hc : Nat.card (P ⧸ frattini P) = p ^ d := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin d → ZMod p) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  exact hc ▸ (frattini P).card_quotient_dvd_card

end Erdos1160

/-- info: 'Erdos1160.frattini_prime_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_prime_coordinates

/-- info: 'Erdos1160.frattini_odd_sylow_two_gl_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_odd_sylow_two_gl_embedding
