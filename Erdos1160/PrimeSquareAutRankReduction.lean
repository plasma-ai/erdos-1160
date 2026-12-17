module

public import Erdos1160.GroupExtensionRank
public import Erdos1160.PrimeCubeQuotient
public import Erdos1160.PrimeMatrixActionCount
public import Erdos1160.PrimeSquareAutOrder
public import Mathlib.GroupTheory.Rank
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Automorphism subgroup ranks at odd prime-square order
-/

@[expose] public section

namespace Erdos1160

variable {H : Type*} [Group H]

local instance primeSquareAutRankPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The automorphism group of a cyclic group of odd prime-square order is cyclic. -/
theorem isCyclic_mulAut_of_cyclic_prime_square [IsCyclic H] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hH : Nat.card H = p ^ 2) : IsCyclic (MulAut H) := by
  let : IsCyclic (ZMod (Nat.card H))ˣ := by
    rw [hH]
    exact ZMod.isCyclic_units_of_prime_pow p Fact.out hp2 2
  let e := IsCyclic.mulAutMulEquiv H
  exact isCyclic_of_injective e.toMonoidHom e.injective

variable [Finite H]

local instance primeSquareAutRankFiniteMulAut : Finite (MulAut H) :=
  Finite.of_injective (fun f : MulAut H => (f : H → H)) DFunLike.coe_injective

/-- A Sylow two-subgroup of the automorphism group of a cyclic group of
odd prime-square order has order dividing `p - 1`. -/
theorem card_sylow_two_mulAut_cyclic_prime_square_dvd [IsCyclic H] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hH : Nat.card H = p ^ 2) (S : Sylow 2 (MulAut H)) :
    Nat.card S ∣ p - 1 := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (MulAut H) = p * (p - 1) := by
    rw [IsCyclic.card_mulAut, hH, Nat.totient_prime_pow_succ hp 1, pow_one]
  obtain ⟨a, hS⟩ := S.isPGroup'.exists_card_eq
  have hcop : (Nat.card S).Coprime p := hS ▸
    (Nat.prime_two.coprime_iff_not_dvd.mpr (hp.odd_of_ne_two hp2).not_two_dvd_nat).pow_left a
  exact hcop.dvd_of_dvd_mul_left (hcard ▸ S.toSubgroup.card_subgroup_dvd_card)

/-- Every subgroup of the automorphism group of a cyclic group of odd
prime-square order has rank at most one. -/
theorem rank_subgroup_mulAut_cyclic_prime_square_le_one [IsCyclic H]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hH : Nat.card H = p ^ 2)
    (T : Subgroup (MulAut H)) : Group.rank T ≤ 1 := by
  let : IsCyclic (MulAut H) := isCyclic_mulAut_of_cyclic_prime_square hp2 hH
  let : IsCyclic T := isCyclic_of_injective T.subtype T.subtype_injective
  exact rank_le_one_of_isCyclic

/-- The rank bound for 2-subgroups of the automorphism group of an odd
prime-square group reduces to the corresponding rank bound in the plane. -/
theorem rank_two_pgroup_mulAut_prime_square_le_of_gl_two {p d : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hH : Nat.card H = p ^ 2) (hd : 1 ≤ d)
    (hGL : ∀ T : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
      IsPGroup 2 T → Group.rank T ≤ d)
    (T : Subgroup (MulAut H)) (hT : IsPGroup 2 T) : Group.rank T ≤ d := by
  let K := Fin (Nat.card H)
  let eK := Finite.equivFin H
  let groupK := eK.symm.group
  let : Mul K := eK.symm.mul
  let f := eK.symm.mulEquiv.symm
  have hK : Nat.card K = p ^ 2 := (Nat.card_fin _).trans hH
  rcases @mulEquiv_prime_square_models K groupK inferInstance p Fact.out hK with hc | he
  · obtain ⟨e⟩ := hc
    have : IsCyclic H := (f.trans e).isCyclic.mpr inferInstance
    exact (rank_subgroup_mulAut_cyclic_prime_square_le_one hp2 hH T).trans hd
  · obtain ⟨e⟩ := he
    let c := AddEquiv.toMultiplicative ((LinearEquiv.finTwoArrow (ZMod p) (ZMod p)).symm.toAddEquiv)
    let a := (MulAut.congr (f.trans (e.trans c))).trans (primeCoordinateMulAutEquivGL p 2)
    let D := T.map a.toMonoidHom
    let eD : T ≃* D := T.equivMapOfInjective a.toMonoidHom a.injective
    exact (Group.rank_congr eD).trans_le (hGL D (hT.map a.toMonoidHom))

/-- A Sylow two-subgroup of the automorphism group at prime-square order
has order dividing that of a Sylow two-subgroup of the linear group. -/
theorem card_sylow_two_mulAut_prime_square_dvd_card_gl_two {p : ℕ} [Fact p.Prime]
    (hH : Nat.card H = p ^ 2) (S : Sylow 2 (MulAut H))
    (T : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) :
    Nat.card S ∣ Nat.card T := by
  let K := Fin (Nat.card H)
  let eK := Finite.equivFin H
  let : Group K := eK.symm.group
  let : Mul K := eK.symm.mul
  let f : H ≃* K := eK.symm.mulEquiv.symm
  have hK : Nat.card K = p ^ 2 := (Nat.card_fin _).trans hH
  let a : MulAut H ≃* MulAut K := MulAut.congr f
  let S' : Sylow 2 (MulAut K) := S.mapSurjective (f := a.toMonoidHom) a.surjective
  have hS : Nat.card S = Nat.card S' :=
    Nat.card_congr (S.toSubgroup.equivMapOfInjective a.toMonoidHom a.injective).toEquiv
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) =
      (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [Matrix.card_GL_field (𝔽 := ZMod p), ZMod.card, Fin.prod_univ_two]
    simp
  rw [hS, T.card_eq_multiplicity, hGL]
  exact card_sylow_mulAut_prime_square_dvd (Fact.out : p.Prime) hK S'

end Erdos1160

/-- info: 'Erdos1160.isCyclic_mulAut_of_cyclic_prime_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isCyclic_mulAut_of_cyclic_prime_square

/-- info: 'Erdos1160.card_sylow_two_mulAut_cyclic_prime_square_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_cyclic_prime_square_dvd

/-- info: 'Erdos1160.rank_subgroup_mulAut_cyclic_prime_square_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_subgroup_mulAut_cyclic_prime_square_le_one

/-- info: 'Erdos1160.rank_two_pgroup_mulAut_prime_square_le_of_gl_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_pgroup_mulAut_prime_square_le_of_gl_two

/-- info: 'Erdos1160.card_sylow_two_mulAut_prime_square_dvd_card_gl_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_prime_square_dvd_card_gl_two
