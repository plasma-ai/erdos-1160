module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open Finset

namespace Erdos1160

/-- The automorphisms of an elementary abelian p-group are the invertible
matrices over the prime field on its coordinate space. -/
def primeCoordinateMulAutEquivGL (p d : ℕ) [Fact p.Prime] :
    MulAut (Multiplicative (Fin d → ZMod p)) ≃* Matrix.GeneralLinearGroup (Fin d) (ZMod p) := by
  let V := Fin d → ZMod p
  let f : MulAut (Multiplicative V) ≃* (V ≃ₗ[ZMod p] V) :=
    { toFun := fun a => { AddEquiv.toMultiplicative.symm a with
        map_smul' := ZMod.map_smul (AddEquiv.toMultiplicative.symm a) }
      invFun := fun e => AddEquiv.toMultiplicative e.toAddEquiv
      left_inv := by intro a; ext; rfl
      right_inv := by intro e; ext; rfl
      map_mul' := by intro a b; ext; rfl }
  let g := (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ZMod p)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V)
  exact f.trans g.symm

private theorem factorization_gl_order_field_prime {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (∏ i : Fin d, (p ^ d - p ^ i.val)).factorization p = d.choose 2 := by
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => p ^ d - p ^ i) d]
  rw [Nat.factorization_prod_apply (fun i hi =>
    Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right hp.one_lt (mem_range.mp hi)))]
  rw [Nat.choose_two_right, ← Finset.sum_range_id]
  apply sum_congr rfl
  intro i hi
  have hid := mem_range.mp hi
  have hk : 0 < d - i := by omega
  have hpow := Nat.one_lt_pow hk.ne' hp.one_lt
  have hnd : ¬ p ∣ p ^ (d - i) - 1 := by
    intro h
    apply hp.not_dvd_one
    exact (Nat.dvd_add_iff_right h).2 (by
      rw [Nat.sub_add_cancel hpow.le]
      exact dvd_pow_self p hk.ne')
  have heq : p ^ d - p ^ i = p ^ i * (p ^ (d - i) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hid.le]
  rw [heq, Nat.factorization_mul (pow_pos hp.pos _).ne' (Nat.sub_ne_zero_of_lt hpow),
    Finsupp.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

/-- The defining-prime Sylow subgroup of the coordinate automorphism group
has the order of the unitriangular group. -/
theorem card_sylow_mulAut_prime_coordinates {p d : ℕ} [Fact p.Prime]
    (S : Sylow p (MulAut (Multiplicative (Fin d → ZMod p)))) :
    Nat.card S = p ^ d.choose 2 := by
  rw [S.card_eq_multiplicity, Nat.card_congr (primeCoordinateMulAutEquivGL p d).toEquiv,
    Matrix.card_GL_field (𝔽 := ZMod p) d, ZMod.card, factorization_gl_order_field_prime Fact.out]

/-- All coordinate automorphisms number at most all square matrices. -/
theorem card_mulAut_prime_coordinates_le {p d : ℕ} [Fact p.Prime] :
    Nat.card (MulAut (Multiplicative (Fin d → ZMod p))) ≤ p ^ (d * d) := by
  rw [Nat.card_congr (primeCoordinateMulAutEquivGL p d).toEquiv, Matrix.card_GL_field (𝔽 := ZMod p) d,
    ZMod.card, pow_mul]
  calc
    _ ≤ ∏ _i : Fin d, p ^ d := Finset.prod_le_prod fun _ _ => Nat.sub_le _ _
    _ = _ := by simp

end Erdos1160

/-- info: 'Erdos1160.card_sylow_mulAut_prime_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_mulAut_prime_coordinates
