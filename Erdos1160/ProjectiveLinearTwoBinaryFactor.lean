module

public import Erdos1160.ProjectiveLinearTwoMarkedTorus
public import Erdos1160.ProjectiveTorusBinaryArithmetic
public import Erdos1160.SquareScalarTorusCycles
import Mathlib.Tactic.Linarith

/-!
# The binary component bound over every finite coefficient field
-/

@[expose] public section

open Equiv MulAction
open scoped MatrixGroups

namespace Erdos1160

/-- For every simple two-dimensional projective special linear group the
binary parts of the inner and outer orders meet the simple-factor bound. -/
theorem projective_linear_two_outer_bounds (F : Type*) [Field F] [Finite F]
    (h4 : 4 ≤ Nat.card F) :
    Nat.card (OuterAutomorphismGroup PSL(2, F)) ≤ Nat.card PSL(2, F) ∧
    2 * ordProj[2] (Nat.card PSL(2, F)) * ordProj[2] (Nat.card (OuterAutomorphismGroup PSL(2, F))) ≤
      oddPart (Nat.card PSL(2, F)) ^ 2 := by
  classical
  let := Fintype.ofFinite F
  let G := PSL(2, F)
  let : Finite (MulAut G) :=
    Finite.of_injective (fun a : MulAut G => (a : G → G)) DFunLike.coe_injective
  let q := Nat.card F
  change 4 ≤ q at h4
  obtain ⟨p, _, f, hp, hf⟩ := FiniteField.card' F
  have hfpos := f.2
  let : Fact p.Prime := ⟨hp⟩
  have hq : q = p ^ (f : ℕ) := (Nat.card_eq_fintype_card (α := F)).trans hf
  obtain ⟨t, ht, hord⟩ := exists_square_generator_order F
  let z := toPermHom Fˣ Fˣ
  let s := z (t ^ 2)
  have hz : Function.Injective z := fun a b h => by
    simpa [z] using congrArg (fun a : Perm Fˣ => a 1) h
  have hS : orderOf s = orderOf (t ^ 2) := orderOf_injective z hz _
  have hK : Fintype.card Fˣ = q - 1 := (Nat.card_eq_fintype_card (α := Fˣ)).symm.trans (Nat.card_units F)
  change orderOf (t ^ 2) = (q - 1) / (q - 1).gcd 2 at hord
  have hsize := card_projective_linear_two_mul_denominator F
  change Nat.card G * (1 + q % 2) = q * (q ^ 2 - 1) at hsize
  have hprod : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have h := Nat.sub_add_cancel (show 1 ≤ q by omega)
    have hs := Nat.sub_add_cancel (show 1 ≤ q ^ 2 by nlinarith [Nat.mul_le_mul_right q h4])
    nlinarith only [h, hs, congrArg (fun n : ℕ => n * (q + 1)) h]
  by_cases h2 : p = 2
  · subst p
    have hfe : 2 ≤ (f : ℕ) := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      exact hq ▸ h4
    have hdiv : 2 ∣ q := hq ▸ dvd_pow_self 2 f.2.ne'
    have hodd : Odd (q - 1) := ⟨(q - 2) / 2, by omega⟩
    have hg : (q - 1).gcd 2 = 1 := hodd.coprime_two_right.gcd_eq_one
    rw [hg, Nat.div_one] at hord
    have hs : Nat.card G = q * (q ^ 2 - 1) := by simpa only [show q % 2 = 0 by omega,
      Nat.add_zero, mul_one] using hsize
    have hN := projective_linear_two_mul_outer_le_torus_normalizer F f.2 hq h4 t ht
      (m := q - 1) (by change (q - 1) * ((q + 1) * q) ≤ Nat.card G; rw [hs, hprod]; exact le_of_eq (by ac_rfl))
    have hcyc := cycleType_regular_mul (t ^ 2) (d := 1) hord (by omega) (by simpa using hK)
    have hu := outer_order_le_of_one_torus_orbit s hK (hS.trans hord) (by simpa [s, z] using hcyc) hN
    constructor
    · apply hu.trans
      rw [hs]
      have htwo : 1 ≤ q ^ 2 - 1 := by
        have h16 : 4 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h4 2
        omega
      exact (Nat.sub_le _ _).trans (by simpa only [mul_one] using Nat.mul_le_mul_left q htwo)
    · refine projective_linear_two_binary_component_of_one_torus_bound hfe ?_ Nat.card_pos ?_
      · simpa only [← hq] using hs
      · simpa only [← hq] using hu
  · have ho : Odd q := hq ▸ (hp.odd_of_ne_two h2).pow
    let m := (q - 1) / 2
    have hqm : q = 2 * m + 1 := by obtain ⟨i, hi⟩ := ho; dsimp [m]; omega
    have hKm : Fintype.card Fˣ = 2 * m := by omega
    have hq5 : 5 ≤ q := by omega
    have hm : 1 < m := by omega
    have hg : (q - 1).gcd 2 = 2 := Nat.gcd_eq_right_iff_dvd.mpr (by omega)
    rw [hg] at hord
    have hs : Nat.card G * 2 = q * (q ^ 2 - 1) := by
      simpa only [show q % 2 = 1 by omega, Nat.reduceAdd] using hsize
    have hN := projective_linear_two_mul_outer_le_torus_normalizer F f.2 hq h4 t ht
      (m := m) (by
        change m * ((q + 1) * q) ≤ Nat.card G
        apply Nat.le_of_mul_le_mul_right (c := 2) _ (by decide)
        rw [hs, hprod, show q - 1 = 2 * m by omega]
        exact le_of_eq (by ac_rfl))
    have hcyc := cycleType_regular_mul (t ^ 2) hord hm hKm
    have hu := outer_order_le_of_two_torus_orbits s hKm (hS.trans hord) (by
      simpa [s, z, Multiset.replicate_succ] using hcyc) hN
    constructor
    · apply hu.trans
      have hsize' : m * ((q + 1) * q) = Nat.card G := by
        apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
        rw [hs, hprod, show q - 1 = 2 * m by omega]
        ac_rfl
      rw [← hsize']
      have hlarge : 2 * m ≤ (q + 1) * q :=
        (show 2 * m ≤ q by omega).trans (by
          simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ q + 1 by omega))
      simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left m hlarge
    · exact projective_linear_two_binary_component_of_two_torus_bound hq5 ho hs Nat.card_pos hu

theorem projective_linear_two_binary_factor (F : Type*) [Field F] [Finite F]
    (h4 : 4 ≤ Nat.card F) :
    2 * ordProj[2] (Nat.card PSL(2, F)) * ordProj[2] (Nat.card (OuterAutomorphismGroup PSL(2, F))) ≤
      oddPart (Nat.card PSL(2, F)) ^ 2 :=
  (projective_linear_two_outer_bounds F h4).2

end Erdos1160

/-- info: 'Erdos1160.projective_linear_two_binary_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.projective_linear_two_binary_factor
