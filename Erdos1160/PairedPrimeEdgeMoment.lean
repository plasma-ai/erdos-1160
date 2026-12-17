module

public import Erdos1160.PairedPrimeDegreeGraph
public import Erdos1160.CharacterClassMultiplication

@[expose] public section

open Finset
open scoped Classical

namespace Erdos1160.PairedPrime

/-- A constant weighted character column determines the moment at each signed edge. -/
theorem edge_weight_of_constant_column {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Fintype G] (x : G) (m : Irr G → ZMod p → ℕ)
    (hm : ∀ χ a, χ (x ^ a.val) = ∑ j, (m χ j : ℂ) * phase j a)
    (r : ZMod p) (l b : {χ : Irr G // χ ≠ Irr.one})
    (hone : (m Irr.one 0 : ℤ) - m Irr.one r = 1)
    (hedge : ∀ χ : {χ : Irr G // χ ≠ Irr.one}, (m χ.val 0 : ℤ) - m χ.val r =
      (if l = χ then 1 else 0) - (if b = χ then 1 else 0))
    (F : Irr G → ℂ) (K : ℂ)
    (hc : ∀ a : ZMod p, a ≠ 0 → ∑ χ, F χ * χ (x ^ a.val) = K) :
    F Irr.one + F l.val - F b.val = K := by
  classical
  let T (χ : Irr G) (a : ZMod p) := χ (x ^ a.val)
  let w (χ : Irr G) : ℤ := (m χ 0 : ℤ) - m χ r
  let F' (χ : Irr G) := F χ - if χ = Irr.one then K else 0
  have hz (a : ZMod p) (ha : a ≠ 0) : ∑ χ, F' χ * T χ a = 0 := by
    simp only [F', T, sub_mul, sum_sub_distrib, hc a ha, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true, Irr.one_apply, mul_one, sub_self]
  have h := weight_of_identity_column T F' hz (-r)
  have htrans (χ : Irr G) := difference_coefficient (T χ) (m χ) (hm χ) r
  simp_rw [htrans] at h
  have h' : (p : ℂ) * ∑ χ, F' χ * (w χ : ℂ) = 0 := by
    rw [← h, mul_sum]
    apply sum_congr rfl
    intro χ _
    simp only [w, Int.cast_sub, Int.cast_natCast]
    ring
  have hw := (mul_eq_zero.mp h').resolve_left (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ : Irr G => F' χ * (w χ : ℂ)) Irr.one,
    show w Irr.one = 1 from hone] at hw
  have hd (a : {χ : Irr G // χ ≠ Irr.one}) :
      (∑ χ : {χ : Irr G // χ ≠ Irr.one}, if a = χ then F' χ.val else 0) = F' a.val := by
    rw [sum_eq_single a]
    · simp
    · intro χ _ hχ
      rw [ite_eq_right (Ne.symm hχ)]
    · simp
  change F' Irr.one * (↑(1 : ℤ) : ℂ) +
    (∑ χ : {χ : Irr G // χ ≠ Irr.one}, F' χ.val * (((m χ.val 0 : ℤ) - m χ.val r : ℤ) : ℂ)) = 0 at hw
  simp_rw [hedge, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub, mul_ite] at hw
  simp only [mul_zero, mul_one, sum_sub_distrib, hd] at hw
  simp only [F', ite_true, ite_eq_right l.property, ite_eq_right b.property, sub_zero] at hw
  linear_combination hw

/-- The class-square character moment with its centralizer normalization. -/
theorem class_square_complex_moment {G : Type*} [Group G] [Fintype G] (t z : G) :
    (∑ χ : Irr G, ((Nat.card G : ℂ) * (χ t ^ 2 / χ 1)) * starRingEnd ℂ (χ z)) =
      (MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk z) : ℂ) *
        (Nat.card (Subgroup.centralizer ({t} : Set G)) : ℂ)^2 := by
  classical
  let n := Nat.card G
  let c := Nat.card (Subgroup.centralizer ({t} : Set G))
  let a := Nat.card (ConjClasses.mk t).carrier
  let k := MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk z)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hac : (a : ℂ) * c = n := by exact_mod_cast ConjClasses.nat_card_carrier_mul_card_centralizer t
  have hout (χ : Irr G) (g : G) : χ (ConjClasses.mk g).out = χ g :=
    χ.toClassFunction.apply_eq_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk g).out_eq)
  have h := classMulCoeff_character_formula (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk z)
  simp_rw [hout] at h
  let f (χ : Irr G) := χ t * χ t * starRingEnd ℂ (χ z) / χ 1
  change (n : ℂ) * k = (a : ℂ) * a * ∑ χ, f χ at h
  calc
    _ = (n : ℂ) * ∑ χ, f χ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro χ _
      dsimp [f,n]
      ring
    _ = (k : ℂ) * c ^ 2 := by
      apply mul_left_cancel₀ hn
      calc
        (n : ℂ) * ((n : ℂ) * ∑ χ, f χ) = ((a : ℂ) * a * ∑ χ, f χ) * (c : ℂ)^2 := by rw [← hac]; ring
        _ = (n : ℂ) * ((k : ℂ) * c^2) := by rw [← h]; ring

end Erdos1160.PairedPrime
