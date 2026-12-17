module

public import Erdos1160.PairedPrimeTraceRestriction
public import Erdos1160.CharacterClassMultiplication
import Erdos1160.External.Burnside.CharacterArith

@[expose] public section

open Finset

namespace Erdos1160.PairedPrime

/-- A constant Fourier column on the nonidentity powers projects to the
same constant against the difference of the zero and first multiplicities. -/
theorem weight_of_constant_character_column {G : Type*} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (x : G) (m : Irr G → ZMod p → ℕ)
    (hm : ∀ χ a, χ (x ^ a.val) = ∑ j, (m χ j : ℂ) * phase j a)
    (F : Irr G → ℂ) (s : ℂ) (hs : ∀ a : ZMod p, a ≠ 0 → ∑ χ, F χ * χ (x ^ a.val) = s) :
    ∑ χ, F χ * (((m χ 0 : ℤ) - m χ 1 : ℤ) : ℂ) = s := by
  classical
  let T (χ : Irr G) (a : ZMod p) := χ (x ^ a.val)
  have hv (χ) := difference_coefficient (T χ) (m χ) (hm χ) (1 : ZMod p)
  have hsum : ∑ a : ZMod p, difference (-1) a = (p : ℂ) := by
    simp [difference, sum_sub_distrib, sum_phase]
  have h : ∑ χ, F χ * ∑ a, difference (-1) a * T χ a = (p : ℂ) * s := by
    simp_rw [mul_sum]
    rw [sum_comm,← hsum,Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    by_cases ha : a = 0
    · simp [ha]
    · rw [← hs a ha,mul_sum]
      exact sum_congr rfl fun χ _ => by dsimp [T]; ring
  simp_rw [hv] at h
  apply mul_left_cancel₀ (show (p : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [← h,mul_sum]
  exact sum_congr rfl fun χ _ => by push_cast; ring

/-- The class square on an element whose character column is real,
normalized by the centralizer order of the two equal factors. -/
theorem class_square_real_column {G : Type*} [Group G] [Fintype G] (t x : G)
    (hreal : ∀ χ : Irr G, starRingEnd ℂ (χ x) = χ x) :
    ∑ χ : Irr G, ((Nat.card G : ℂ) * χ t ^ 2 / χ 1) * χ x =
      (MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x) : ℂ) *
        (Nat.card (Subgroup.centralizer ({t} : Set G)) : ℂ) ^ 2 := by
  classical
  let n := Nat.card G
  let c := Nat.card (Subgroup.centralizer ({t} : Set G))
  let a := Nat.card (ConjClasses.mk t).carrier
  let k := MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hac : (a : ℂ) * c = n := by exact_mod_cast ConjClasses.nat_card_carrier_mul_card_centralizer t
  have hout (χ : Irr G) (g : G) : χ (ConjClasses.mk g).out = χ g :=
    χ.toClassFunction.apply_eq_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk g).out_eq)
  have h := classMulCoeff_character_formula (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x)
  simp_rw [hout,hreal] at h
  let f (χ : Irr G) := χ t * χ t * χ x / χ 1
  change (n : ℂ) * k = (a : ℂ) * a * ∑ χ, f χ at h
  have hscale : (n : ℂ) * ∑ χ, f χ = (k : ℂ) * c ^ 2 := by
    apply mul_left_cancel₀ hn
    calc
      (n : ℂ) * ((n : ℂ) * ∑ χ, f χ) = ((a : ℂ) * a * ∑ χ, f χ) * (c : ℂ) ^ 2 := by
        rw [← hac]
        ring
      _ = (n : ℂ) * ((k : ℂ) * c ^ 2) := by rw [← h]; ring
  rw [← hscale,mul_sum]
  exact sum_congr rfl fun χ _ => by dsimp [n,f]; ring

end Erdos1160.PairedPrime
