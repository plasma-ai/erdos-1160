module

public import Erdos1160.SolvableChiefFactorEnvelope
public import Mathlib.Data.Nat.Log

import all Erdos1160.RelativeBinaryCoreCount
import Erdos1160.SolvableBinaryCoreLogBound
import Erdos1160.SolvableOddHall

/-!
# Solvable group counts relative to their binary cores
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance solvableBinaryCoreHallCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Count solvable groups by the original Sylow two group, the chief-factor
envelope for the binary-core quotient, and its solvable odd Hall action. -/
theorem gWith_solvable_le_relative_binary_core_hall {a q : ℕ} (hq : Odd q) :
    gWith (fun E => Group.IsSolvable E) (2 ^ a * q) ≤ g (2 ^ a) *
      ∑ u ∈ range (min a (Nat.log 2 (q ^ 2)) + 1),
        chiefFactorEnvelope (2 ^ u * q) *
          (2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * (a - u))) := by
  classical
  let B (u : ℕ) := chiefFactorEnvelope (2 ^ u * q) *
    (2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * (a - u)))
  let P (u : Fin (min a (Nat.log 2 (q ^ 2)) + 1)) (E : FiniteGrp.{0}) :=
    ∃ A : FiniteGrp.{0}, Nat.card A = 2 ^ a ∧ ∃ Q : FiniteGrp.{0},
      Nat.card Q = 2 ^ (u : ℕ) * q ∧ Group.IsSolvable Q ∧ HasEpiAndSylowModel A Q E
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q)
      (hsolv : Group.IsSolvable E) : ∃ u, P u E := by
    let : Group.IsSolvable E := hsolv
    let T : Sylow 2 E := default
    obtain ⟨u, hua, hQ, _⟩ := exists_card_sylow_core_quotient T hE hq.not_two_dvd_nat
    have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hE hq.not_two_dvd_nat).1
    let Q := FiniteGrp.of (E ⧸ T.normalCore)
    let : Group.IsSolvable Q := inferInstanceAs (Group.IsSolvable (E ⧸ T.normalCore))
    have hQcore (U : Sylow 2 Q) : U.normalCore = ⊥ :=
      @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ T U.normalCore
        U.toSubgroup.normalCore_normal (U.isPGroup'.to_le U.normalCore_le)
    have hu := sylow_two_exponent_le_log_sq_of_solvable_coreFree (Q := Q) hQ hq hQcore
    exact ⟨⟨u, Nat.lt_succ_of_le (le_min hua hu)⟩, FiniteGrp.of T, hT, Q, hQ, inferInstance,
      QuotientGroup.mk' T.normalCore, QuotientGroup.mk'_surjective _, T, ⟨MulEquiv.refl _⟩⟩
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hq)
  have hcount (u : Fin (min a (Nat.log 2 (q ^ 2)) + 1)) :
      gWith (P u) (2 ^ a * q) ≤ g (2 ^ a) * B u := by
    apply gWith_by_kernel_le
    · rintro A A' E e ⟨Q, hQ, hsolv, f, hf, T, ⟨j⟩⟩
      exact ⟨Q, hQ, hsolv, f, hf, T, ⟨e.trans j⟩⟩
    · intro A hA
      have hu : (u : ℕ) ≤ a := (Nat.le_of_lt_succ u.isLt).trans (min_le_left _ _)
      have hfixed (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 2 ^ (u : ℕ) * q)
          (hsolv : Group.IsSolvable Q) :
          gWith (HasEpiAndSylowModel A Q) (2 ^ a * q) ≤
            2 ^ (a * (u : ℕ) + (a - (u : ℕ)) ^ 2) * q ^ (2 * (a - (u : ℕ))) := by
        let : Group.IsSolvable Q := hsolv
        obtain ⟨H, hH⟩ := exists_odd_hall_of_solvable (G := Q)
        rw [hQ, oddPart, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hq.not_two_dvd_nat] at hH
        exact gWith_le_of_fixed_sylow_two_and_solvable_hall_quotient A Q hA hQ hq hu H hH
      have hgroups := count_fixed_sylow_by_restricted_quotient A (fun Q => Group.IsSolvable Q)
        (2 ^ (u : ℕ) * q) (2 ^ a * q) _ hfixed
      exact hgroups.trans (Nat.mul_le_mul_right _
        (gWith_solvable_le_chiefFactorEnvelope _ (Nat.mul_pos (pow_pos (by decide) _) hqpos)))
  apply (Higman.gWith_le_sum_of_order_cover P hcover).trans
  refine (sum_le_sum (fun u _ => hcount u)).trans_eq ?_
  rw [← mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range B (min a (Nat.log 2 (q ^ 2)) + 1)

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_le_relative_binary_core_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_le_relative_binary_core_hall
