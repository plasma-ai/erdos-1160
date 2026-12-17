module

public import Erdos1160.CoreFreeNormalSolvableHallCount

import all Erdos1160.RelativeBinaryCoreCount

/-!
# Relative counts for groups with a normal solvable odd Hall subgroup in the quotient
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance coreOddHallRelativeCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The quotient by the core of a Sylow two subgroup has a normal solvable
subgroup of the full odd order. -/
def HasNormalSolvableHallInBinaryCoreQuotient (q : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ T : Sylow 2 E, HasNormalSolvable q (FiniteGrp.of (E ⧸ T.normalCore))

private def CoreFreeNormalSolvableHall (q : ℕ) (Q : FiniteGrp.{0}) : Prop :=
  (∀ P : Sylow 2 Q, P.normalCore = ⊥) ∧ HasNormalSolvable q Q

/-- A fixed Sylow two model and an order of the core-free quotient leave
only the odd Hall types, the complement tuples, and the relative actions. -/
private theorem coreOddHall_count_fixed_sylow (A : FiniteGrp.{0}) {a u q : ℕ}
    (hA : Nat.card A = 2 ^ a) (hq : Odd q) (hu : u ≤ a) :
    gWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ u * q ∧
      CoreFreeNormalSolvableHall q Q ∧ HasEpiAndSylowModel A Q E) (2 ^ a * q) ≤
      gWith (fun H => Group.IsSolvable H) q * 2 ^ (a ^ 2) * q ^ (2 * a) := by
  have hfixed (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 2 ^ u * q) (hQhall : CoreFreeNormalSolvableHall q Q) :
      gWith (HasEpiAndSylowModel A Q) (2 ^ a * q) ≤ 2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * (a - u)) :=
    gWith_le_of_fixed_sylow_two_and_normal_solvable_hall_quotient A Q hA hQ hq hu hQhall.2
  have hgroups := count_fixed_sylow_by_restricted_quotient A (CoreFreeNormalSolvableHall q)
    (2 ^ u * q) (2 ^ a * q) _ hfixed
  have hQcount := gWith_coreFree_normal_solvable_hall_le (u := u) hq
  have hbinary : a * u + (a - u) ^ 2 ≤ a ^ 2 := by
    rw [pow_two, pow_two]
    calc
      _ ≤ a * u + a * (a - u) := Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
      _ = _ := by rw [← mul_add, show u + (a - u) = a by omega]
  apply hgroups.trans
  calc
    _ ≤ (gWith (fun H => Group.IsSolvable H) q * q ^ (2 * u)) *
        (2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * (a - u))) := Nat.mul_le_mul_right _ hQcount
    _ = gWith (fun H => Group.IsSolvable H) q * 2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * a) := by
      rw [show 2 * a = 2 * u + 2 * (a - u) by omega, pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hbinary))

/-- Classes with a normal solvable odd Hall subgroup in the binary-core
quotient admit a count by the original Sylow two model and the odd subgroup. -/
theorem gWith_normal_solvable_hall_in_binary_core_le {a q : ℕ} (hq : Odd q) :
    gWith (HasNormalSolvableHallInBinaryCoreQuotient q) (2 ^ a * q) ≤
      (a + 1) * (g (2 ^ a) * gWith (fun H => Group.IsSolvable H) q * 2 ^ (a ^ 2) * q ^ (2 * a)) := by
  classical
  let P (u : Fin (a + 1)) (E : FiniteGrp.{0}) :=
    ∃ A : FiniteGrp.{0}, Nat.card A = 2 ^ a ∧ ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ (u : ℕ) * q ∧
      CoreFreeNormalSolvableHall q Q ∧ HasEpiAndSylowModel A Q E
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q)
      (h : HasNormalSolvableHallInBinaryCoreQuotient q E) : ∃ u, P u E := by
    obtain ⟨T, hHall⟩ := h
    obtain ⟨u, hua, hQ, _⟩ := exists_card_sylow_core_quotient T hE hq.not_two_dvd_nat
    have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hE hq.not_two_dvd_nat).1
    let Q := FiniteGrp.of (E ⧸ T.normalCore)
    have hQcore (U : Sylow 2 Q) : U.normalCore = ⊥ :=
      @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ T U.normalCore
        U.toSubgroup.normalCore_normal (U.isPGroup'.to_le U.normalCore_le)
    exact ⟨⟨u, Nat.lt_succ_of_le hua⟩, FiniteGrp.of T, hT, Q, hQ, ⟨hQcore, hHall⟩,
      QuotientGroup.mk' T.normalCore, QuotientGroup.mk'_surjective _, T, ⟨MulEquiv.refl _⟩⟩
  let B := gWith (fun H => Group.IsSolvable H) q * 2 ^ (a ^ 2) * q ^ (2 * a)
  have hcount (u : Fin (a + 1)) : gWith (P u) (2 ^ a * q) ≤ g (2 ^ a) * B := by
    apply gWith_by_kernel_le
    · rintro A A' E e ⟨Q, hQ, hcore, f, hf, T, ⟨j⟩⟩
      exact ⟨Q, hQ, hcore, f, hf, T, ⟨e.trans j⟩⟩
    · intro A hA
      exact coreOddHall_count_fixed_sylow A hA hq (Nat.le_of_lt_succ u.isLt)
  apply (Higman.gWith_le_sum_of_order_cover P hcover).trans
  refine (sum_le_sum (fun u _ => hcount u)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_id]
  dsimp [B]
  ring

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_solvable_hall_in_binary_core_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_solvable_hall_in_binary_core_le
