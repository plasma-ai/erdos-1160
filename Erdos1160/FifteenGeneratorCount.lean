module

public import Erdos1160.FifteenExtensionReduction
public import Erdos1160.FivePointGenerators
public import Erdos1160.FiveSylowFrattini
public import Erdos1160.FrattiniInvolutiveLiftCount
public import Erdos1160.PrimeGeneratorExtensionCount
import Mathlib.Tactic.Ring

/-!
# Two-generator bounds for nonsolvable groups of odd part fifteen

The five-point quotients require two recorded lift actions. One is
involutive on the Frattini quotient, and the other belongs to a Sylow
5-subgroup of the automorphism group of the kernel.
-/

@[expose] public section

open Equiv

namespace Erdos1160

local instance fifteenGeneratorPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem gWith_five_point_extension_le (n : ℕ) (Q : Type) [Group Q] [Finite Q]
    (hgen : ∃ q : Fin 2 → Q, Subgroup.closure (Set.range q) = ⊤ ∧ orderOf (q 0) = 2 ∧ q 1 ^ 5 = 1)
    (hInv : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ n →
      Nat.card {e : MulAut N // (frattiniQuotientMulAut N e) ^ 2 = 1} ≤
        4 * (n + 1) * 2 ^ (n ^ 2 / 2))
    (hAut : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ n →
      ∀ R : Sylow 5 (MulAut N), Nat.card R ≤ 2 ^ n) :
    gWith (ExtensionOfKernelOrder (2 ^ n) Q) (2 ^ n * Nat.card Q) ≤
      g (2 ^ n) * 2 ^ (n ^ 2 / 2 + (Nat.card Q / 2 + 3) * n + 2) := by
  obtain ⟨q, hq, h0, h5⟩ := hgen
  have hc : (2 ^ n).Coprime 5 := (by decide : Nat.Coprime 2 5).pow_left _
  have h := gWith_extensionOfKernelOrder_le_of_involution_defects Q q hq h0
    h5 hc hInv hAut
  let U := n ^ 2 / 2
  have hA : 4 * (n + 1) * 2 ^ U ≤ 2 ^ (U + n + 2) := by
    calc
      _ ≤ 4 * 2 ^ n * 2 ^ U :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := n)))
      _ = _ := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]; congr 1; omega
  calc
    _ ≤ g (2 ^ n) * (((4 * (n + 1) * 2 ^ U) * 2 ^ n) * (2 ^ n) ^ (Nat.card Q / 2 + 1)) := h
    _ ≤ g (2 ^ n) * ((2 ^ (U + n + 2) * 2 ^ n) * (2 ^ n) ^ (Nat.card Q / 2 + 1)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA))
    _ = _ := by
      rw [← pow_add, ← pow_mul, ← pow_add]
      congr 1
      dsimp [U]
      congr 1
      ring

private theorem gWith_extensionOfKernelOrder_eq_zero_of_ne (Q : Type) [Group Q]
    (k n : ℕ) (hne : n ≠ k * Nat.card Q) :
    gWith (ExtensionOfKernelOrder k Q) n = 0 := by
  have hset : {E : FiniteGrp.{0} | Nat.card E = n ∧ ExtensionOfKernelOrder k Q E} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro E ⟨hE, N, hN, ⟨S⟩⟩
    have h := Nat.card_congr S.normalizedSection.coordinateEquiv
    rw [Nat.card_prod, hN, hE] at h
    exact hne h.symm
  rw [gWith, hset, Set.image_empty, Set.ncard_empty]

/-- The binary involutive action bound and the Sylow 5 bound give
explicit weights for the two five-point quotient counts. -/
private theorem gWith_nonsolvable_two_pow_mul_fifteen_le_involutive_generator_counts {a : ℕ}
    (hInv : ∀ n (N : FiniteGrp.{0}), Nat.card N = 2 ^ n →
      Nat.card {e : MulAut N // (frattiniQuotientMulAut N e) ^ 2 = 1} ≤
        4 * (n + 1) * 2 ^ (n ^ 2 / 2))
    (hAut : ∀ n (N : FiniteGrp.{0}), Nat.card N = 2 ^ n →
      ∀ R : Sylow 5 (MulAut N), Nat.card R ≤ 2 ^ n) :
    gWith (fun E => ¬ Group.IsSolvable E) (2 ^ a * 15) ≤
      g (2 ^ (a - 2)) * 2 ^ ((a - 2) ^ 2 / 2 + 33 * (a - 2) + 2) +
        g (2 ^ (a - 3)) * 2 ^ ((a - 3) ^ 2 / 2 + 63 * (a - 3) + 2) := by
  have hcardA : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hcardS : Nat.card (Perm (Fin 5)) = 120 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hA := gWith_five_point_extension_le (a - 2) (alternatingGroup (Fin 5))
    exists_generators_alternating_five_with_order_two_and_fifth_power (hInv _) (hAut _)
  have hS := gWith_five_point_extension_le (a - 3) (Perm (Fin 5))
    exists_generators_symmetric_five_with_order_two_and_fifth_power (hInv _) (hAut _)
  have hA' :
      gWith (ExtensionOfKernelOrder (2 ^ (a - 2)) (alternatingGroup (Fin 5))) (2 ^ a * 15) ≤
        g (2 ^ (a - 2)) * 2 ^ ((a - 2) ^ 2 / 2 + 33 * (a - 2) + 2) := by
    by_cases ha : 2 ≤ a
    · rwa [hcardA, show 60 = 2 ^ 2 * 15 by decide, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel ha] at hA
    · have hne : 2 ^ a * 15 ≠ 2 ^ (a - 2) * Nat.card (alternatingGroup (Fin 5)) := by
        rw [hcardA]
        interval_cases a <;> decide
      rw [gWith_extensionOfKernelOrder_eq_zero_of_ne _ _ _ hne]
      exact Nat.zero_le _
  have hS' :
      gWith (ExtensionOfKernelOrder (2 ^ (a - 3)) (Perm (Fin 5))) (2 ^ a * 15) ≤
        g (2 ^ (a - 3)) * 2 ^ ((a - 3) ^ 2 / 2 + 63 * (a - 3) + 2) := by
    by_cases ha : 3 ≤ a
    · rwa [hcardS, show 120 = 2 ^ 3 * 15 by decide, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel ha] at hS
    · have hne : 2 ^ a * 15 ≠ 2 ^ (a - 3) * Nat.card (Perm (Fin 5)) := by
        rw [hcardS]
        interval_cases a <;> decide
      rw [gWith_extensionOfKernelOrder_eq_zero_of_ne _ _ _ hne]
      exact Nat.zero_le _
  exact (gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts a).trans (Nat.add_le_add hA' hS')

private theorem card_sylow_five_mulAut_le_two_pow (n : ℕ) (N : FiniteGrp.{0})
    (hN : Nat.card N = 2 ^ n) (R : Sylow 5 (MulAut N)) :
    Nat.card R ≤ 2 ^ n := by
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  have hd := (frattini N).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hP, hN] at hd
  have hr : Group.rank N ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (Nat.le_of_dvd (pow_pos (by decide : 0 < (2 : ℕ)) _) hd)
  exact (card_sylow_five_mulAut_of_isPGroup_two_le hP R).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- The nonsolvable groups with odd part fifteen satisfy separate weighted
bounds for their two five-point quotients. -/
theorem gWith_nonsolvable_two_pow_mul_fifteen_le_involutive_weights (a : ℕ) :
    gWith (fun E => ¬ Group.IsSolvable E) (2 ^ a * 15) ≤
      g (2 ^ (a - 2)) * 2 ^ ((a - 2) ^ 2 / 2 + 33 * (a - 2) + 2) +
        g (2 ^ (a - 3)) * 2 ^ ((a - 3) ^ 2 / 2 + 63 * (a - 3) + 2) :=
  gWith_nonsolvable_two_pow_mul_fifteen_le_involutive_generator_counts
    (fun _ N hN => card_mulAut_frattini_involutive_le_of_card N (IsPGroup.of_card hN) hN)
    card_sylow_five_mulAut_le_two_pow

end Erdos1160

/-- info: 'Erdos1160.gWith_nonsolvable_two_pow_mul_fifteen_le_involutive_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_two_pow_mul_fifteen_le_involutive_weights
