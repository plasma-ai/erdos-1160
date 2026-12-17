module

public import Erdos1160.OddCenterWeightedCensus
public import Erdos1160.BinaryCoreMixedActionTail
import all Erdos1160.BinaryLinearCoreTail
import all Erdos1160.VariableOddBinaryLightTail
import Erdos1160.RelativeSmallOddArithmetic
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Ring

/-! # The relative dyadic count for paid odd abelian centralizer extensions -/

@[expose] public section

open Finset Filter
namespace Erdos1160

theorem gWith_binary_core_oddCenterAllowance_le {a q b : ℕ} (hq : Odd q) (F : ℕ → ℕ → ℕ)
    (hF : ∑ k ∈ q.divisors, gWith IsAbelian k * ∑ c ∈ range (b+1), 2 ^ c * F k c ≤ 2 ^ b) :
    gWith (HasBinaryCoreTerminalIn (HasOddCenterAllowance a q b F)) (2 ^ a * q) ≤
      g (2 ^ a) * 2 ^ (2 * a + b + a ^ 2 + a * (q.log2 + 3)) := by
  have hc (u : ℕ) : gWith (HasOddCenterAllowance a q b F) (2 ^ u * q) ≤ 2 ^ (a+b) :=
    (gWith_oddCenterAllowance_le F (dvd_mul_left q (2 ^ u))).trans ((Nat.mul_le_mul_left (2 ^ a) hF).trans_eq (pow_add ..).symm)
  apply (gWith_binary_core_terminal_le_of_sized_census hq _ (fun u _ => hc u)).trans
  apply Nat.mul_le_mul_left
  have hi : min a q + 1 ≤ 2 ^ a := (Nat.add_le_add_right (min_le_left _ _) 1).trans (Nat.lt_two_pow_self (n := a))
  have hq' : 3 * q ≤ 2 ^ (q.log2 + 3) := by
    rw [show q.log2 + 3 = (q.log2 + 1) + 2 by omega,pow_add,mul_comm (2 ^ (q.log2 + 1))]
    exact Nat.mul_le_mul (by decide) (Nat.lt_log2_self (n := q)).le
  have hp := Nat.pow_le_pow_left hq' a
  rw [← pow_mul,Nat.mul_comm (q.log2 + 3)] at hp
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hp)).trans_eq
  simp only [← pow_add]
  congr 1
  omega

def OddCenterExtensionClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let t := m - (a+1)
  let b := binaryCoreMatrixBudget a t
  let q := oddPart n
  256 ≤ t ∧ HasBinaryCoreTerminalIn (HasOddCenterAllowance a q b (oddCenterFiberAllowance q b)) G

theorem eventually_mul_sum_odd_center_extensions_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m), gWith (OddCenterExtensionClass m n) n) ≤ g (2 ^ m) := by
  classical
  obtain ⟨C', hpower'⟩ := exists_powerUpperBound_zero hpower
  filter_upwards [eventually_ge_atTop (L * C' + 7)] with m hm
  let I := Ico 1 (2 ^ m)
  let F (n : ℕ) := gWith (OddCenterExtensionClass m n) n
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ I, L * 2 ^ m * F n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ I, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₁, hnm⟩ := mem_Ico.mp hn
      let a := n.factorization 2
      let q := oddPart n
      let t := m - (a + 1)
      by_cases ht : 256 ≤ t
      · have hq := odd_oddPart (by omega : n ≠ 0)
        have he : 2 ^ a * q = n := two_pow_mul_oddPart n
        have hlt : a + q.log2 < m := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          rw [pow_add]
          exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq he).trans_lt hnm
        have hs : q.log2 ≤ t := by dsimp [t]; omega
        have hmt : a + 1 + t = m := by dsimp [t]; omega
        let budget := binaryCoreMatrixBudget a t
        have hg : F n ≤ gWith (HasBinaryCoreTerminalIn (HasOddCenterAllowance a q budget (oddCenterFiberAllowance q budget))) n :=
          Higman.gWith_le_of_order_cover (fun _ _ h => h.2)
        have hcount := hg.trans (show gWith (HasBinaryCoreTerminalIn (HasOddCenterAllowance a q budget (oddCenterFiberAllowance q budget))) n ≤ _ from
          he ▸ gWith_binary_core_oddCenterAllowance_le (a := a) hq _ (sum_oddCenterFiberAllowance_le q budget))
        apply class_count_le_of_relative_dyadic_gap hpower' (Nat.zero_le _) (by omega)
          ((by omega : L * C' ≤ m).trans (Nat.lt_two_pow_self (n := m)).le) hcount
        simpa only [hmt] using binary_core_matrix_gap (a := a) ht hs
      · have hc (G : FiniteGrp.{0}) : ¬ OddCenterExtensionClass m n G := fun h => ht h.1
        simp [F, gWith, hc]
    _ = I.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _)

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_odd_center_extensions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_odd_center_extensions_le
