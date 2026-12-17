module

public import Erdos1160.ActualBinaryProfileCoefficient
public import Erdos1160.RelativeDyadicGapCount
public import Erdos1160.RelativeSmallOddArithmetic
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OddParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting affordable actual binary quotient profiles at variable odd part -/

@[expose] public section

open Finset Filter

namespace Erdos1160

private theorem actual_binary_profile_gap {a q t : ℕ} (ha : 256 ≤ a)
    (ht : 165 ≤ t) (hta : t ≤ a) (hs : q.log2 ≤ t) :
    ((a + 2 * a ^ 2 + a ^ 2 * t / 64 + a * (q.log2 + 3) : ℕ) : ℝ) + 2 * ((a + 1 + t : ℕ) : ℝ) ≤
      higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
  apply le_trans _ (higmanExponent_add_relative_gap_ge a t (by omega))
  have hdiv : ((a ^ 2 * t / 64 : ℕ) : ℝ) * 64 ≤ (a : ℝ) ^ 2 * t := by
    exact_mod_cast Nat.div_mul_le_self (a ^ 2 * t) 64
  have has : (a : ℝ) * (q.log2 + 3) ≤ (a : ℝ) * (a + 3) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right (hs.trans hta) 3) (Nat.cast_nonneg _)
  have htR : (165 : ℝ) ≤ t := by exact_mod_cast ht
  have haR : (256 : ℝ) ≤ a := by exact_mod_cast ha
  have htaR : (t : ℝ) ≤ a := by exact_mod_cast hta
  have h₁ := mul_le_mul_of_nonneg_right htR (sq_nonneg (a : ℝ))
  have h₂ := mul_le_mul_of_nonneg_right haR (Nat.cast_nonneg (α := ℝ) a)
  push_cast
  nlinarith only [hdiv, has, htaR, h₁, h₂, haR]

/-- The actual canonical quotient exponent must lie outside this family on a surviving tall row. -/
def AffordableActualBinaryProfile (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let t := m - (a + 1)
  165 ≤ t ∧ t ≤ a ∧ HasBinaryCoreExponentIn (actualBinaryProfileSet a (oddPart n) t) G

/-- The marked groups satisfying the joint odd-part and actual-core cost have vanishing relative count. -/
theorem eventually_mul_sum_actual_binary_profile_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m), gWith (AffordableActualBinaryProfile m n) n) ≤ g (2 ^ m) := by
  classical
  filter_upwards [eventually_ge_atTop (2 * M + L * C + 10000)] with m hm
  let I := Ico 1 (2 ^ m)
  let F (n : ℕ) := gWith (AffordableActualBinaryProfile m n) n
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
      by_cases hrow : 165 ≤ t ∧ t ≤ a
      · obtain ⟨ht, hta⟩ := hrow
        have hq := odd_oddPart (by omega : n ≠ 0)
        have he : 2 ^ a * q = n := two_pow_mul_oddPart n
        have hstep : a + q.log2 < m := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          rw [pow_add]
          exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq he).trans_lt hnm
        have hs : q.log2 ≤ t := by dsimp [t]; omega
        have hmt : a + 1 + t = m := by dsimp [t]; omega
        have hg : F n ≤ gWith (HasBinaryCoreExponentIn (actualBinaryProfileSet a q t)) n :=
          Higman.gWith_le_of_order_cover (fun _ _ h => h.2.2)
        have hcount := hg.trans (show gWith (HasBinaryCoreExponentIn (actualBinaryProfileSet a q t)) n ≤ _ from
          he ▸ gWith_actual_binary_profile_le (a := a) (t := t) hq)
        apply class_count_le_of_relative_dyadic_gap hpower (by omega : M ≤ a + 1) (by omega)
          ((by omega : L * C ≤ m).trans (Nat.lt_two_pow_self (n := m)).le) hcount
        simpa only [hmt] using actual_binary_profile_gap (q := q) (by omega : 256 ≤ a) ht hta hs
      · have hzero : F n = 0 := by
          have hc (G : FiniteGrp.{0}) : ¬ AffordableActualBinaryProfile m n G := fun h => hrow ⟨h.1,h.2.1⟩
          simp [F, gWith, hc]
        simp [hzero]
    _ = I.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _)

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_actual_binary_profile_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_actual_binary_profile_le
