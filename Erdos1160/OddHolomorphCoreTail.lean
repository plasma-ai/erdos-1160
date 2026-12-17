module

public import Erdos1160.OddHolomorphCoreCount
public import Erdos1160.RelativeDyadicGapCount
public import Erdos1160.RelativeSmallOddArithmetic
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OddParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Negligible dyadic mass of canonical quotients inside odd holomorphs -/

@[expose] public section

open Finset Filter

namespace Erdos1160

private theorem odd_holomorph_gap {a s t : ℕ} (ht : 165 ≤ t) (hta : t ≤ a) (hs : s ≤ t + 1)
    (hsa : 64 * s ≤ a) :
    ((a + (s + (s ^ 3 + 2 * s ^ 2) + s * (s + 1) * (a + s)) + (a ^ 2 + a * (s + 2)) : ℕ) : ℝ) +
      2 * ((a + 1 + t : ℕ) : ℝ) ≤ higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
  apply le_trans _ (higmanExponent_add_relative_gap_ge a t (by omega))
  have ha : (165 : ℝ) ≤ a := by exact_mod_cast ht.trans hta
  have h₁ : (s : ℝ) ≤ a := by exact_mod_cast (show s ≤ a by omega)
  have h₂ : (s : ℝ) ≤ 2 * t := by exact_mod_cast (show s ≤ 2 * t by omega)
  have h₃ : (64 : ℝ) * s ≤ a := by exact_mod_cast hsa
  have h₄ : (t : ℝ) ≤ a := by exact_mod_cast hta
  have hc := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (s : ℝ))
  have hc₁ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (s : ℝ) * a by positivity)
  have hc₂ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (a : ℝ))
  have hq₁ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) a)
  have hq₂ := mul_le_mul h₁ h₁ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hq₃ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (165 : ℝ) ≤ t) (sq_nonneg (a : ℝ))
  have hq₄ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) a)
  push_cast
  nlinarith only [ha, h₁, h₄, hc, hc₁, hc₂, hq₁, hq₂, hq₃, hq₄]

/-- On these tall rows the actual quotient by the binary core acts faithfully inside a holomorph of odd order translations. -/
def OddHolomorphCoreClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let q := oddPart n
  let t := m - (a + 1)
  165 ≤ t ∧ t ≤ a ∧ 64 * (q.log2 + 1) ≤ a ∧ HasBinaryCoreTerminalIn (HasOddHolomorphModel q) G

/-- The entire holomorph family has vanishing relative count, with no upper bound on the odd part itself. -/
theorem eventually_mul_sum_odd_holomorph_core_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m), gWith (OddHolomorphCoreClass m n) n) ≤ g (2 ^ m) := by
  classical
  filter_upwards [eventually_ge_atTop (2 * M + L * C + 10000)] with m hm
  let I := Ico 1 (2 ^ m)
  let F (n : ℕ) := gWith (OddHolomorphCoreClass m n) n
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
      by_cases hrow : 165 ≤ t ∧ t ≤ a ∧ 64 * (q.log2 + 1) ≤ a
      · obtain ⟨ht, hta, hsa⟩ := hrow
        have hq := odd_oddPart (by omega : n ≠ 0)
        have he : 2 ^ a * q = n := two_pow_mul_oddPart n
        have hstep : a + q.log2 < m := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          rw [pow_add]
          exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq he).trans_lt hnm
        have hs : q.log2 ≤ t := by dsimp [t]; omega
        have hmt : a + 1 + t = m := by dsimp [t]; omega
        have hg : F n ≤ gWith (HasBinaryCoreTerminalIn (HasOddHolomorphModel q)) n :=
          Higman.gWith_le_of_order_cover (fun _ _ h => h.2.2.2)
        have hcount := hg.trans (show gWith (HasBinaryCoreTerminalIn (HasOddHolomorphModel q)) n ≤ _ from
          he ▸ gWith_binary_core_odd_holomorph_le (a := a) hq)
        apply class_count_le_of_relative_dyadic_gap hpower (by omega : M ≤ a + 1) (by omega)
          ((by omega : L * C ≤ m).trans (Nat.lt_two_pow_self (n := m)).le) hcount
        simpa only [hmt] using odd_holomorph_gap ht hta (Nat.add_le_add_right hs 1) hsa
      · have hzero : F n = 0 := by
          have hc (G : FiniteGrp.{0}) : ¬ OddHolomorphCoreClass m n G := fun h => hrow ⟨h.1, h.2.1, h.2.2.1⟩
          simp [F, gWith, hc]
        simp [hzero]
    _ = I.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [I]; rw [Nat.card_Ico]; exact Nat.sub_le _ _)

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_odd_holomorph_core_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_odd_holomorph_core_le
