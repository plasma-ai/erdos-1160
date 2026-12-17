module

public import Erdos1160.BinaryLightChiefFactorTail
public import Erdos1160.SolvableCoreHeavyTail

import Mathlib.Tactic.Ring

/-!
# The contribution of solvable groups at large odd parts
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem mul_sum_large_odd_part_solvable_of_dyadic_split {m : ℕ} (P : ℕ → Prop)
    [DecidablePred P]
    (hlight : 128 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ P (n.factorization 2),
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m))
    (hheavy : ∀ a q t : ℕ, a + t = m → 6 ≤ t → Odd q → q ≤ 2 ^ t → ¬ P a →
      128 * 2 ^ (a + t) * gWith (fun G => Group.IsSolvable G) (2 ^ a * q) ≤ g (2 ^ (a + t))) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n,
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 33 ≤ oddPart n
  let SL := S.filter fun n => P (n.factorization 2)
  let SH := S.filter fun n => ¬ P (n.factorization 2)
  let F (n : ℕ) := gWith (fun G => Group.IsSolvable G) n
  have hSL : 128 * (∑ n ∈ SL, F n) ≤ g (2 ^ m) := by
    refine (Nat.mul_le_mul_left 128 (sum_le_sum_of_subset ?_)).trans hlight
    intro n hn
    simp only [SL, S, mem_filter] at hn
    exact mem_filter.mpr ⟨hn.1.1, by omega, hn.2⟩
  have hSH : 128 * (∑ n ∈ SH, F n) ≤ g (2 ^ m) := by
    have hcard : SH.card ≤ 2 ^ m := (card_filter_le _ _).trans
      ((card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _))
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
    calc
      _ = ∑ n ∈ SH, 128 * 2 ^ m * F n := by rw [← mul_sum]; ring
      _ ≤ ∑ _ ∈ SH, g (2 ^ m) := by
        apply sum_le_sum
        intro n hn
        simp only [SH, S, mem_filter, mem_Ico] at hn
        obtain ⟨⟨⟨hn1, hnm⟩, hodd⟩, hregion⟩ := hn
        let a := n.factorization 2
        let q := oddPart n
        let t := m - a
        change ¬ P a at hregion
        change 33 ≤ q at hodd
        have heq : 2 ^ a * q = n := two_pow_mul_oddPart n
        have ha6 : a + 6 ≤ m := by
          have hlt : 2 ^ (a + 5) < 2 ^ m := by
            rw [pow_add]
            exact (Nat.mul_le_mul_left _ (by omega : 2 ^ 5 ≤ q)).trans_lt (heq.symm ▸ hnm)
          have hlt' := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hlt
          omega
        have hat : a + t = m := Nat.add_sub_of_le (by omega)
        have hqt : q ≤ 2 ^ t := by
          have hlt : 2 ^ a * q < 2 ^ a * 2 ^ t := by rw [heq, ← pow_add, hat]; exact hnm
          exact (Nat.lt_of_mul_lt_mul_left hlt).le
        have ht : 6 ≤ t := by dsimp [t]; omega
        have hbound := hheavy a q t hat ht (odd_oddPart (by omega : n ≠ 0)) hqt hregion
        simpa only [hat, heq, F] using hbound
      _ = SH.card * g (2 ^ m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hsplit : (∑ n ∈ SL, F n) + (∑ n ∈ SH, F n) = ∑ n ∈ S, F n :=
    sum_filter_add_sum_filter_not S (fun n => P (n.factorization 2)) F
  change 64 * (∑ n ∈ S, F n) ≤ g (2 ^ m)
  rw [← hsplit, Nat.mul_add]
  omega


/-- The binary-light and binary-heavy estimates each fit a
one-hundred-twenty-eighth of the comparison. -/
theorem mul_sum_large_odd_part_solvable_le {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 98304 ≤ m) (hM : 3 * M ≤ m)
    (hbudget : 128 * C ≤ 2 ^ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n,
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m) := by
  refine mul_sum_large_odd_part_solvable_of_dyadic_split (fun a => 3 * a ≤ 2 * m) ?_ ?_
  · have hlight := mul_sum_binary_light_le_of_chiefFactorEnvelope (by omega : 256 ≤ m)
      (fun n => 2 * gWith (fun G => Group.IsSolvable G) n) (fun n hn _ hq _ => by
        have hqn : oddPart n ≤ n := Nat.ordCompl_le n 2
        exact (Nat.mul_le_mul_left _ (gWith_solvable_le_chiefFactorEnvelope n hn)).trans
          (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)))
    rw [← mul_sum, ← Nat.mul_assoc, show (64 : ℕ) * 2 = 128 by decide] at hlight
    exact hlight
  · intro a q t hat ht hq hqt hheavy
    exact mul_solvable_core_binary_heavy_order_count_le
      hpower (by omega) (by omega) ht (by omega) hq hqt (by rwa [hat])

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_odd_part_solvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_odd_part_solvable_le
