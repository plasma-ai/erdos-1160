module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.Hypotheses
public import Erdos1160.RestrictedKernelCount

import all Erdos1160.TwoGroupExtremeRanks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extensions over a high-rank binary core
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Count the binary kernel classes whose rank is at least five sixths of
logarithm base two of their order. -/
theorem high_rank_two_group_classes_le (r : ℕ) :
    (gWith (fun N => 5 * r ≤ 6 * Group.rank N) (2 ^ r) : ℝ) ≤
      (2 : ℝ) ^ (5 / 72 * (r : ℝ) ^ 3 + 3 * r) := by
  classical
  let I := {d : Fin (r + 1) // 5 * r ≤ 6 * d.val}
  let C (d : I) := classesWith (fun N => Group.rank N = d.1.val) (2 ^ r)
  let _ (d : I) : Finite (C d) := (classesWith_finite _ _).to_subtype
  let code (k : (d : I) × C d) := k.2.val
  have hcover : classesWith (fun N => 5 * r ≤ 6 * Group.rank N) (2 ^ r) ⊆ Set.range code := by
    rintro _ ⟨N, ⟨hN, hRank⟩, rfl⟩
    let d : I := ⟨⟨Group.rank N, Nat.lt_succ_of_le (rank_le_of_card_two_pow N hN)⟩, hRank⟩
    exact ⟨⟨d, ⟨cls N, N, ⟨hN, rfl⟩, rfl⟩⟩, rfl⟩
  have htotal : gWith (fun N => 5 * r ≤ 6 * Group.rank N) (2 ^ r) ≤
      Nat.card ((d : I) × C d) :=
    (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
      (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)
  let _ : Fintype I := Fintype.ofFinite I
  have hI : Fintype.card I ≤ r + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (r + 1)]
    exact Finite.card_subtype_le _
  let B := (2 : ℝ) ^ (5 / 72 * (r : ℝ) ^ 3 + 2 * r)
  have hC (d : I) : (Nat.card (C d) : ℝ) ≤ B := by
    have hd : d.1.val + (r - d.1.val) = r :=
      Nat.add_sub_of_le (Nat.le_of_lt_succ d.1.isLt)
    exact rank_count_extreme_le hd (Or.inr d.2)
  calc
    _ ≤ (Nat.card ((d : I) × C d) : ℝ) := by exact_mod_cast htotal
    _ = ∑ d : I, (Nat.card (C d) : ℝ) := by rw [Nat.card_sigma]; push_cast; rfl
    _ ≤ ∑ _d : I, B := sum_le_sum fun d _ => hC d
    _ = (Fintype.card I : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ r * B := by
      have h := hI.trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := r)))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by unfold B; positivity)
    _ = _ := by
      unfold B
      rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

/-- The group is an extension of the fixed quotient by a binary kernel whose
rank is at least five sixths of the binary exponent. -/
def OddTwentyOneHighRankCoreExtension (r : ℕ) (Q : Type) [Group Q]
    (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ r ∧ 5 * r ≤ 6 * Group.rank N ∧
    Nonempty (GroupExtension N E Q)

private theorem gWith_fixed_binary_kernel_extension_le
    (r : ℕ) (N : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ r)
    (Q : Type) [Group Q] [Finite Q] :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (2 ^ r * Nat.card Q) ≤
      2 ^ (Nat.card Q * r ^ 2 + (Nat.card Q) ^ 2 * r) := by
  let q := Nat.card Q
  have hext := gWith_extension_le N Q
  rw [hN] at hext
  have hA := card_mulAut_le_of_card_two_pow N hN
  have hA' : Nat.card (MulAut N) ^ (q - 1) ≤ (((2 : ℕ) ^ r) ^ r) ^ q := by
    exact (Nat.pow_le_pow_left hA (q - 1)).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.sub_le q 1))
  have hN' : ((2 : ℕ) ^ r) ^ ((q - 1) ^ 2) ≤ ((2 : ℕ) ^ r) ^ (q ^ 2) := by
    exact Nat.pow_le_pow_right (Nat.two_pow_pos r) (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
  calc
    _ ≤ Nat.card (MulAut N) ^ (q - 1) * ((2 : ℕ) ^ r) ^ ((q - 1) ^ 2) := hext
    _ ≤ (((2 : ℕ) ^ r) ^ r) ^ q * ((2 : ℕ) ^ r) ^ (q ^ 2) := Nat.mul_le_mul hA' hN'
    _ = _ := by
      rw [← pow_mul ((2 : ℕ) ^ r) r q, ← pow_mul (2 : ℕ) r (r * q),
        ← pow_mul (2 : ℕ) r (q ^ 2), ← pow_add]
      congr 1
      change r * (r * q) + r * q ^ 2 = q * r ^ 2 + q ^ 2 * r
      ring

/-- For a fixed quotient, combine the high-rank binary class bound with
one fixed-kernel extension bound for each available kernel class. -/
theorem gWith_odd_twenty_one_high_rank_core_extension_le
    (r : ℕ) (Q : Type) [Group Q] [Finite Q] :
    (gWith (OddTwentyOneHighRankCoreExtension r Q) (2 ^ r * Nat.card Q) : ℝ) ≤
      (2 : ℝ) ^ (5 / 72 * (r : ℝ) ^ 3 + 3 * r +
        (Nat.card Q : ℝ) * (r : ℝ) ^ 2 + (Nat.card Q : ℝ) ^ 2 * r) := by
  let w := Nat.card Q * r ^ 2 + (Nat.card Q) ^ 2 * r
  have hcount : gWith (OddTwentyOneHighRankCoreExtension r Q) (2 ^ r * Nat.card Q) ≤
      gWith (fun N => 5 * r ≤ 6 * Group.rank N) (2 ^ r) * 2 ^ w := by
    refine gWith_by_restricted_kernel_le (fun N => 5 * r ≤ 6 * Group.rank N)
      (fun N E => Nonempty (GroupExtension N E Q)) (2 ^ r) (2 ^ r * Nat.card Q) (2 ^ w) ?_ ?_
    · rintro N N' E e ⟨S⟩
      exact ⟨changeKernel e S⟩
    · intro N hN _
      exact gWith_fixed_binary_kernel_extension_le r N hN Q
  calc
    _ ≤ (gWith (fun N => 5 * r ≤ 6 * Group.rank N) (2 ^ r) : ℝ) * (2 : ℝ) ^ w := by
      exact_mod_cast hcount
    _ ≤ (2 : ℝ) ^ (5 / 72 * (r : ℝ) ^ 3 + 3 * r) * (2 : ℝ) ^ w :=
      mul_le_mul_of_nonneg_right (high_rank_two_group_classes_le r) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (2 : ℝ) w, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp only [w]
      push_cast
      ring

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_twenty_one_high_rank_core_extension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_twenty_one_high_rank_core_extension_le
