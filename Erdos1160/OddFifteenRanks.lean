module

public import Erdos1160.Order30720NonsolvableCount
public import Erdos1160.PrimeBinaryRanks

import all Erdos1160.Order30720MixedCoreCount
import all Erdos1160.Order30720NonsolvableCount
import all Erdos1160.PrimeBinaryRanks
import Erdos1160.FifteenCoreFreeQuotientCount
import Erdos1160.FivePointGenerators
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order3072DihedralLangCount

/-!
# Binary kernels for groups of odd part fifteen

In the solvable mixed case the core quotient has binary part two, four
or eight. In the nonsolvable case the quotient is alternating or
symmetric on five points. Sum both extension bounds by kernel rank.
-/

@[expose] public section

open Equiv Finset

namespace Erdos1160.OddFifteen

open PrimeBinary

private noncomputable def mixedCost (a b q : ℕ) : ℕ :=
  let n := a - b
  ∑ r : Fin (n + 1),
    let D := 2 ^ (r.val * (r.val - 1) / 2 + r.val * (n - r.val))
    smallKernelCap n r.val *
      (q * (actionBound n * D ^ min b 2 * (2 ^ (n - 4)) ^ (b + 1).choose 2))

private theorem mixed_le {a b q : ℕ} (ha : 7 ≤ a) (ha' : a ≤ 14)
    (hb : 1 ≤ b) (hb' : b ≤ 3)
    (hq : gWith CoreFreeSolvable (2 ^ b * 15) ≤ q) :
    gWith (mixedCore a b) (2 ^ a * 15) ≤ mixedCost a b q := by
  let n := a - b
  let F (r : Fin (n + 1)) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ n ∧
      Group.rank N = r.val ∧ CoreQuotientExtension b N E
  have hcov := Higman.gWith_le_sum_of_order_cover (n := 2 ^ a * 15) (P := mixedCore a b) F (by
    rintro E _ ⟨N, hN, h⟩
    have hr := rank_le_of_card_two_pow N hN
    exact ⟨⟨Group.rank N, by dsimp [n]; omega⟩, N, hN, rfl, h⟩)
  apply hcov.trans
  apply sum_le_sum
  intro r _
  have hn : 4 ≤ n ∧ n ≤ 13 := by dsimp [n]; omega
  have hf : 2 ^ n ≤ 16 * 2 ^ (n - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le hn.1]
  have h := fifteen_core_count_le (fun N => Group.rank N = r.val)
    (D := 2 ^ (r.val * (r.val - 1) / 2 + r.val * (n - r.val))) (a := a)
    ha (by omega) hb hb' hq hf
    (fun N hN hr U _ => hr ▸ card_normalizerSylowTwo_binary_le_of_rank hN U)
  exact h.trans (Nat.mul_le_mul_right _ (small_kernel_cap hn.2 r.val (by omega)))

private noncomputable def fivePointCost (a b : ℕ) : ℕ :=
  let n := a - b
  ∑ r : Fin (n + 1), smallKernelCap n r.val * fivePointWeight n b r.val

private theorem nonsolvable_le {a : ℕ} (ha : 7 ≤ a) (ha' : a ≤ 14) :
    gWith (fun E => ¬ Group.IsSolvable E) (2 ^ a * 15) ≤
      fivePointCost a 2 + fivePointCost a 3 := by
  have hA : Nat.card (alternatingGroup (Fin 5)) = 2 ^ 2 * 15 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hS : Nat.card (Perm (Fin 5)) = 2 ^ 3 * 15 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have h₂ := five_point_classes_by_rank _ (n := a - 2) (by omega) hA
    exists_generators_alternating_five_with_order_two_and_fifth_power
    (fun r => smallKernelCap (a - 2) r.val)
    (fun r => small_kernel_cap (by omega) r.val (by omega))
  have h₃ := five_point_classes_by_rank _ (n := a - 3) (by omega) hS
    exists_generators_symmetric_five_with_order_two_and_fifth_power
    (fun r => smallKernelCap (a - 3) r.val)
    (fun r => small_kernel_cap (by omega) r.val (by omega))
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ a)] at h₂
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ a)] at h₃
  exact (gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts a).trans
    (Nat.add_le_add h₂ h₃)

end Erdos1160.OddFifteen
