module

public import Erdos1160.MarkedOddPointwise
public import Erdos1160.SmallOddPartSumJoin

import all Erdos1160.PrimePowerOddPartsPointwise

/-!
# A strict cumulative comparison with only the large nonsolvable counts omitted

The marked Sylow estimate pays for the full count at moderate odd parts.
The solvable estimate covers every larger odd part. The two estimates
together use less than one eighth of the dyadic count.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Count every class up to the odd-part bound and all solvable classes beyond it. -/
theorem cumulative_solvable_and_marked {m : ℕ} (hm : 35740 ≤ m) :
    (∑ n ∈ Ico 1 (2 ^ m), if 7 * oddPart n ≤ m * m.log2 then g n
      else gWith (fun G => Group.IsSolvable G) n) < g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter (fun n => 33 ≤ oddPart n)
  let T := S.filter (fun n => 7 * oddPart n ≤ m * m.log2)
  have hcard : T.card ≤ 2 ^ m := (card_filter_le _ _).trans
    ((card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _))
  have hmarked : 16 * ∑ n ∈ T, g n ≤ g (2 ^ m) := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
    calc
      _ = ∑ n ∈ T, 16 * 2 ^ m * g n := by rw [← mul_sum]; ring
      _ ≤ ∑ _ ∈ T, g (2 ^ m) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hs, hq⟩ := mem_filter.mp hn
        obtain ⟨hi, h33⟩ := mem_filter.mp hs
        exact weighted_marked_odd_part (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le hm h33 hq
      _ = T.card * g (2 ^ m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hsol : 64 * (∑ n ∈ S, gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m) :=
    mul_sum_large_odd_part_solvable_le_from_35023 (by omega)
  apply sum_lt_of_large_odd_parts hm
  · intro n
    split
    · exact le_rfl
    · exact Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)
  have hsplit : (∑ n ∈ S, if 7 * oddPart n ≤ m * m.log2 then g n
      else gWith (fun G => Group.IsSolvable G) n) ≤
      (∑ n ∈ T, g n) + ∑ n ∈ S, gWith (fun G => Group.IsSolvable G) n := by
    unfold T
    conv_rhs => lhs; rw [sum_filter]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro n _
    split <;> simp
  apply (Nat.mul_le_mul_left 8 hsplit).trans
  omega

/-- Each order below the cutoff in the marked range satisfies strict comparison. -/
theorem pointwise_lt_of_marked_odd_part {n m : ℕ} (hn : 0 < n) (hlt : n < 2 ^ m)
    (hm : 35740 ≤ m) (hq : 7 * oddPart n ≤ m * m.log2) : g n < g (2 ^ m) := by
  have hs := cumulative_solvable_and_marked hm
  have hmem := mem_Ico.mpr (show 1 ≤ n ∧ n < 2 ^ m from ⟨hn, hlt⟩)
  simpa only [ite_eq_left hq] using
    (lt_of_le_of_lt (single_le_sum (fun _ _ => Nat.zero_le _) hmem) hs)

end Erdos1160

/-- info: 'Erdos1160.cumulative_solvable_and_marked' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_solvable_and_marked

/-- info: 'Erdos1160.pointwise_lt_of_marked_odd_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_lt_of_marked_odd_part
