module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Rank

public import Erdos1160.HigmanClassTwoEffective
public import Erdos1160.OddThreeMixedRanks
import all Erdos1160.BinaryRankStep
import all Erdos1160.DihedralBoundedFixedRotationCount
import all Erdos1160.PrimeBinaryCover
import Erdos1160.RestrictedKernelCount
import all Erdos1160.OddThreeMixedRanks
import all Erdos1160.OddThreeNormalRanks

/-! # Counting groups of odd part three by binary rank -/

@[expose] public section

open Equiv CategoryTheory Finset GroupExtension

namespace Erdos1160.BinaryParents

private theorem count_le {n B C A D : ℕ} {R : ℕ → ℕ} (hn : 4 ≤ n)
    (hR : RanksAt n R) (hB : g (2 ^ (n - 2)) ≤ B)
    (hC : ∀ r : Fin (n - 2 + 1), symmetricWeight (n - 2) r.val ≤ C)
    (hA : gWith (fun G => HasNormalThree G ∨ HasNormalSylowTwo G) (3 * 2 ^ (n + 1)) ≤ A)
    (hD : (∑ r : Fin (n + 1), R r.val * weight n r.val) ≤ D) :
    g (3 * 2 ^ (n + 1)) ≤ A + B * C + D := by
  let P (N E : FiniteGrp.{0}) := HasAtMostFixedDihedralRotation N (2 ^ (n - 4)) E
  let Q (r : Fin (n + 1)) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ n ∧ Group.rank N = r.val ∧ P N E
  have hQ (r : Fin (n + 1)) : gWith (Q r) (3 * 2 ^ (n + 1)) ≤ R r.val * weight n r.val :=
    (gWith_by_restricted_kernel_le (fun N => Group.rank N = r.val) P
      (2 ^ n) _ (weight n r.val)
      (fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h)
      (fun N hN hr => by simpa only [hr] using fixed_kernel_le hn N hN)).trans
      (Nat.mul_le_mul_right _ (hR r.val (by omega)))
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![fun G => HasNormalThree G ∨ HasNormalSylowTwo G,
      ExtensionOfKernelOrder (2 ^ (n - 2)) (Perm (Fin 4)),
      fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ n ∧ P N E]
  have hc := Higman.gWith_le_sum_of_order_cover F (n := 3 * 2 ^ (n + 1))
    (P := fun _ => True) (by
      intro G hG _
      by_cases h : HasNormalThree G ∨ HasNormalSylowTwo G
      · exact ⟨0, h⟩
      rcases mixed_cases hn G hG (fun h2 => h (Or.inr h2)) (fun h3 => h (Or.inl h3)) with h | h
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩)
  have hsum : g (3 * 2 ^ (n + 1)) ≤ ∑ i, gWith (F i) (3 * 2 ^ (n + 1)) := by
    simpa only [g, gWith, and_true] using hc
  have hdi : gWith (F 2) (3 * 2 ^ (n + 1)) ≤ D := by
    calc
      _ ≤ ∑ r, gWith (Q r) (3 * 2 ^ (n + 1)) := by
        apply Higman.gWith_le_sum_of_order_cover Q
        rintro G _ ⟨N, hN, h⟩
        have hr := rank_le_of_card_two_pow N hN
        exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, h⟩
      _ ≤ _ := (sum_le_sum fun r _ => hQ r).trans hD
  rw [Fin.sum_univ_three] at hsum
  exact hsum.trans (Nat.add_le_add (Nat.add_le_add hA (symmetric_sum_le hn hB hC)) hdi)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound49152 : g 49152 ≤ 2 ^ 197 :=
  (count_le (n := 13) (C := 2 ^ 93) (D := 7 * 2 ^ 193) (by decide)
    ranks_thirteen PrimeBinary.binary_eleven (by decide +kernel) normal49152
    (by decide +kernel)).trans (by decide +kernel)

theorem bound98304 : g 98304 ≤ 2 ^ 241 + 2 ^ 230 + 3 * 2 ^ 240 :=
  count_le (n := 14) (C := 2 ^ 110) (B := 2 ^ 120) (D := 3 * 2 ^ 240) (by decide)
    ranks_fourteen PrimeBinary.binary_twelve (by decide +kernel) normal98304 (by decide +kernel)

theorem strict49152 : g 49152 < g (2 ^ 16) :=
  lt_of_le_of_lt bound49152
    (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 16))

theorem strict98304 : g 98304 < g (2 ^ 17) :=
  lt_of_le_of_lt bound98304
    (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 17))

end Erdos1160.BinaryParents

/-- info: 'Erdos1160.BinaryParents.strict49152' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryParents.strict49152

/-- info: 'Erdos1160.BinaryParents.strict98304' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryParents.strict98304
