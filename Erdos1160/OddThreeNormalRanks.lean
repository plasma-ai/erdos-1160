module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Rank

public import Erdos1160.BinaryRankStep
import all Erdos1160.BinaryRankStep
import Erdos1160.NormalThreeRankCount
import Erdos1160.NormalSylowTwoClassTwoRankBudget

/-! # Groups of odd part three with a normal Sylow subgroup -/

@[expose] public section

open Finset

namespace Erdos1160.BinaryParents

private noncomputable def normalCap (a : ℕ) (R : ℕ → ℕ) : ℕ :=
  (∑ d : Fin (a + 1), 2 ^ d.val * R d.val) +
    ∑ d : Fin (a + 1), frattiniThreeWeight d.val * R d.val

private theorem normal_le {a : ℕ} {R : ℕ → ℕ} (hR : RanksAt a R) :
    gWith (fun G => HasNormalThree G ∨ HasNormalSylowTwo G) (3 * 2 ^ a) ≤ normalCap a R := by
  let K (_ : FiniteGrp.{0}) := True
  let N := HasNormalThreeWithComplement K
  let S := HasNormalSylowTwoKernel K
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![N, S]
  have hc := Higman.gWith_le_sum_of_order_cover F (n := 3 * 2 ^ a)
    (P := fun G => HasNormalThree G ∨ HasNormalSylowTwo G) (by
      rintro G hG (h3 | ⟨P, hn⟩)
      · exact ⟨0, hasNormalThree_with_complement hG h3⟩
      · exact ⟨1, P, hn, trivial⟩)
  rw [Fin.sum_univ_two] at hc
  apply hc.trans
  apply Nat.add_le_add
  · apply (normal_three_two_power_classes_le_sum_rank_of_complements a K).trans
    apply sum_le_sum
    intro d _
    exact Nat.mul_le_mul_left _ ((Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans
      (hR d.val (by omega)))
  · have h := normal_sylow_two_kernel_le_rank_sum K a R (fun d hd =>
      (Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans (hR d hd))
    rw [← Fin.sum_univ_eq_sum_range (fun d => frattiniThreeWeight d * R d) (a + 1)] at h
    exact h

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem normal49152 :
    gWith (fun G => HasNormalThree G ∨ HasNormalSylowTwo G) 49152 ≤ 3 * 2 ^ 194 :=
  (normal_le ranks_fourteen).trans (by decide +kernel)

theorem normal98304 :
    gWith (fun G => HasNormalThree G ∨ HasNormalSylowTwo G) 98304 ≤ 2 ^ 241 :=
  (normal_le ranks_fifteen).trans (by decide +kernel)

end Erdos1160.BinaryParents

/-- info: 'Erdos1160.BinaryParents.normal49152' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryParents.normal49152

/-- info: 'Erdos1160.BinaryParents.normal98304' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryParents.normal98304
