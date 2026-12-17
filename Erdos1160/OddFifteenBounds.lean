module

public import Erdos1160.OddFifteenRanks

import all Erdos1160.OddFifteenRanks
import all Erdos1160.PrimeBinaryCover
import all Erdos1160.PrimeBinaryRanks
import Erdos1160.FifteenCoreFreeQuotientCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.NormalPrime
import Erdos1160.Order12288Count
import Erdos1160.Order20480SharpCount
import Erdos1160.Order24576Count
import Mathlib.Data.Fin.VecNotation

/-!
# Comparisons for odd part fifteen

The normal Sylow families use the counts for binary groups and for
groups of odd part three or five. The other families use the same
rank bounds as for odd part nine.
-/

@[expose] public section

namespace Erdos1160.OddFifteen

open PrimeBinary

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem count_le {a B T F : ℕ} (ha : 7 ≤ a) (ha' : a ≤ 14)
    (hB : g (2 ^ a) ≤ B) (hT : g (2 ^ a * 3) ≤ T) (hF : g (2 ^ a * 5) ≤ F) :
    g (2 ^ a * 15) ≤
      (2 ^ a * 5 * F + (2 ^ a * 3 * T + (B * actionBound a +
        (mixedCost a 1 3 + (mixedCost a 2 3 + mixedCost a 3 1))))) +
      (fivePointCost a 2 + fivePointCost a 3) := by
  classical
  rw [g_eq_solvable_add_nonsolvable]
  refine Nat.add_le_add ?_ (nonsolvable_le ha ha')
  let P : Fin 6 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 3, HasNormalPrime 5, HasNormalSylowTwo,
      mixedCore a 1, mixedCore a 2, mixedCore a 3]
  have hcover := Higman.gWith_le_sum_of_order_cover (P := fun G => Group.IsSolvable G) P
    (n := 2 ^ a * 15) (by
      intro G hG hs
      by_cases h3 : HasNormalPrime 3 G
      · exact ⟨0, h3⟩
      by_cases h5 : HasNormalPrime 5 G
      · exact ⟨1, h5⟩
      by_cases h2 : HasNormalSylowTwo G
      · exact ⟨2, h2⟩
      obtain ⟨b, h₁, h₃, hb⟩ := mixed_core_cover G hG hs h3 h5 h2
      rcases (show b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl
      · exact ⟨3, hb⟩
      · exact ⟨4, hb⟩
      · exact ⟨5, hb⟩)
  have h3 : gWith (HasNormalPrime 3) (2 ^ a * 15) ≤ 2 ^ a * 5 * F := by
    have h := normal_prime_classes_le 3 (2 ^ a * 5)
      (((by decide : Nat.Coprime 3 2).pow_right a).mul_right (by decide))
    rw [show 3 * (2 ^ a * 5) = 2 ^ a * 15 by ring] at h
    exact h.trans (Nat.mul_le_mul_left _ hF)
  have h5 : gWith (HasNormalPrime 5) (2 ^ a * 15) ≤ 2 ^ a * 3 * T := by
    have h := normal_prime_classes_le 5 (2 ^ a * 3)
      (((by decide : Nat.Coprime 5 2).pow_right a).mul_right (by decide))
    rw [show 5 * (2 ^ a * 3) = 2 ^ a * 15 by ring] at h
    exact h.trans (Nat.mul_le_mul_left _ hT)
  have h2 := (normal_two_le ha').trans (Nat.mul_le_mul_right _ hB)
  apply hcover.trans
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  refine Nat.add_le_add h3 (Nat.add_le_add h5 (Nat.add_le_add h2
    (Nat.add_le_add ?_ (Nat.add_le_add ?_ ?_))))
  · exact mixed_le (b := 1) ha ha' (by decide) (by decide) FifteenCoreFree.quotient_count_one
  · exact mixed_le (b := 2) ha ha' (by decide) (by decide) FifteenCoreFree.quotient_count_two
  · exact mixed_le (b := 3) ha ha' (by decide) (by decide) FifteenCoreFree.quotient_count_three

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem strict61440 : g 61440 < g (2 ^ 16) := by
  have h := count_le (a := 12) (by decide) (by decide)
    binary_twelve order12288_count_le order20480_le_two_pow_138
  exact lt_of_le_of_lt h (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 16))

theorem strict122880 : g 122880 < g (2 ^ 17) := by
  have h := count_le (a := 13) (by decide) (by decide)
    binary_thirteen order24576_count_le (thirteen_le (by decide : 5 ≠ 2))
  exact lt_of_le_of_lt h (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 17))

theorem strict245760 : g 245760 < g (2 ^ 18) := by
  have h := count_le (a := 14) (by decide) (by decide) binary_fourteen_rank
    (fourteen_le (by decide : 3 ≠ 2)) (fourteen_le (by decide : 5 ≠ 2))
  exact lt_of_le_of_lt h (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 18))

end Erdos1160.OddFifteen

/-- info: 'Erdos1160.OddFifteen.strict61440' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.OddFifteen.strict61440

/-- info: 'Erdos1160.OddFifteen.strict122880' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.OddFifteen.strict122880

/-- info: 'Erdos1160.OddFifteen.strict245760' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.OddFifteen.strict245760
