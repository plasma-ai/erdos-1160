module

public import Erdos1160.OddTwentySevenBinaryCore
public import Erdos1160.OddTwentySevenAffine
public import Erdos1160.OddPartTwentySevenNonnormalCount

import all Erdos1160.Order27648Intermediate
import all Erdos1160.BinaryCharacteristicAutomorphism
import Erdos1160.CharacteristicAutomorphismKernelRank
import Erdos1160.FrattiniSylowThree
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.Order18432CoreCount
import Erdos1160.Order6144FullParentCount
import Erdos1160.Order12288Count
import Erdos1160.Order24576Count
import all Erdos1160.OddNineBounds
import all Erdos1160.OddNineRanks
import all Erdos1160.PrimeBinaryCover
import all Erdos1160.PrimeBinaryRanks
import all Erdos1160.SmallTernaryHallCoreCounts
import all Erdos1160.PrimeSquareBinaryInterval
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The ternary normal subgroup and the quotient of order 216 -/

@[expose] public section

namespace Erdos1160.CubeInterval

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

def cap (a : ℕ) : ℕ :=
  if a = 11 then 2 ^ 150 else if a = 12 then 2 ^ 200 else 2 ^ 244

private theorem nine {a : ℕ} (ha : 11 ≤ a) (ha' : a ≤ 13) :
    g (2 ^ a * 9) ≤ cap a := by
  interval_cases a
  · exact Order18432.order18432_count_le.trans (by decide +kernel)
  · exact (OddNine.count_le (a := 12) (D := 3 ^ 8) (by decide) (OddNine.bounds (by decide))
      PrimeBinary.binary_twelve order12288_count_le (by decide) (by decide +kernel)).trans
        (by decide +kernel)
  · exact (OddNine.count_le (a := 13) (D := 3 ^ 8) (by decide) (OddNine.bounds (by decide))
      PrimeBinary.binary_thirteen order24576_count_le (by decide) (by decide +kernel)).trans
        (by decide +kernel)

theorem ternary_le {a : ℕ} (ha : 11 ≤ a) (ha' : a ≤ 13) :
    gWith HasNormalTernarySubgroup (2 ^ a * 27) ≤ cap a * 2 ^ 20 := by
  have h3 : g (2 ^ a * 3) ≤ cap a := by
    interval_cases a
    · exact order6144_full_count_le.trans (by decide +kernel)
    · exact order12288_count_le.trans (by decide +kernel)
    · exact order24576_count_le.trans (by decide +kernel)
  have h2 : g (2 ^ a) ≤ cap a := (SquareKernel.kernels_le a ha').trans
    (by interval_cases a <;> decide +kernel)
  refine (small_normal_odd_le a _ _ _ (2 ^ a * 27) (2 ^ a * 27) (2 ^ a)
    (nine ha ha') h3 h2 ?_ ?_ ?_).trans ?_
  all_goals interval_cases a <;> decide +kernel

theorem intermediate_le {a : ℕ} (ha : 11 ≤ a) (ha' : a ≤ 13) :
    gWith (OddPartTwentySevenIntermediate (a - 3)) (2 ^ a * 27) ≤ cap a * (729 * 729) := by
  let P := HasCharacteristicBinaryCoreSeventyTwoSplit (a - 3)
  have h := gWith_cyclicThree_split_classes_le_of_sylow_bound P (2 ^ a * 9) (2 ^ a * 27)
      (729 * 729) (by
    intro L _ hL S
    obtain ⟨K, hn, hK, hs⟩ := hL
    let : K.Characteristic := hn
    apply characteristic_action_bound K S 1 729 729
    · let f := characteristicSubgroupQuotientMulAut K
      have hk := isPGroup_ker_characteristicSubgroupQuotientMulAut K (IsPGroup.of_card hK)
      have he : (f.domRestrict S.toSubgroup).ker = ⊥ := by
        rw [MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
        exact IsPGroup.disjoint_of_ne 2 3 (by decide) _ _ hk S.isPGroup'
      rw [he, Subgroup.card_bot]
    · intro A
      have hcard := card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card hK) A
      have hr := rank_le_of_card_two_pow K hK
      have hh : ∀ d : Fin 11, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 729 := by
        decide +kernel
      exact (Nat.le_of_dvd (by positivity) hcard).trans
        (hh ⟨Group.rank K, Nat.lt_succ_of_le (hr.trans (by omega))⟩)
    · exact card_aut_seventy_two (FiniteGrp.of (L ⧸ K)) hs)
  refine (Higman.gWith_le_of_order_cover ?_).trans
    (h.trans (Nat.mul_le_mul_right _ ((Set.ncard_le_ncard (Set.image_mono fun _ h => h.1)
      (classes_finite _)).trans (nine ha ha'))))
  rintro G _ ⟨_, L, hL, hK, hφ⟩
  have he : 72 * 2 ^ (a - 3) = 2 ^ a * 9 := by interval_cases a <;> decide
  exact ⟨L, hL.trans he, hK, hφ⟩

end Erdos1160.CubeInterval

/-- info: 'Erdos1160.CubeInterval.ternary_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CubeInterval.ternary_le

/-- info: 'Erdos1160.CubeInterval.intermediate_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CubeInterval.intermediate_le
