module

public import Erdos1160.NormalThreeRankCount
public import Erdos1160.NormalTwoRankCount

import Erdos1160.FrattiniSylowThree
import Erdos1160.PrimeActionConjugacy
import Erdos1160.PrimeSubgroupCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Normal Sylow families at order 384

The normal Sylow families have explicit weights for the generator rank
of their binary kernel or complement of order 128.
-/

@[expose] public section

open CategoryTheory Finset SemidirectProduct

namespace Erdos1160

/-- The number of order-128 group classes of generator rank `d`. -/
noncomputable abbrev orderOneHundredTwentyEightRankCount (d : ℕ) : ℕ :=
  gWith (fun P => Group.rank P = d) 128

/-- The three-part of the binary general linear group bounds the number
of nontrivial action representatives for a kernel of generator rank `d`. -/
private def nontrivialThreeActionsAtRank (d : ℕ) : ℕ :=
  (3 ^ (d / 2 + (d / 2).factorial.factorization 3) - 1) / 2

/-- The normal Sylow-two family with a nonnormal Sylow three subgroup is
bounded by the order-128 ranked kernel counts. -/
theorem normal_sylow_two_nonnormal_three_three_hundred_eighty_four_classes_le :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 384 ≤
      ∑ d : Fin 8, (![0, 0, 1, 1, 4, 4, 40, 40] : Fin 8 → ℕ) d * orderOneHundredTwentyEightRankCount d := by
  classical
  have h := normal_sylow_two_nonnormal_three_classes_le_of_rank_representatives
    7 nontrivialThreeActionsAtRank ?_
  · change gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 384 ≤
      ∑ d : Fin 8, nontrivialThreeActionsAtRank d * orderOneHundredTwentyEightRankCount d at h
    refine h.trans_eq (Finset.sum_congr rfl fun d _ => ?_)
    have hd : nontrivialThreeActionsAtRank d.val = (![0, 0, 1, 1, 4, 4, 40, 40] : Fin 8 → ℕ) d := by
      fin_cases d <;> decide +kernel
    rw [hd]
  · intro P hP
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let S : Sylow 3 (MulAut P) := default
    let : Finite (MulAut P) :=
      Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
    let : Finite (Subgroup S.toSubgroup) :=
      Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
        SetLike.coe_injective
    let C := CyclicPrime 3
    have hC : Nat.card C = 3 := by simp [C]
    obtain ⟨ψ, hψ⟩ := exists_nontrivial_prime_action_representatives_in_sylow hC S
    let A := {H : Subgroup S.toSubgroup // Nat.card H = 3}
    refine ⟨A, inferInstance, ψ, ?_, hψ⟩
    have hcount : 2 * Nat.card A + 1 ≤ Nat.card S :=
      three_subgroups_card_bound (G := S.toSubgroup)
    have hdiv := card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card hP) S
    have hsize := Nat.le_of_dvd (by positivity) hdiv
    unfold nontrivialThreeActionsAtRank
    omega

/-- The two normal Sylow families are bounded by a single weighted count. -/
theorem normal_sylow_three_hundred_eighty_four_classes_le :
    gWith HasNormalThree 384 + gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 384 ≤
      ∑ d : Fin 8, (![1, 2, 5, 9, 20, 36, 104, 168] : Fin 8 → ℕ) d *
        orderOneHundredTwentyEightRankCount d := by
  have hthree : gWith HasNormalThree 384 ≤
      ∑ d : Fin 8, 2 ^ d.val * orderOneHundredTwentyEightRankCount d :=
    normal_three_two_power_classes_le_sum_rank 7
  have htwo := normal_sylow_two_nonnormal_three_three_hundred_eighty_four_classes_le
  refine (Nat.add_le_add hthree htwo).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Nat.add_mul]
  congr 1
  fin_cases d <;> decide +kernel

/-- info: 'Erdos1160.normal_sylow_three_hundred_eighty_four_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_sylow_three_hundred_eighty_four_classes_le

end Erdos1160
