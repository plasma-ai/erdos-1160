module

public import Erdos1160.OddPartThreeRestrictedSplitCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniSylowThree
import Erdos1160.PrimeActionConjugacy
import Erdos1160.PrimeSubgroupCount

/-!
# The normal Sylow families at order 3072

A Sylow three-subgroup of the automorphism group of an order-1024
kernel has order at most 729. Its order-three subgroups suffice for
nontrivial split actions.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

private theorem card_sylow_three_mulAut_order1024_le {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 1024) (S : Sylow 3 (MulAut P)) : Nat.card S ≤ 729 := by
  have hp : Nat.card P = 2 ^ 10 := hP
  have hdvd := card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card hp) S
  refine (Nat.le_of_dvd (by positivity) hdvd).trans ?_
  have hRank := rank_le_of_card_two_pow P hp
  generalize hd : Group.rank P = d at hRank ⊢
  interval_cases d <;> decide +kernel

private theorem normal_sylow_two_nonnormal_three_order3072_le :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 3072 ≤ 364 * g 1024 := by
  classical
  let Q := FiniteGrp.of (Multiplicative (ZMod 1))
  have h := normal_sylow_two_nonnormal_three_classes_le_of_representatives 10 364 0 Q ?_
  · simpa only [Nat.reducePow, Nat.reduceMul, Nat.add_zero] using h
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
    have hsize := card_sylow_three_mulAut_order1024_le hP S
    have hcap : Nat.card A ≤ 364 := by omega
    exact hcap.trans (Nat.le_add_right _ _)

/-- The disjoint normal Sylow families at order 3072 contribute at most
1388 times the number of classes of order 1024. -/
theorem normal_sylow_order3072_le :
    gWith HasNormalThree 3072 + gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 3072 ≤
      1388 * g 1024 := by
  have hthree : gWith HasNormalThree 3072 ≤ 1024 * g 1024 := normal_three_classes_le 10
  exact (Nat.add_le_add hthree normal_sylow_two_nonnormal_three_order3072_le).trans_eq
    (Nat.add_mul 1024 364 _).symm

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_order3072_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_order3072_le
