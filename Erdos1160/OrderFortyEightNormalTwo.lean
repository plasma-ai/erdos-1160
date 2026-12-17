module

public import Erdos1160.FrattiniSylowThree
public import Erdos1160.OddPartThreeRestrictedSplitCount
public import Erdos1160.PrimeActionConjugacy
public import Erdos1160.PrimeSubgroupCount

import Mathlib.Data.Nat.Choose.Factorization

/-!
# Order 48 with normal Sylow two and nonnormal Sylow three
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev BinaryFour : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (Fin 4 → ZMod 2))

private theorem cls_eq_binaryFour_of_rank {P : FiniteGrp.{0}} (hP : IsPGroup 2 P)
    (hcard : Nat.card P = 2 ^ 4) (hrank : Group.rank P = 4) : cls P = cls BinaryFour := by
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  have hsize : Nat.card P = Nat.card (P ⧸ frattini P) := by
    rw [card_frattini_quotient_two_pow_rank hP, hrank, hcard]
  let q := QuotientGroup.mk' (frattini P)
  have hbij : Function.Bijective q :=
    (Nat.bijective_iff_surjective_and_card q).mpr ⟨QuotientGroup.mk'_surjective _, hsize⟩
  rw [hrank] at e
  exact (cls_eq_iff _ _).mpr ⟨(MulEquiv.ofBijective q hbij).trans e⟩

open scoped Classical in
private theorem order_sixteen_sylow_three_part_le {P : FiniteGrp.{0}}
    (hcard : Nat.card P = 2 ^ 4) (S : Sylow 3 (MulAut P)) :
    Nat.card S ≤ 3 + (if cls P = cls BinaryFour then 6 else 0) := by
  classical
  have hP : IsPGroup 2 P := IsPGroup.of_card hcard
  have hdvd := (frattini P).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hP, hcard] at hdvd
  have hrank : Group.rank P ≤ 4 := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdvd
  have hvaluation : (Group.rank P / 2).factorial.factorization 3 = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt (by omega)
  have hSylow := card_sylow_three_mulAut_dvd_three_pow_frattini hP S
  rw [hvaluation, add_zero] at hSylow
  have hSylowLe : Nat.card S ≤ 3 ^ (Group.rank P / 2) :=
    Nat.le_of_dvd (by positivity) hSylow
  by_cases hQ : cls P = cls BinaryFour
  · simp only [hQ, ↓reduceIte]
    exact hSylowLe.trans (Nat.pow_le_pow_right (by decide) (show Group.rank P / 2 ≤ 2 by omega))
  · simp only [hQ, ↓reduceIte]
    have hrank' : Group.rank P ≤ 3 := by
      by_contra! hn
      exact hQ (cls_eq_binaryFour_of_rank hP hcard (by omega))
    exact hSylowLe.trans (Nat.pow_le_pow_right (by decide) (show Group.rank P / 2 ≤ 1 by omega))

/-- At order 48, each non-elementary Sylow two class contributes at most
one nontrivial extension class. The elementary class contributes at most four. -/
theorem normal_sylow_two_nonnormal_three_forty_eight_classes_le (h16 : g 16 ≤ 14) :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 48 ≤ 17 := by
  classical
  refine (normal_sylow_two_nonnormal_three_classes_le_of_representatives 4 1 3 BinaryFour ?_).trans ?_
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
    have hcard := order_sixteen_sylow_three_part_le hP S
    by_cases hQ : cls P = cls BinaryFour
    · simp only [hQ, ↓reduceIte] at hcard ⊢
      omega
    · simp only [hQ, ↓reduceIte] at hcard ⊢
      omega
  · simpa using Nat.add_le_add_right h16 3

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_nonnormal_three_forty_eight_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_nonnormal_three_forty_eight_classes_le
