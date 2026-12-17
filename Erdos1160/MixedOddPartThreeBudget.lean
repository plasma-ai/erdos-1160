module

public import Erdos1160.CentralizerKernelBound
public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.FrattiniImageSylowThree
public import Erdos1160.MixedOddPartThree

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The reflection centralizer budget can be split into the size of the
Frattini image and the size of the centralizer in the Frattini action kernel. -/
theorem odd_part_three_both_nonnormal_classes_le_of_frattini_budgets
    (a B A K : ℕ) (ha : 0 < a) [Fact (Nat.Prime 3)]
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - 1) →
      ∃ P : Sylow 3 (frattiniQuotientMulAut N).range, (Nat.card P - 1) / 2 ≤ B)
    (hA : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - 1) →
      Nat.card (frattiniQuotientMulAut N).range ≤ A)
    (hK : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - 1) →
      ∀ σ : MulAut N, orderOf σ = 3 →
        Nat.card ((Subgroup.centralizer ({σ} : Set (MulAut N))).subgroupOf
          (frattiniQuotientMulAut N).ker) ≤ K) :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤
      g (2 ^ (a - 1)) * (B * (A * K * 2 ^ (a - 1 - 2))) := by
  apply odd_part_three_both_nonnormal_classes_le a B (A * K) ha hB
  intro N hN σ hσ
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  exact (card_centralizer_le_card_range_mul_card_subgroupOf_ker
    (frattiniQuotientMulAut N) σ).trans (Nat.mul_le_mul (hA N hN) (hK N hN σ hσ))

/-- A closed upper bound for the mixed-Sylow branch from the binary
Frattini rank and the order of the kernel. -/
theorem odd_part_three_both_nonnormal_classes_coarse_le (a : ℕ) (ha : 0 < a) :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤
      g (2 ^ (a - 1)) * (((3 ^ (a - 1) - 1) / 2) *
        (2 ^ ((a - 1) * (a - 1)) * 2 ^ (a - 1 - 2))) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply odd_part_three_both_nonnormal_classes_le a _ _ ha
  · intro N hN
    let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
    have hP := card_sylow_three_frattini_image_le_three_pow hN P
    exact ⟨P, by omega⟩
  · intro N hN σ _
    have h := card_mulAut_le_of_card_two_pow N hN
    rw [← pow_mul] at h
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans h

end Erdos1160

/-- info: 'Erdos1160.odd_part_three_both_nonnormal_classes_coarse_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_part_three_both_nonnormal_classes_coarse_le
