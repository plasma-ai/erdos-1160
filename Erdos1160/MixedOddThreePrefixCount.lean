module

public import Erdos1160.MixedOddPartThreeBudget
public import Erdos1160.PowerMonotone
import Mathlib.GroupTheory.IndexNormal

/-!
# Uniform mixed odd-part-three prefix counts
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

local instance mixedOddThreePrefixPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem hasNormalPrime_three_of_card_three_or_six (G : FiniteGrp.{0})
    (hG : Nat.card G = 3 ∨ Nat.card G = 6) : HasNormalPrime 3 G := by
  rcases hG with hG | hG
  · exact ⟨⊤, inferInstance, Subgroup.card_top.trans hG⟩
  · let P : Sylow 3 G := Classical.choice inferInstance
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 2) hG (by decide)
    exact ⟨P, Subgroup.normal_of_index_eq_two hi, hP⟩

/-- At orders three and six, the Sylow 3-subgroup is normal. -/
theorem mixed_odd_three_classes_eq_zero_of_exponent_le_one (a : ℕ) (ha : a ≤ 1) :
    gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a) = 0 := by
  have hempty : {G : FiniteGrp.{0} | Nat.card G = 3 * 2 ^ a ∧
      (¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G)} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun G hG => hG.2.1 ?_
    apply hasNormalPrime_three_of_card_three_or_six G
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl
    · exact Or.inl hG.1
    · exact Or.inr hG.1
  rw [gWith, hempty, Set.image_empty, Set.ncard_empty]

/-- At order `3 * 2 ^ a`, the mixed classes are bounded by the number
of binary kernel classes times the rotation, reflection and square budgets. -/
theorem mixed_odd_three_classes_le_dyadic (a : ℕ) :
    gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a) ≤
      g (2 ^ (a - 1)) * 2 ^ ((a - 1) ^ 2 + 3 * (a - 1)) := by
  by_cases hsmall : a ≤ 1
  · rw [mixed_odd_three_classes_eq_zero_of_exponent_le_one a hsmall]
    exact Nat.zero_le _
  let n := a - 1
  have hB : (3 ^ n - 1) / 2 ≤ 2 ^ (2 * n) := by
    have hpow : 3 ^ n ≤ 2 ^ (2 * n) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) n
    exact ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans hpow
  have h := odd_part_three_both_nonnormal_classes_coarse_le a (by omega)
  calc
    _ ≤ g (2 ^ n) * (((3 ^ n - 1) / 2) * (2 ^ (n * n) * 2 ^ (n - 2))) := by
      simpa only [and_comm, n] using h
    _ ≤ g (2 ^ n) * (2 ^ (2 * n) * (2 ^ (n ^ 2) * 2 ^ n)) := by
      rw [pow_two n]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hB (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
    _ = _ := by
      rw [← pow_add, ← pow_add]
      change g (2 ^ n) * 2 ^ (2 * n + (n ^ 2 + n)) = g (2 ^ n) * 2 ^ (n ^ 2 + 3 * n)
      rw [show 2 * n + (n ^ 2 + n) = n ^ 2 + 3 * n by omega]

/-- Keep only mixed classes in the prefix whose binary kernels have
order at most `2 ^ L`. -/
theorem mixed_odd_three_prefix_sum_le (L : ℕ) :
    (∑ a ∈ range (L + 2),
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a)) ≤
      (L + 2) * (g (2 ^ L) * 2 ^ (L ^ 2 + 3 * L)) := by
  calc
    _ ≤ ∑ _a ∈ range (L + 2), g (2 ^ L) * 2 ^ (L ^ 2 + 3 * L) := by
      apply sum_le_sum
      intro a ha
      have haL : a - 1 ≤ L := by
        have := mem_range.mp ha
        omega
      exact (mixed_odd_three_classes_le_dyadic a).trans
        (Nat.mul_le_mul (g_pow_mono haL) (Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add (Nat.pow_le_pow_left haL 2) (Nat.mul_le_mul_left 3 haL))))
    _ = _ := by simp

end Erdos1160

/-- info: 'Erdos1160.mixed_odd_three_prefix_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_odd_three_prefix_sum_le
