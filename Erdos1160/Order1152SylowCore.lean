module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Mathlib.GroupTheory.Rank

import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.NineSolvable
import Erdos1160.SolvableOddCoreQuotient
import all Erdos1160.OrderTwoHundredEightyEightSylow
import all Erdos1160.OrderNinetySixNormalTwo

/-!
# Sylow cores at order 1152

If there is no normal odd subgroup of order three or nine, the Sylow
two core has rank at least four. Its quotient has order 18, 36 or 72.
-/

@[expose] public section

namespace Erdos1160

/-- The kernel and quotient used to count the remaining groups of order 1152. -/
def Order1152CoreCase (b : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalPrime 3 G ∧
    (¬ ∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9) ∧
    ∃ K : Subgroup G, ∃ _ : K.Normal,
      Nat.card K = 2 ^ (7 - b) ∧ 4 ≤ Group.rank K ∧
      Nat.card (G ⧸ K) = 2 ^ b * 9 ∧
      ∃ H : Subgroup (G ⧸ K), H.Normal ∧ Nat.card H = 9

private theorem rank_four_le_of_nine_dvd_mulAut {K : Type*} [Group K] [Finite K]
    (hK : IsPGroup 2 K) (hnine : 9 ∣ Nat.card (MulAut K)) : 4 ≤ Group.rank K := by
  have h := odd_prime_pow_dvd_glCard_of_dvd_mulAut hK Nat.prime_three (by decide) (t := 2) hnine
  by_contra! hrank
  have htest (r : Fin 4) : ¬ 9 ∣ Higman.glCard r.val := by
    revert r
    decide +kernel
  exact htest ⟨Group.rank K, hrank⟩ h

/-- Every group of order 1152 belongs to one of the normal subgroup
families or has a Sylow two core of order 16, 32 or 64. -/
theorem order1152_normal_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 1152) :
    HasNormalSylowTwo G ∨ HasNormalPrime 3 G ∨
      (∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9) ∨
      ∃ b, 1 ≤ b ∧ b ≤ 3 ∧ Order1152CoreCase b G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_nine (a := 7) hG
  let P : Sylow 2 G := default
  let K := P.normalCore
  by_cases hnormal : HasNormalSylowTwo G
  · exact Or.inl hnormal
  by_cases hthree : HasNormalPrime 3 G
  · exact Or.inr (Or.inl hthree)
  by_cases hnine : ∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9
  · exact Or.inr (Or.inr (Or.inl hnine))
  obtain ⟨b, hb7, hQ, hb4⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen P
    (a := 7) (Or.inl rfl) hG
  have hKcard : Nat.card K = 2 ^ (7 - b) := by
    have hM := K.card_mul_index
    rw [K.index_eq_card, hQ, hG] at hM
    have hpow : 2 ^ (7 - b) * (2 ^ b * 9) = 1152 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb7]
      decide
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hM.trans hpow.symm)
  have hb1 : 1 ≤ b := by
    by_contra! hb
    have hb0 : b = 0 := by omega
    have hPcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 7) hG
      (show ¬ 2 ∣ 9 by decide)).1
    have hKP : K = P.toSubgroup := Subgroup.eq_of_le_of_card_ge P.normalCore_le (by
      rw [hPcard, hKcard, hb0, Nat.sub_zero])
    exact hnormal ⟨P, hKP ▸ inferInstanceAs K.Normal⟩
  have hcore (N : Subgroup (G ⧸ K)) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ := by
    let : N.Normal := hn
    exact normal_pgroup_eq_bot_sylowCore_quotient P N hp
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen
      (a := b) (q := 9) (Or.inl rfl) hQ hcore
  let : H.Normal := hHn
  have hKpow : IsPGroup 2 K := IsPGroup.of_card hKcard
  have hA : 9 ∣ Nat.card (MulAut K) := by
    by_contra h
    obtain ⟨L, hLnormal, hL⟩ :=
      exists_normal_three_or_nine_over_normal_two K hKpow h H hH
    rcases hL with hL | hL
    · exact hthree ⟨L, hLnormal, hL⟩
    · exact hnine ⟨L, hLnormal, hL⟩
  have hr := rank_four_le_of_nine_dvd_mulAut hKpow hA
  have hKr : Group.rank K ≤ 7 - b := rank_le_of_card_two_pow K hKcard
  have hb3 : b ≤ 3 := by omega
  exact Or.inr (Or.inr (Or.inr ⟨b, hb1, hb3, hthree, hnine, K, inferInstance,
    hKcard, hr, hQ, H, hHn, hH⟩))

end Erdos1160

/-- info: 'Erdos1160.order1152_normal_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1152_normal_cases
