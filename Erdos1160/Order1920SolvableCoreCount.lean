module

public import Erdos1160.Order1920CoreQuotientCount
public import Erdos1160.Order1920NormalTwo

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderOneHundredTwenty
import Erdos1160.OrderSixty
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderThirtySharp

/-!
# Solvable groups of order 1920 without a normal odd prime subgroup
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem order1920_solvable_core_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 1920)
    (hsolv : Group.IsSolvable G) (hthree : ¬ HasNormalPrime 3 G) (hfive : ¬ HasNormalPrime 5 G) :
    HasNormalSylowTwo G ∨ ∃ b, 1 ≤ b ∧ b ≤ 3 ∧ Order1920MixedCore b G := by
  by_cases hn : HasNormalSylowTwo G
  · exact Or.inl hn
  let : Group.IsSolvable G := hsolv
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  let K := P.normalCore
  let Q := FiniteGrp.of (G ⧸ K)
  obtain ⟨b, hb7, hQ, hb3⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen P
    (a := 7) (Or.inr rfl) hG
  have hK : Nat.card K = 2 ^ (7 - b) := by
    have hM := K.card_mul_index
    rw [K.index_eq_card, hQ, hG] at hM
    have hpow : 2 ^ (7 - b) * (2 ^ b * 15) = 1920 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb7]
      decide
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hM.trans hpow.symm)
  have hb1 : 1 ≤ b := by
    by_contra! hb
    have hb0 : b = 0 := by omega
    have hPcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 7) (k := 15) hG
      (by decide)).1
    have hKP : K = P.toSubgroup := Subgroup.eq_of_le_of_card_ge P.normalCore_le (by
      rw [hPcard, hK, hb0, Nat.sub_zero])
    exact hn ⟨P, hKP ▸ inferInstanceAs K.Normal⟩
  let : Group.IsSolvable (G ⧸ P.normalCore) := (isSolvable_iff_sylow_core_quotient P).mp hsolv
  have hcore (N : Subgroup (G ⧸ P.normalCore)) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ :=
    @normal_pgroup_eq_bot_sylowCore_quotient _ _ 2 _ P N hn hp
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inr rfl) hQ hcore
  exact Or.inr ⟨b, hb1, hb3, FiniteGrp.of K, hK, Q, hQ, hthree, hfive,
    ⟨H, hHn, hH⟩, ⟨extensionOfQuotient K (MulEquiv.refl _)⟩⟩

private theorem order1920_mixed_core_row_le (count : ℕ → ℕ)
    {x a b c a' b' c' A B cap : ℕ}
    (h : x ≤ count a * (count b * c)) (ha : a = a') (hb : b = b') (hc : c = c')
    (hA : count a' ≤ A) (hB : count b' ≤ B) (hcap : A * (B * c') = cap) :
    x ≤ cap := by
  subst a'
  subst b'
  subst c'
  exact h.trans ((Nat.mul_le_mul hA (Nat.mul_le_mul_right _ hB)).trans_eq hcap)

private theorem gWith_order1920_mixed_core_one_le :
    gWith (Order1920MixedCore 1) 1920 ≤ 907102126080 :=
  order1920_mixed_core_row_le g (a' := 64) (b' := 30) (c' := 212336640)
    (order1920_mixed_core_le 1 (C := 4) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
    g_sixty_four_le_1068 g_thirty_le_four (by decide)

private theorem gWith_order1920_mixed_core_two_le :
    gWith (Order1920MixedCore 2) 1920 ≤ 33279285657600 :=
  order1920_mixed_core_row_le g (a' := 32) (b' := 60) (c' := 12079595520)
    (order1920_mixed_core_le 2 (C := 2) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
    g_thirty_two_le_ninety_five g_sixty_le_twenty_nine (by decide)

private theorem gWith_order1920_mixed_core_three_le :
    gWith (Order1920MixedCore 3) 1920 ≤ 49049763840 :=
  order1920_mixed_core_row_le g (a' := 16) (b' := 120) (c' := 11796480)
    (order1920_mixed_core_le 3 (C := 1) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
    g_sixteen_le_fourteen g_one_hundred_twenty_le_two_hundred_ninety_seven (by decide)

/-- The solvable order-1920 groups without a normal odd prime subgroup
contribute at most 34,235,503,922,160 classes. -/
theorem gWith_order1920_solvable_no_normal_odd_prime_le :
    gWith (fun G => Group.IsSolvable G ∧ ¬ HasNormalPrime 3 G ∧ ¬ HasNormalPrime 5 G) 1920 ≤
      34235503922160 := by
  let C (i : Fin 4) (G : FiniteGrp.{0}) :=
    if i.val = 0 then HasNormalSylowTwo G else Order1920MixedCore i.val G
  let cap : Fin 4 → ℕ := ![66374640, 907102126080, 33279285657600, 49049763840]
  have hC (i : Fin 4) : gWith (C i) 1920 ≤ cap i := by
    fin_cases i
    · exact gWith_order1920_normal_two_le
    · exact gWith_order1920_mixed_core_one_le
    · exact gWith_order1920_mixed_core_two_le
    · exact gWith_order1920_mixed_core_three_le
  have hcover := Higman.gWith_le_sum_of_order_cover
    (P := fun G => Group.IsSolvable G ∧ ¬ HasNormalPrime 3 G ∧ ¬ HasNormalPrime 5 G) C
    (n := 1920) (by
      intro G hG hg
      rcases order1920_solvable_core_cover G hG hg.1 hg.2.1 hg.2.2 with h | ⟨b, hb, hb', h⟩
      · exact ⟨0, h⟩
      · refine ⟨⟨b, by omega⟩, ?_⟩
        change (if b = 0 then HasNormalSylowTwo G else Order1920MixedCore b G)
        exact by simpa only [ite_eq_right (by omega : b ≠ 0)] using h)
  exact hcover.trans ((sum_le_sum fun i _ => hC i).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1920_solvable_no_normal_odd_prime_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1920_solvable_no_normal_odd_prime_le
