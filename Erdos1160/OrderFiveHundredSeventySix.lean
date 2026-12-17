module

public import Erdos1160.Definitions

import Erdos1160.Order576NormalNine
import Erdos1160.Order576NormalThree
import Erdos1160.Order576NormalTwo
import Erdos1160.Order1152CoreAutomorphismBounds
import all Erdos1160.Order1152MixedCoreCounts
import all Erdos1160.Order1152SylowCore
import all Erdos1160.OrderTwoHundredEightyEightSylow

/-!
# Groups of order 576

The normal Sylow two, order-three, and order-nine families leave two
mixed Sylow two cores. Faithfulness of the Hall action forces each
remaining core to have rank at least four.
-/

@[expose] public section

namespace Erdos1160

private abbrev RankAtLeastFour (N : FiniteGrp.{0}) : Prop := 4 ≤ Group.rank N

private theorem order576_normal_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 576) :
    HasNormalSylowTwo G ∨ HasNormalPrime 3 G ∨
      (∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9) ∨
      ∃ b, (b = 1 ∨ b = 2) ∧ HallNineCoreCounted 6 b RankAtLeastFour G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_nine (a := 6) hG
  let P : Sylow 2 G := default
  let K := P.normalCore
  by_cases hnormal : HasNormalSylowTwo G
  · exact Or.inl hnormal
  by_cases hthree : HasNormalPrime 3 G
  · exact Or.inr (Or.inl hthree)
  by_cases hnine : ∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9
  · exact Or.inr (Or.inr (Or.inl hnine))
  obtain ⟨b, hb6, hQ, _⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen P
    (a := 6) (Or.inl rfl) hG
  have hKcard : Nat.card K = 2 ^ (6 - b) := by
    have hM := K.card_mul_index
    rw [K.index_eq_card, hQ, hG] at hM
    have hpow : 2 ^ (6 - b) * (2 ^ b * 9) = 576 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb6]
      decide
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hM.trans hpow.symm)
  have hb1 : 1 ≤ b := by
    by_contra! hb
    have hb0 : b = 0 := by omega
    have hPcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 6) hG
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
  have hKr : Group.rank K ≤ 6 - b := rank_le_of_card_two_pow K hKcard
  have hcases : b = 1 ∨ b = 2 := by omega
  exact Or.inr (Or.inr (Or.inr ⟨b, hcases, FiniteGrp.of K, hKcard, hr,
    FiniteGrp.of (G ⧸ K), hQ, hthree, hnine, ⟨H, hHn, hH⟩,
    ⟨extensionOfQuotient K (MulEquiv.refl _)⟩⟩))

private theorem order576_core_one_le :
    gWith (HallNineCoreCounted 6 1 RankAtLeastFour) 576 ≤ 11612160 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hall_nine_core_counted_le 6 1 RankAtLeastFour (B := 9) (D := 2 ^ 10) (C := 2)
    (by decide)
    (fun N hN _ S => card_sylow_three_mulAut_le_nine_of_rank (IsPGroup.of_card hN)
      (rank_le_of_card_two_pow N hN) S)
    (fun _ hN _ U => card_normalizerSylowTwo_order32_le hN U) (by decide)
  have ha : gWith RankAtLeastFour (2 ^ (6 - 1)) ≤ 7 := g_thirty_two_rank_ge_four_le_seven
  have hb : g (2 ^ 1 * 9) ≤ 5 := g_eighteen_le_five
  let factor : ℕ := 9 ^ 2 * (2 ^ 10) ^ 1 * 2 ^ (2 ^ 1 * 1)
  have hbound : 7 * (5 * factor) = 11612160 := by norm_num [factor]
  exact order1152_core_mul_le (factor := factor) h ha hb hbound

private theorem order576_core_two_mul_le {n a b factor bound : ℕ}
    (h : n ≤ a * (b * factor)) (ha : a ≤ 1) (hb : b ≤ 50)
    (hbound : 50 * factor = bound) : n ≤ bound := by
  calc
    n ≤ a * (b * factor) := h
    _ ≤ 1 * (50 * factor) := Nat.mul_le_mul ha (Nat.mul_le_mul_right factor hb)
    _ = 50 * factor := Nat.one_mul _
    _ = bound := hbound

private theorem order576_core_two_le :
    gWith (HallNineCoreCounted 6 2 RankAtLeastFour) 576 ≤ 265420800 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hall_nine_core_counted_le 6 2 RankAtLeastFour (B := 9) (D := 256) (C := 1)
    (by decide)
    (fun N hN _ S => card_sylow_three_mulAut_le_nine_of_rank (IsPGroup.of_card hN)
      ((rank_le_of_card_two_pow N hN).trans (by decide)) S)
    (fun _ hN _ U => card_normalizerSylowTwo_le_two_pow hN U) (by decide)
  have ha : gWith RankAtLeastFour (2 ^ (6 - 2)) ≤ 1 := order1152_order16_rank_ge_four_le
  have hb : g (2 ^ 2 * 9) ≤ 50 := g_thirty_six_le_fifty
  let factor : ℕ := 9 ^ 2 * 256 ^ 2 * 1 ^ (2 ^ 2 * 2)
  have hbound : 50 * factor = 265420800 := by norm_num [factor]
  exact order576_core_two_mul_le (factor := factor) h ha hb hbound

/-- There are at most 1,415,015,256 groups of order 576 up to isomorphism. -/
theorem g_order576_le : g 576 ≤ 1415015256 := by
  let A := classesWith HasNormalSylowTwo 576
  let B := classesWith (HasNormalPrime 3) 576
  let C := classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 576
  let D := classesWith (HallNineCoreCounted 6 1 RankAtLeastFour) 576
  let E := classesWith (HallNineCoreCounted 6 2 RankAtLeastFour) 576
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 576} ⊆ A ∪ (B ∪ (C ∪ (D ∪ E))) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order576_normal_cases G hG with h | h | h | ⟨b, hb, h⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · rcases hb with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)))
  have hfin : (A ∪ (B ∪ (C ∪ (D ∪ E)))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union (classesWith_finite _ _))))
  have hA : A.ncard ≤ 14014296 := order576_normal_two_le
  have hB : B.ncard ≤ 4020480 := order576_normal_three_le
  have hC : C.ncard ≤ 1119947520 := order576_normal_nine_le
  have hD : D.ncard ≤ 11612160 := order576_core_one_le
  have hE : E.ncard ≤ 265420800 := order576_core_two_le
  have hDE := Set.ncard_union_le D E
  have hCDE := Set.ncard_union_le C (D ∪ E)
  have hBCDE := Set.ncard_union_le B (C ∪ (D ∪ E))
  have hABCDE := Set.ncard_union_le A (B ∪ (C ∪ (D ∪ E)))
  exact (Set.ncard_le_ncard hcover hfin).trans (by omega)

/-- A power-of-two bound for the order-576 count. -/
theorem g_order576_le_two_pow31 : g 576 ≤ 2 ^ 31 :=
  g_order576_le.trans (by decide)

/-- info: 'Erdos1160.g_order576_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_order576_le

end Erdos1160
