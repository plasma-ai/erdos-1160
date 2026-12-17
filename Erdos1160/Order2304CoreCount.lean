module

public import Erdos1160.Order1152CoreQuotientCount
public import Erdos1160.Order2304NormalSubgroups

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.NineSolvable
import Erdos1160.Order1152CoreAutomorphismBounds
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderOneHundredFortyFourSharp
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderSeventyTwo
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderSixtyFourHighRank
import Erdos1160.OrderSixtyFourRankFiveCount
import Erdos1160.OrderThirtySix
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.SolvableOddCoreQuotient
import all Erdos1160.Order1152MixedCoreCounts
import all Erdos1160.Order1152SylowCore
import all Erdos1160.OrderTwoHundredEightyEightSylow

/-!
# Upper bounds for the Sylow core cases at order 2304

The mixed cores have orders 128, 64, 32 or 16. The rank of the
order-64 core controls its automorphism contribution.
-/

@[expose] public section

namespace Erdos1160

/-- The generator rank restriction in the mixed Sylow two core cases. -/
abbrev Order2304CoreRank (N : FiniteGrp.{0}) : Prop := 4 ≤ Group.rank N

/-- Every group of order 2304 has one of the stated normal subgroups or
a mixed Sylow two core of order 16, 32, 64 or 128. -/
theorem order2304_normal_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 2304) :
    HasNormalSylowTwo G ∨ HasNormalPrime 3 G ∨
      (∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9) ∨
      ∃ b, (1 ≤ b ∧ b ≤ 4) ∧ HallNineCoreCounted 8 b Order2304CoreRank G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_nine (a := 8) hG
  let P : Sylow 2 G := default
  let K := P.normalCore
  by_cases hnormal : HasNormalSylowTwo G
  · exact Or.inl hnormal
  by_cases hthree : HasNormalPrime 3 G
  · exact Or.inr (Or.inl hthree)
  by_cases hnine : ∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9
  · exact Or.inr (Or.inr (Or.inl hnine))
  obtain ⟨b, hb8, hQ, _⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen P
    (a := 8) (Or.inl rfl) hG
  have hKcard : Nat.card K = 2 ^ (8 - b) := by
    have hM := K.card_mul_index
    rw [K.index_eq_card, hQ, hG] at hM
    have hpow : 2 ^ (8 - b) * (2 ^ b * 9) = 2304 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb8]
      decide
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hM.trans hpow.symm)
  have hb1 : 1 ≤ b := by
    by_contra! hb
    have hb0 : b = 0 := by omega
    have hPcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 8) hG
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
  have hKr : Group.rank K ≤ 8 - b := rank_le_of_card_two_pow K hKcard
  have hcases : 1 ≤ b ∧ b ≤ 4 := by omega
  exact Or.inr (Or.inr (Or.inr ⟨b, hcases, FiniteGrp.of K, hKcard, hr,
    FiniteGrp.of (G ⧸ K), hQ, hthree, hnine, ⟨H, hHn, hH⟩,
    ⟨extensionOfQuotient K (MulEquiv.refl _)⟩⟩))

/-- Bound the binary normalizer through its Frattini image and kernel. -/
theorem card_normalizerSylowTwo_binary_le_of_rank {N : Type} [Group N] [Finite N]
    {n : ℕ} (hN : Nat.card N = 2 ^ n) (U : Subgroup (MulAut N)) :
    Nat.card (normalizerSylowTwo U) ≤
      2 ^ (Group.rank N * (Group.rank N - 1) / 2 + Group.rank N * (n - Group.rank N)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N))
    DFunLike.coe_injective
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := n) hN
  let d := Group.rank N
  let f := frattiniQuotientMulAut N
  obtain ⟨S, hUS⟩ := (isPGroup_normalizerSylowTwo U).exists_le_sylow
  obtain ⟨T, hST⟩ := (S.isPGroup'.map f).exists_le_sylow
  let t : Set (MulAut (N ⧸ frattini N)) := T
  let j (s : S) : (f ⁻¹' t : Set (MulAut N)) :=
    ⟨s, hST (Subgroup.mem_map_of_mem f s.property)⟩
  have hj : Function.Injective j := by
    intro a b h
    exact Subtype.ext (congrArg (fun r : (f ⁻¹' t : Set (MulAut N)) => (r : MulAut N)) h)
  have ht : Nat.card t = 2 ^ (d * (d - 1) / 2) := by
    change Nat.card T = _
    rw [T.card_eq_multiplicity, card_mulAut_frattini_quotient_eq_glCard hp,
      Higman.factorization_glCard_two]
  calc
    _ ≤ Nat.card S := Subgroup.card_le_of_le hUS
    _ ≤ Nat.card (f ⁻¹' t : Set (MulAut N)) := Nat.card_le_card_of_injective j hj
    _ ≤ Nat.card t * 2 ^ (d * (n - d)) := card_preimage_frattiniQuotientMulAut_le N hp hN t
    _ = _ := by rw [ht, ← pow_add]

private theorem card_normalizerSylowTwo_order64_le_of_rank {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 64) (U : Subgroup (MulAut N)) :
    Nat.card (normalizerSylowTwo U) ≤
      2 ^ (Group.rank N * (Group.rank N - 1) / 2 + Group.rank N * (6 - Group.rank N)) :=
  card_normalizerSylowTwo_binary_le_of_rank (n := 6) hN U

private theorem card_sylow_three_mulAut_le_eighty_one_of_rank {N : Type} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (hR : Group.rank N ≤ 7) (S : Sylow 3 (MulAut N)) :
    Nat.card S ≤ 81 := by
  have hcap : ∀ r : Fin 8,
      3 ^ (r.val / 2 + (r.val / 2).factorial.factorization 3) ≤ 81 := by
    decide +kernel
  exact (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini hN S)).trans
    (hcap ⟨Group.rank N, Nat.lt_succ_of_le hR⟩)

private theorem order2304_core_one_le :
    gWith (HallNineCoreCounted 8 1 Order2304CoreRank) 2304 ≤ 5772807388696412160 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hall_nine_core_counted_le 8 1 Order2304CoreRank (B := 81) (D := 2 ^ 24) (C := 8)
    (by decide)
    (fun N hN _ S => card_sylow_three_mulAut_le_eighty_one_of_rank
      (IsPGroup.of_card hN) (rank_le_of_card_two_pow N hN) S)
    (fun _ hN _ U => card_normalizerSylowTwo_le_two_pow hN U) (by decide)
  have hK : gWith Order2304CoreRank (2 ^ (8 - 1)) ≤ 163888 :=
    (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans
      g_one_hundred_twenty_eight_le
  have hb : g (2 ^ 1 * 9) ≤ 5 := g_eighteen_le_five
  let factor : ℕ := 81 ^ 2 * (2 ^ 24) ^ 1 * 8 ^ (2 ^ 1 * 1)
  have hbound : 163888 * (5 * factor) = 5772807388696412160 := by norm_num [factor]
  exact order1152_core_mul_le (factor := factor) h hK hb hbound

private theorem order2304_core_two_le :
    gWith (HallNineCoreCounted 8 2 Order2304CoreRank) 2304 ≤ 101172661941436416000 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R (r : ℕ) (N : FiniteGrp.{0}) := Group.rank N = r
  let A := classesWith (HallNineCoreCounted 8 2 (R 4)) 2304
  let B := classesWith (HallNineCoreCounted 8 2 (R 5)) 2304
  let C := classesWith (HallNineCoreCounted 8 2 (R 6)) 2304
  have hcover : classesWith (HallNineCoreCounted 8 2 Order2304CoreRank) 2304 ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨E, ⟨hE, N, hN, hlo, hQ⟩, rfl⟩
    have hhi := rank_le_of_card_two_pow N hN
    change Group.rank N ≤ 6 at hhi
    change 4 ≤ Group.rank N at hlo
    have hr : Group.rank N = 4 ∨ Group.rank N = 5 ∨ Group.rank N = 6 := by omega
    rcases hr with hr | hr | hr
    · exact Or.inl ⟨E, ⟨hE, N, hN, hr, hQ⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨E, ⟨hE, N, hN, hr, hQ⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨E, ⟨hE, N, hN, hr, hQ⟩, rfl⟩)
  have hA : A.ncard ≤ 76093241516516966400 := by
    have h := hall_nine_core_counted_le 8 2 (R 4) (B := 9) (D := 2 ^ 14) (C := 4)
      (by decide)
      (fun N hN hr S => card_sylow_three_mulAut_le_nine_of_rank (IsPGroup.of_card hN)
        (show Group.rank N ≤ 5 from (show Group.rank N = 4 from hr).le.trans (by decide)) S)
      (fun N hN hr U => by
        have h := card_normalizerSylowTwo_order64_le_of_rank hN U
        change Group.rank N = 4 at hr
        rw [hr] at h
        exact h) (by decide)
    have hK : gWith (R 4) (2 ^ (8 - 2)) ≤ 1068 :=
      (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans
        g_sixty_four_le_1068
    have hb : g (2 ^ 2 * 9) ≤ 50 := g_thirty_six_le_fifty
    let factor : ℕ := 9 ^ 2 * (2 ^ 14) ^ 2 * 4 ^ (2 ^ 2 * 2)
    have hbound : 1068 * (50 * factor) = 76093241516516966400 := by norm_num [factor]
    exact order1152_core_mul_le (factor := factor) h hK hb hbound
  have hB : B.ncard ≤ 1994953897436774400 := by
    have h := hall_nine_core_counted_le 8 2 (R 5) (B := 9) (D := 2 ^ 15) (C := 4)
      (by decide)
      (fun N hN hr S => card_sylow_three_mulAut_le_nine_of_rank (IsPGroup.of_card hN)
        (show Group.rank N = 5 from hr).le S)
      (fun N hN hr U => by
        have h := card_normalizerSylowTwo_order64_le_of_rank hN U
        change Group.rank N = 5 at hr
        rw [hr] at h
        exact h) (by decide)
    have hK : gWith (R 5) (2 ^ (8 - 2)) ≤ 7 := g_sixty_four_rank_five_le_seven
    have hb : g (2 ^ 2 * 9) ≤ 50 := g_thirty_six_le_fifty
    let factor : ℕ := 9 ^ 2 * (2 ^ 15) ^ 2 * 4 ^ (2 ^ 2 * 2)
    have hbound : 7 * (50 * factor) = 1994953897436774400 := by norm_num [factor]
    exact order1152_core_mul_le (factor := factor) h hK hb hbound
  have hC : C.ncard ≤ 23084466527482675200 := by
    have h := hall_nine_core_counted_le 8 2 (R 6) (B := 81) (D := 2 ^ 15) (C := 4)
      (by decide)
      (fun N hN hr S => card_sylow_three_mulAut_le_eighty_one_of_rank (IsPGroup.of_card hN)
        (show Group.rank N ≤ 7 from (show Group.rank N = 6 from hr).le.trans (by decide)) S)
      (fun N hN hr U => by
        have h := card_normalizerSylowTwo_order64_le_of_rank hN U
        change Group.rank N = 6 at hr
        rw [hr] at h
        exact h) (by decide)
    have hK : gWith (R 6) (2 ^ (8 - 2)) ≤ 1 := g_sixty_four_rank_six_le_one
    have hb : g (2 ^ 2 * 9) ≤ 50 := g_thirty_six_le_fifty
    let factor : ℕ := 81 ^ 2 * (2 ^ 15) ^ 2 * 4 ^ (2 ^ 2 * 2)
    have hbound : 1 * (50 * factor) = 23084466527482675200 := by norm_num [factor]
    exact order1152_core_mul_le (factor := factor) h hK hb hbound
  have hBC := Set.ncard_union_le B C
  have hABC := Set.ncard_union_le A (B ∪ C)
  exact (Set.ncard_le_ncard hcover
    ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _)))).trans
    (by omega)

private theorem order2304_core_three_le :
    gWith (HallNineCoreCounted 8 3 Order2304CoreRank) 2304 ≤ 2972321710868998914048 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hall_nine_core_counted_le 8 3 Order2304CoreRank (B := 9) (D := 2 ^ 10) (C := 2)
    (by decide)
    (fun N hN _ S => card_sylow_three_mulAut_le_nine_of_rank (IsPGroup.of_card hN)
      (rank_le_of_card_two_pow N hN) S)
    (fun _ hN _ U => card_normalizerSylowTwo_order32_le hN U) (by decide)
  have hK : gWith Order2304CoreRank (2 ^ (8 - 3)) ≤ 7 := g_thirty_two_rank_ge_four_le_seven
  have hb : g (2 ^ 3 * 9) ≤ 291 := g_seventy_two_le_two_hundred_ninety_one
  let factor : ℕ := 9 ^ 2 * (2 ^ 10) ^ 3 * 2 ^ (2 ^ 3 * 3)
  have hbound : 7 * (291 * factor) = 2972321710868998914048 := by norm_num [factor]
  exact order1152_core_mul_le (factor := factor) h hK hb hbound

private theorem order2304_core_four_le :
    gWith (HallNineCoreCounted 8 4 Order2304CoreRank) 2304 ≤ 1082640996237312 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hall_nine_core_counted_le 8 4 Order2304CoreRank (B := 9) (D := 256) (C := 1)
    (by decide)
    (fun N hN _ S => card_sylow_three_mulAut_le_nine_of_rank (IsPGroup.of_card hN)
      ((rank_le_of_card_two_pow N hN).trans (by decide)) S)
    (fun _ hN _ U => card_normalizerSylowTwo_le_two_pow hN U) (by decide)
  have hK : gWith Order2304CoreRank (2 ^ (8 - 4)) ≤ 1 := order1152_order16_rank_ge_four_le
  have hb : g (2 ^ 4 * 9) ≤ 3112 := g_one_hundred_forty_four_le_3112
  let factor : ℕ := 9 ^ 2 * 256 ^ 4 * 1 ^ (2 ^ 4 * 4)
  have hbound : 1 * (3112 * factor) = 1082640996237312 := by norm_num [factor]
  exact order1152_core_mul_le (factor := factor) h hK hb hbound

/-- A bound on the mixed Sylow two core of order 32 completes the order-2304 count. -/
theorem g_order2304_le_of_core_three {M : ℕ}
    (hM : gWith (HallNineCoreCounted 8 3 Order2304CoreRank) 2304 ≤ M) :
    g 2304 ≤ 115392004692235941674 + M := by
  let A := classesWith HasNormalSylowTwo 2304
  let B := classesWith HasNormalThree 2304
  let C := classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 2304
  let D := classesWith (HallNineCoreCounted 8 1 Order2304CoreRank) 2304
  let E := classesWith (HallNineCoreCounted 8 2 Order2304CoreRank) 2304
  let F := classesWith (HallNineCoreCounted 8 3 Order2304CoreRank) 2304
  let H := classesWith (HallNineCoreCounted 8 4 Order2304CoreRank) 2304
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 2304} ⊆
      A ∪ (B ∪ (C ∪ (D ∪ (E ∪ (F ∪ H))))) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order2304_normal_cases G hG with h | h | h | ⟨b, ⟨hb1, hb4⟩, h⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · interval_cases b
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)))))
  have hfin : (A ∪ (B ∪ (C ∪ (D ∪ (E ∪ (F ∪ H)))))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union
        ((classesWith_finite _ _).union (classesWith_finite _ _))))))
  have hA : A.ncard ≤ 232216238763306 := order2304_normal_two_le
  have hB : B.ncard ≤ 20666294353152 := order2304_normal_three_le
  have hC : C.ncard ≤ 8445199838573759744 := order2304_normal_nine_le
  have hD : D.ncard ≤ 5772807388696412160 := order2304_core_one_le
  have hE : E.ncard ≤ 101172661941436416000 := order2304_core_two_le
  have hF : F.ncard ≤ M := hM
  have hH : H.ncard ≤ 1082640996237312 := order2304_core_four_le
  have hFH := Set.ncard_union_le F H
  have hEFH := Set.ncard_union_le E (F ∪ H)
  have hDEFH := Set.ncard_union_le D (E ∪ (F ∪ H))
  have hCDEFH := Set.ncard_union_le C (D ∪ (E ∪ (F ∪ H)))
  have hBCDEFH := Set.ncard_union_le B (C ∪ (D ∪ (E ∪ (F ∪ H))))
  have hABCDEFH := Set.ncard_union_le A (B ∪ (C ∪ (D ∪ (E ∪ (F ∪ H)))))
  exact (Set.ncard_le_ncard hcover hfin).trans (by omega)

/-- The bound obtained from the uniform normalizer count for every mixed core. -/
theorem g_order2304_le : g 2304 ≤ 3087713715561234855722 :=
  g_order2304_le_of_core_three order2304_core_three_le

end Erdos1160

/--
info: 'Erdos1160.g_order2304_le_of_core_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2304_le_of_core_three

/-- info: 'Erdos1160.g_order2304_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2304_le
