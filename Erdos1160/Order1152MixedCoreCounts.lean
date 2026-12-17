module

public import Erdos1160.Order1152CoreQuotientCount

import Erdos1160.Order1152CoreAutomorphismBounds
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderSeventyTwo
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderSixtyFourHighRank
import Erdos1160.OrderThirtySix
import Erdos1160.OrderTwicePrimeSquare

/-!
# Counts for the three possible mixed cores at order 1152
-/

@[expose] public section

namespace Erdos1160

private theorem order1152_order16_rank_ge_four_le :
    gWith (fun N : FiniteGrp.{0} => 4 ≤ Group.rank N) 16 ≤ 1 := by
  let C := cls (FiniteGrp.of (Multiplicative (Fin 4 → ZMod 2)))
  have hsub : classesWith (fun G : FiniteGrp.{0} => 4 ≤ Group.rank G) 16 ⊆ {C} := by
    rintro _ ⟨G, ⟨hcard, hrank⟩, rfl⟩
    have hP : IsPGroup 2 G := IsPGroup.of_card (n := 4) hcard
    have hr : Group.rank G = 4 :=
      le_antisymm (rank_le_of_card_two_pow G (a := 4) hcard) hrank
    obtain ⟨e⟩ := frattini_binary_coordinates hP
    have hsize : Nat.card G = Nat.card (G ⧸ frattini G) := by
      rw [card_frattini_quotient_two_pow_rank hP, hr, hcard]
      decide
    let q := QuotientGroup.mk' (frattini G)
    have hbij : Function.Bijective q :=
      (Nat.bijective_iff_surjective_and_card q).mpr ⟨QuotientGroup.mk'_surjective _, hsize⟩
    rw [hr] at e
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff _ _).2 ⟨(MulEquiv.ofBijective q hbij).trans e⟩)
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

private theorem order1152_core_mul_le {n a b aBound bBound factor bound : ℕ}
    (h : n ≤ a * (b * factor)) (ha : a ≤ aBound) (hb : b ≤ bBound)
    (hbound : aBound * (bBound * factor) = bound) : n ≤ bound := by
  calc
    n ≤ a * (b * factor) := h
    _ ≤ aBound * (bBound * factor) := Nat.mul_le_mul ha (Nat.mul_le_mul_right factor hb)
    _ = bound := hbound

/-- The mixed core of order 16 contributes at most 395,455,758,336 classes. -/
theorem order1152_core_three_le : gWith (Order1152CoreCase 3) 1152 ≤ 395455758336 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := order1152_core_counted_le 3 (fun N => 4 ≤ Group.rank N)
    (B := 9) (D := 256) (C := 1) (by decide)
    (fun N hN _ S => card_sylow_three_mulAut_le_nine_of_rank
      (IsPGroup.of_card hN) ((rank_le_of_card_two_pow N hN).trans (by decide)) S)
    (fun _ hN _ U => card_normalizerSylowTwo_le_two_pow hN U) (by decide)
  have ha : gWith (fun N : FiniteGrp.{0} => 4 ≤ Group.rank N) (2 ^ (7 - 3)) ≤ 1 :=
    order1152_order16_rank_ge_four_le
  have hb : g (2 ^ 3 * 9) ≤ 291 := g_seventy_two_le_two_hundred_ninety_one
  let factor : ℕ := 9 ^ 2 * 256 ^ 3 * 1 ^ (2 ^ 3 * 3)
  have hbound : 1 * (291 * factor) = 395455758336 := by norm_num [factor]
  refine (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans
    (order1152_core_mul_le (factor := factor) h ha hb hbound)
  rintro _ ⟨E, ⟨hE, hc⟩, rfl⟩
  exact ⟨E, ⟨hE, order1152_core_case_counted hc⟩, rfl⟩

/-- The mixed core of order 32 contributes at most 7,610,145,177,600 classes. -/
theorem order1152_core_two_le : gWith (Order1152CoreCase 2) 1152 ≤ 7610145177600 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := order1152_core_counted_le 2 (fun N => 4 ≤ Group.rank N)
    (B := 9) (D := 2 ^ 10) (C := 2) (by decide)
    (fun N hN _ S => card_sylow_three_mulAut_le_nine_of_rank
      (IsPGroup.of_card hN) (rank_le_of_card_two_pow N hN) S)
    (fun _ hN _ U => card_normalizerSylowTwo_order32_le hN U) (by decide)
  have ha : gWith (fun N : FiniteGrp.{0} => 4 ≤ Group.rank N) (2 ^ (7 - 2)) ≤ 7 :=
    g_thirty_two_rank_ge_four_le_seven
  have hb : g (2 ^ 2 * 9) ≤ 50 := g_thirty_six_le_fifty
  let factor : ℕ := 9 ^ 2 * (2 ^ 10) ^ 2 * 2 ^ (2 ^ 2 * 2)
  have hbound : 7 * (50 * factor) = 7610145177600 := by norm_num [factor]
  refine (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans
    (order1152_core_mul_le (factor := factor) h ha hb hbound)
  rintro _ ⟨E, ⟨hE, hc⟩, rfl⟩
  exact ⟨E, ⟨hE, order1152_core_case_counted hc⟩, rfl⟩

/-- The mixed core of order 64 contributes at most 1,951,798,394,880 classes. -/
theorem order1152_core_one_le : gWith (Order1152CoreCase 1) 1152 ≤ 1951798394880 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R (N : FiniteGrp.{0}) := Group.rank N ≤ 5
  let U (N : FiniteGrp.{0}) := Group.rank N = 6
  let A := classesWith (Order1152CoreCounted 1 R) 1152
  let B := classesWith (Order1152CoreCounted 1 U) 1152
  have hcover : classesWith (Order1152CoreCase 1) 1152 ⊆ A ∪ B := by
    rintro _ ⟨E, ⟨hE, hc⟩, rfl⟩
    obtain ⟨N, hN, _, hQ⟩ := order1152_core_case_counted hc
    by_cases hr : R N
    · exact Or.inl ⟨E, ⟨hE, N, hN, hr, hQ⟩, rfl⟩
    · have hr' : U N := by
        have h := rank_le_of_card_two_pow N hN
        change Group.rank N ≤ 6 at h
        change ¬ Group.rank N ≤ 5 at hr
        unfold U
        omega
      exact Or.inr ⟨E, ⟨hE, N, hN, hr', hQ⟩, rfl⟩
  have hA : A.ncard ≤ 1068 * (5 * (9 ^ 2 * 2 ^ 18 * 4 ^ 2)) := by
    have h := order1152_core_counted_le 1 R (B := 9) (D := 2 ^ 18) (C := 4) (by decide)
      (fun N hN hr S => card_sylow_three_mulAut_le_nine_of_rank (IsPGroup.of_card hN) hr S)
      (fun _ hN _ U => card_normalizerSylowTwo_le_two_pow hN U) (by decide)
    have hR : gWith R 64 ≤ 1068 :=
      (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 64)).trans g_sixty_four_le_1068
    exact h.trans (Nat.mul_le_mul hR (Nat.mul_le_mul_right _ g_eighteen_le_five))
  have hB : B.ncard ≤ 1 * (5 * (81 ^ 2 * 2 ^ 18 * 4 ^ 2)) := by
    have h := order1152_core_counted_le 1 U (B := 81) (D := 2 ^ 18) (C := 4) (by decide)
      (fun N hN hr S => by
        have hS := card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card hN) S
        change Group.rank N = 6 at hr
        rw [hr] at hS
        have hEq : 3 ^ (6 / 2 + ((6 : ℕ) / 2).factorial.factorization 3) = 81 := by decide +kernel
        rw [hEq] at hS
        exact Nat.le_of_dvd (by decide) hS)
      (fun _ hN _ U => card_normalizerSylowTwo_le_two_pow hN U) (by decide)
    exact h.trans (Nat.mul_le_mul g_sixty_four_rank_six_le_one
      (Nat.mul_le_mul_right _ g_eighteen_le_five))
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 1951798394880 := by omega

end Erdos1160
