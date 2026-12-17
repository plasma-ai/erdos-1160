module

public import Erdos1160.PointwiseSix
import Erdos1160.OrderFortyFive
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderThirtySharp

/-!
# Ordinary orders in the first cumulative comparison

Prime-order Sylow subgroups and the small-order counts bound the contribution
of the orders covered by the table below.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem g_prime_cofactor_le {p m B : ℕ}
    (hp : p.Prime) (hmpos : 0 < m) (hcop : p.Coprime m)
    (hcount : ∀ d : Fin (m + 1), (d : ℕ) ∣ m → (d : ℕ) ≡ 1 [MOD p] → (d : ℕ) = 1)
    (hB : g m ≤ B) : g (p * m) ≤ m * B :=
  (g_prime_mul_le_of_unique_sylow_count hp hcop fun d hd hm =>
    hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hmpos hd)⟩ hd hm).trans
    (Nat.mul_le_mul_left _ hB)

private theorem g_prime_cofactor_le_of_trivial_action {p m B : ℕ}
    (hp : p.Prime) (hmpos : 0 < m) (hcop : p.Coprime m) (hact : m.Coprime (p - 1))
    (hcount : ∀ d : Fin (m + 1), (d : ℕ) ∣ m → (d : ℕ) ≡ 1 [MOD p] → (d : ℕ) = 1)
    (hB : g m ≤ B) : g (p * m) ≤ B := by
  let : Fact p.Prime := ⟨hp⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = p * m} =
      {G : FiniteGrp.{0} | Nat.card G = p * m ∧ HasNormalPrime p G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_prime_of_unique_sylow_count hp hcop
      (fun d hd hm => hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hmpos hd)⟩ hd hm) h⟩,
      And.left⟩
  have hclasses : g (p * m) = gWith (HasNormalPrime p) (p * m) := by
    unfold g gWith
    rw [horders]
  let C := CyclicPrime p
  have hC : Nat.card C = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : IsCyclic C := isCyclic_of_prime_card hC
  have hcard : Nat.card (MulAut C) = p - 1 := by
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime hp]
  rw [hclasses]
  refine (normal_prime_classes_le_of_actions_le p m 1 hcop
    (fun P hP => ?_)).trans ((one_mul (g m)).symm ▸ hB)
  have htriv (f : P →* MulAut C) : f = 1 := by
    apply MonoidHom.range_eq_bot_iff.mp
    apply Subgroup.card_eq_one.mp
    have hdP := Subgroup.card_range_dvd f
    have hdC := f.range.card_subgroup_dvd_card
    rw [hP] at hdP
    rw [hcard] at hdC
    exact Nat.dvd_one.mp (hact ▸ Nat.dvd_gcd hdP hdC)
  let : Subsingleton (P →* MulAut C) := ⟨fun f k => (htriv f).trans (htriv k).symm⟩
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

/-- These orders are left to separate estimates in the cumulative comparison. -/
def strictSevenExceptionalOrders : Finset ℕ :=
  {64, 72, 75, 80, 81, 90, 96, 100, 105, 108, 112, 120, 125}

private def strictSevenOrdinaryCap (n : ℕ) : ℕ :=
  ([
    0, 1, 1, 1, 2, 1, 2, 1, 5, 2, 2, 1, 7, 1, 2, 1,
    14, 1, 5, 1, 8, 3, 2, 1, 33, 2, 2, 5, 8, 1, 4, 1,
    95, 1, 2, 1, 50, 1, 2, 3, 40, 1, 12, 1, 8, 2, 2, 1,
    63, 2, 5, 1, 8, 1, 30, 5, 50, 3, 2, 1, 29, 1, 2, 18,
    0, 1, 12, 1, 8, 1, 20, 1, 0, 1, 2, 0, 8, 1, 12, 1,
    0, 0, 2, 1, 84, 1, 2, 1, 40, 1, 0, 1, 8, 3, 2, 1,
    0, 1, 5, 2, 0, 1, 12, 1, 40, 0, 2, 1, 0, 1, 20, 3,
    0, 1, 12, 1, 8, 18, 2, 1, 0, 2, 2, 1, 8, 0, 90, 1
  ] : List ℕ)[n]?.getD 0

private def strictSevenCofactorPrime (n : ℕ) : ℕ :=
  ([
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0,
    0, 11, 0, 5, 0, 0, 0, 13, 0, 0, 7, 0, 11, 0, 0, 0,
    0, 0, 0, 17, 13, 0, 0, 11, 0, 19, 0, 0, 0, 0, 0, 7,
    0, 13, 11, 0, 17, 23, 7, 0, 0, 0, 0, 0, 19, 11, 13, 0,
    0, 0, 0, 0, 7, 17, 0, 29, 11, 0, 0, 13, 23, 31, 0, 19,
    0, 0, 0, 11, 0, 0, 17, 0, 13, 0, 0, 0, 0, 0, 11, 37,
    0, 0, 19, 23, 29, 13, 0, 17, 0, 0, 0, 41, 31, 0, 7, 0
  ] : List ℕ)[n]?.getD 0

private def strictSevenDirectOrders : Finset ℕ :=
  {1, 4, 6, 8, 9, 12, 15, 16, 18, 24, 27, 30, 32, 36, 40, 45, 48, 54, 56, 60}

private theorem g_strict_seven_direct_le {n : ℕ} (h : n ∈ strictSevenDirectOrders) :
    g n ≤ strictSevenOrdinaryCap n := by
  simp only [strictSevenDirectOrders, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change g 1 ≤ 1
    exact g_one.le
  · change g 4 ≤ 2
    exact g_four.le
  · change g 6 ≤ 2
    exact g_six.le
  · change g 8 ≤ 5
    exact g_eight_le_five
  · change g 9 ≤ 2
    exact g_nine.le
  · change g 12 ≤ 7
    exact g_twelve_le_seven
  · change g 15 ≤ 1
    exact g_fifteen.le
  · change g 16 ≤ 14
    exact g_sixteen_le_fourteen
  · change g 18 ≤ 5
    exact g_eighteen_le_five
  · change g 24 ≤ 33
    exact g_twenty_four_le_thirty_three
  · change g 27 ≤ 5
    exact g_twenty_seven.le
  · change g 30 ≤ 4
    exact g_thirty_le_four
  · change g 32 ≤ 95
    exact g_thirty_two_le_ninety_five
  · change g 36 ≤ 50
    exact g_thirty_six_le_fifty
  · change g 40 ≤ 40
    exact g_forty_le.trans (Nat.mul_le_mul_left 8 g_eight_le_five)
  · change g 45 ≤ 2
    exact g_forty_five_le_two
  · change g 48 ≤ 63
    exact g_forty_eight_le_sixty_three
  · change g 54 ≤ 30
    exact g_fifty_four_le_thirty
  · change g 56 ≤ 50
    exact g_fifty_six_le_fifty
  · change g 60 ≤ 29
    exact g_sixty_le_twenty_nine

private def StrictSevenArithmeticCheck (n : ℕ) : Prop :=
  let B := strictSevenOrdinaryCap n
  let p := strictSevenCofactorPrime n
  let m := n / p
  n ∈ strictSevenDirectOrders ∨
    (n.Prime ∧ 1 ≤ B) ∨
    (n.sqrt.Prime ∧ n.sqrt ^ 2 = n ∧ 2 ≤ B) ∨
    ((n / 2).Prime ∧ 2 < n / 2 ∧ 2 * (n / 2) = n ∧ 2 ≤ B) ∨
    ((n / 2).sqrt.Prime ∧ 2 < (n / 2).sqrt ∧ 2 * (n / 2).sqrt ^ 2 = n ∧ 5 ≤ B) ∨
    (p.Prime ∧ 0 < m ∧ m < n ∧ p * m = n ∧ p.Coprime m ∧
      (∀ d : Fin (m + 1), (d : ℕ) ∣ m → (d : ℕ) ≡ 1 [MOD p] → (d : ℕ) = 1) ∧
      (if m.Coprime (p - 1) then 1 else m) * strictSevenOrdinaryCap m ≤ B)

private instance (n : ℕ) : Decidable (StrictSevenArithmeticCheck n) := by
  unfold StrictSevenArithmeticCheck
  infer_instance

private theorem strict_seven_arithmetic_check (n : Fin 128) :
    1 ≤ n.val → n.val ∉ strictSevenExceptionalOrders → StrictSevenArithmeticCheck n := by
  revert n
  decide +kernel

private theorem strict_seven_cofactor_ordinary (n : Fin 128)
    (hn : 1 ≤ n.val) (he : n.val ∉ strictSevenExceptionalOrders)
    (hcofactor : strictSevenCofactorPrime n ≠ 0) :
    n.val / strictSevenCofactorPrime n ∉ strictSevenExceptionalOrders := by
  revert n
  decide +kernel

private theorem g_strict_seven_ordinary_le {n : ℕ}
    (hn : 1 ≤ n) (h128 : n < 128) (he : n ∉ strictSevenExceptionalOrders) :
    g n ≤ strictSevenOrdinaryCap n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcheck := strict_seven_arithmetic_check ⟨n, h128⟩ hn he
    unfold StrictSevenArithmeticCheck at hcheck
    dsimp only at hcheck
    rcases hcheck with h | ⟨hp, hb⟩ | ⟨hp, hn, hb⟩ | ⟨hp, h2, hn, hb⟩ |
      ⟨hp, h2, hn, hb⟩ | ⟨hp, hmpos, hmn, hprod, hcop, hcount, hb⟩
    · exact g_strict_seven_direct_le h
    · exact (g_prime hp).le.trans hb
    · exact (hn ▸ (g_prime_sq hp).le).trans hb
    · exact (hn ▸ g_twice_prime_le_two hp h2).trans hb
    · exact (hn ▸ g_twice_prime_sq_le_five hp (ne_of_gt h2)).trans hb
    let p := strictSevenCofactorPrime n
    let m := n / p
    have hm : g m ≤ strictSevenOrdinaryCap m := ih m hmn hmpos (hmn.trans h128)
      (strict_seven_cofactor_ordinary ⟨n, h128⟩ hn he hp.ne_zero)
    change (if m.Coprime (p - 1) then 1 else m) * strictSevenOrdinaryCap m ≤
      strictSevenOrdinaryCap n at hb
    by_cases hact : m.Coprime (p - 1)
    · rw [ite_eq_left hact, one_mul] at hb
      calc
        g n = g (p * m) := congrArg g hprod.symm
        _ ≤ strictSevenOrdinaryCap m :=
          g_prime_cofactor_le_of_trivial_action hp hmpos hcop hact hcount hm
        _ ≤ strictSevenOrdinaryCap n := hb
    · rw [ite_eq_right hact] at hb
      calc
        g n = g (p * m) := congrArg g hprod.symm
        _ ≤ m * strictSevenOrdinaryCap m := g_prime_cofactor_le hp hmpos hcop hcount hm
        _ ≤ strictSevenOrdinaryCap n := hb

/-- The listed orders below 128 contribute at most 1016 group classes. -/
theorem sum_g_below_128_ordinary_le :
    (∑ n ∈ Ico 1 128 with n ∉ strictSevenExceptionalOrders, g n) ≤ 1016 := by
  calc
    _ ≤ ∑ n ∈ Ico 1 128 with n ∉ strictSevenExceptionalOrders, strictSevenOrdinaryCap n := by
      apply sum_le_sum
      intro n h
      obtain ⟨h, he⟩ := mem_filter.mp h
      exact g_strict_seven_ordinary_le (mem_Ico.mp h).1 (mem_Ico.mp h).2 he
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.sum_g_below_128_ordinary_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_g_below_128_ordinary_le
