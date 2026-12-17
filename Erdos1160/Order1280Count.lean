module

public import Erdos1160.Order1280Sylow
public import Erdos1160.Order1280And1792NormalSylow
public import Erdos1160.OrderFiveOrbitCentralizer
public import Erdos1160.OrderOneHundredTwentyEightCount

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderFiveExtensionChartCount
import Erdos1160.OrderOneHundredTwentyEightHighRank
import Erdos1160.OrderSixtyFourCount
import Erdos1160.RestrictedKernelCount
import Mathlib.Tactic.FinCases

/-!
# Counts for the three Sylow families at order 1280

The two mixed quotients have order ten or twenty. Their order-five
rotations give a marked chart over the binary core.
-/

@[expose] public section

namespace Erdos1160

local instance order1280CountPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem order1280_chart_of_mixed {G : FiniteGrp.{0}} (hG : Nat.card G = 1280)
    (h5 : ¬ HasNormalPrime 5 G) (h2 : ¬ HasNormalSylowTwo G) :
    (∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Nonempty (OrderFiveExtensionChart N G 4)) ∨
      ∃ N : FiniteGrp.{0}, Nat.card N = 128 ∧ Nonempty (OrderFiveExtensionChart N G 2) := by
  obtain ⟨K, hK, d, r, b, e, hd, hcard, hr, he, hb, hword, hn⟩ :=
    order1280_mixed_coordinates hG h5 h2
  let : K.Normal := hK
  let α : G →* MulAut K := MulAut.conjNormal
  have horder : orderOf (α r) = 5 := by
    refine orderOf_eq_prime ?_ hn
    rw [← map_pow, show r ^ 5 = 1 from hr ▸ pow_orderOf_eq_one r, map_one]
  let c : OrderFiveExtensionChart K G d :=
    { inl := K.subtype
      rotation := r
      complement := b
      rotationAction := α r
      complementAction := α b
      exponent := e
      defect := ⟨b ^ d, hb⟩
      order_rotation := hr
      order_rotationAction := horder
      inl_rotationAction := MulAut.conjNormal_apply r
      inl_complementAction := MulAut.conjNormal_apply b
      conjugation := he
      inl_defect := rfl
      bijective_word := hword }
  rcases hd with rfl | rfl
  · exact Or.inr ⟨FiniteGrp.of K, by change Nat.card K = _; omega, ⟨c⟩⟩
  · exact Or.inl ⟨FiniteGrp.of K, by change Nat.card K = _; omega, ⟨c⟩⟩

private theorem order1280_chart_per_kernel_le (N : FiniteGrp.{0}) {k d n r : ℕ}
    (hN : Nat.card N = 2 ^ k) (hk : k ≤ 7) (hd : 0 < d) (hr : Group.rank N ≤ r) :
    gWith (fun E => Nonempty (OrderFiveExtensionChart N E d)) n ≤
      8 * (5 * ((2 ^ k) ^ (r - 4 + 1) * 2 ^ (k - 4))) := by
  let R : Sylow 5 (MulAut N) := default
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  have hR : Nat.card R ≤ 8 := (card_sylow_five_mulAut_of_isPGroup_two_le hP R).trans
    (show 2 ^ (3 * (Group.rank N / 4)) ≤ 2 ^ 3 from
      Nat.pow_le_pow_right (by decide) (by have := rank_le_of_card_two_pow N hN; omega))
  have hC (a : MulAut N) (ha : orderOf a = 5) :
      Nat.card (Subgroup.centralizer ({a} : Set (MulAut N))) ≤ (2 ^ k) ^ (r - 4 + 1) := by
    rw [← hN]
    exact (card_centralizer_order_five_mulAut_le_power_rank hP a ha).trans
      (Nat.pow_le_pow_right Nat.card_pos (by omega))
  have h := OrderFiveExtensionChart.gWith_orderFiveExtensionChart_le N (n := n) hd R hC
    (card_fixed_order_five_mulAut_le_small_power hN hk)
  exact h.trans (Nat.mul_le_mul_right _ hR)

private theorem order1280_chart_of_sixty_four_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧
      Nonempty (OrderFiveExtensionChart N E 4)) 1280 ≤ 44795166720 := by
  have h : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧
      Nonempty (OrderFiveExtensionChart N E 4)) 1280 ≤ g 64 * 41943040 := by
    apply gWith_by_kernel_le
    · rintro N N' E e ⟨c⟩
      exact ⟨c.changeKernel e⟩
    · intro N hN
      exact order1280_chart_per_kernel_le (k := 6) (d := 4) N hN (by decide) (by decide)
        (rank_le_of_card_two_pow N (a := 6) hN)
  exact h.trans (Nat.mul_le_mul_right _ g_sixty_four_le_1068)

private theorem order1280_chart_of_one_hundred_twenty_eight_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 128 ∧
      Nonempty (OrderFiveExtensionChart N E 2)) 1280 ≤ 1116943155200 := by
  let R (i : Fin 3) (N : FiniteGrp.{0}) :=
    (![Group.rank N ≤ 5, Group.rank N = 6, Group.rank N = 7] : Fin 3 → Prop) i
  let P (N E : FiniteGrp.{0}) := Nonempty (OrderFiveExtensionChart N E 2)
  let Q (i : Fin 3) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 128 ∧ R i N ∧ P N E
  let countCap : Fin 3 → ℕ := ![163888, 256, 1]
  let chartCap : Fin 3 → ℕ := ![5242880, 671088640, 85899345920]
  have hQ (i : Fin 3) : gWith (Q i) 1280 ≤ gWith (R i) 128 * chartCap i := by
    apply gWith_by_restricted_kernel_le (R i) P 128 1280 (chartCap i)
    · rintro N N' E e ⟨c⟩
      exact ⟨c.changeKernel e⟩
    · intro N hN hr
      fin_cases i
      · exact order1280_chart_per_kernel_le (k := 7) (r := 5) N hN (by decide) (by decide) hr
      · exact order1280_chart_per_kernel_le (k := 7) (r := 6) N hN (by decide) (by decide)
          (show Group.rank N = 6 from hr).le
      · exact order1280_chart_per_kernel_le (k := 7) (r := 7) N hN (by decide) (by decide)
          (show Group.rank N = 7 from hr).le
  have hR (i : Fin 3) : gWith (R i) 128 ≤ countCap i := by
    fin_cases i
    · refine le_trans ?_ g_one_hundred_twenty_eight_le
      apply Set.ncard_le_ncard _ (classes_finite 128)
      exact Set.image_mono fun _ h => h.1
    · exact g_one_hundred_twenty_eight_rank_six_le
    · exact g_one_hundred_twenty_eight_rank_seven_le_one
  calc
    _ ≤ ∑ i, gWith (Q i) 1280 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hchart⟩
      have hd := rank_le_of_card_two_pow N (a := 7) hN
      by_cases h : Group.rank N ≤ 5
      · exact ⟨0, N, hN, h, hchart⟩
      · by_cases h' : Group.rank N = 6
        · exact ⟨1, N, hN, h', hchart⟩
        · exact ⟨2, N, hN, (show Group.rank N = 7 by omega), hchart⟩
    _ ≤ ∑ i, countCap i * chartCap i := Finset.sum_le_sum fun i _ =>
      (hQ i).trans (Nat.mul_le_mul_right _ (hR i))
    _ = _ := by decide +kernel

/-- Groups of order 1280 with neither Sylow subgroup normal contribute at
most 1,161,738,321,920 isomorphism classes. -/
theorem order1280_mixed_sylows_le :
    gWith (fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E) 1280 ≤ 1161738321920 := by
  let Q (i : Fin 2) (E : FiniteGrp.{0}) :=
    (![∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Nonempty (OrderFiveExtensionChart N E 4),
       ∃ N : FiniteGrp.{0}, Nat.card N = 128 ∧ Nonempty (OrderFiveExtensionChart N E 2)] :
      Fin 2 → Prop) i
  calc
    _ ≤ ∑ i, gWith (Q i) 1280 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      intro E hE h
      rcases order1280_chart_of_mixed hE h.1 h.2 with h' | h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    _ ≤ _ := by
      rw [Fin.sum_univ_two]
      exact Nat.add_le_add order1280_chart_of_sixty_four_le
        order1280_chart_of_one_hundred_twenty_eight_le

/-- The arbitrary order-1280 count reduces to a bounded multiple of the
order-256 count and the explicit mixed contribution. -/
theorem order1280_le_of_order256 : g 1280 ≤ 263 * g 256 + 1161738321920 := by
  let Q (i : Fin 3) (E : FiniteGrp.{0}) :=
    (![HasNormalPrime 5 E, HasNormalSylowTwo E,
      ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E] : Fin 3 → Prop) i
  have hcover : g 1280 ≤ ∑ i, gWith (Q i) 1280 := by
    have h := Higman.gWith_le_sum_of_order_cover (P := fun _ => True) Q
      (n := 1280) (fun E _ _ => by
        by_cases h5 : HasNormalPrime 5 E
        · exact ⟨0, h5⟩
        by_cases h2 : HasNormalSylowTwo E
        · exact ⟨1, h2⟩
        exact ⟨2, h5, h2⟩)
    simpa only [g, gWith, and_true] using h
  have h5 : gWith (HasNormalPrime 5) 1280 ≤ 256 * g 256 :=
    normal_prime_classes_le 5 256 (by decide)
  have h2 := normal_sylow_two_1280_le
  have h := Nat.add_le_add h5 (Nat.add_le_add h2 order1280_mixed_sylows_le)
  rw [Fin.sum_univ_three] at hcover
  change g 1280 ≤ gWith (HasNormalPrime 5) 1280 + gWith HasNormalSylowTwo 1280 +
    gWith (fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E) 1280 at hcover
  exact hcover.trans (by omega)

/-- info: 'Erdos1160.order1280_le_of_order256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order1280_le_of_order256

end Erdos1160
