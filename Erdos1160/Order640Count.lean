module

public import Erdos1160.Order640And896NormalSylow
public import Erdos1160.Order640Sylow

import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order1280Count
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderOneHundredNinetyTwoRankBudget
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderSixtyFourRankFiveCount

/-!
# The group count at order 640

The two mixed quotients give order-five rotation charts over kernels
of order 32 or 64. The rank bounds control the larger kernel charts.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

local instance order640CountPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem order640_chart_of_mixed {G : FiniteGrp.{0}} (hG : Nat.card G = 640)
    (h5 : ¬ HasNormalPrime 5 G) (h2 : ¬ HasNormalSylowTwo G) :
    (∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ Nonempty (OrderFiveExtensionChart N G 4)) ∨
      ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Nonempty (OrderFiveExtensionChart N G 2) := by
  obtain ⟨K, hK, d, r, b, e, hd, hcard, hr, he, hb, hword, hn⟩ :=
    order640_mixed_coordinates hG h5 h2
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

private theorem order640_chart_of_thirty_two_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧
      Nonempty (OrderFiveExtensionChart N E 4)) 640 ≤ 7782400 := by
  have h : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧
      Nonempty (OrderFiveExtensionChart N E 4)) 640 ≤ g 32 * 81920 := by
    apply gWith_by_kernel_le
    · rintro N N' E e ⟨c⟩
      exact ⟨c.changeKernel e⟩
    · intro N hN
      exact order1280_chart_per_kernel_le (k := 5) (d := 4) N hN (by decide) (by decide)
        (rank_le_of_card_two_pow N (a := 5) hN)
  exact h.trans (Nat.mul_le_mul_right _ g_thirty_two_le_ninety_five)

private theorem order640_chart_of_sixty_four_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧
      Nonempty (OrderFiveExtensionChart N E 2)) 640 ≤ 57466880 := by
  let R (i : Fin 3) (N : FiniteGrp.{0}) :=
    (![Group.rank N ≤ 4, Group.rank N = 5, Group.rank N = 6] : Fin 3 → Prop) i
  let P (N E : FiniteGrp.{0}) := Nonempty (OrderFiveExtensionChart N E 2)
  let Q (i : Fin 3) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ R i N ∧ P N E
  let countCap : Fin 3 → ℕ := ![1068, 7, 1]
  let chartCap : Fin 3 → ℕ := ![10240, 655360, 41943040]
  have hQ (i : Fin 3) : gWith (Q i) 640 ≤ gWith (R i) 64 * chartCap i := by
    apply gWith_by_restricted_kernel_le (R i) P 64 640 (chartCap i)
    · rintro N N' E e ⟨c⟩
      exact ⟨c.changeKernel e⟩
    · intro N hN hr
      fin_cases i
      · exact order1280_chart_per_kernel_le (k := 6) (r := 4) N hN (by decide) (by decide) hr
      · exact order1280_chart_per_kernel_le (k := 6) (r := 5) N hN (by decide) (by decide)
          (show Group.rank N = 5 from hr).le
      · exact order1280_chart_per_kernel_le (k := 6) (r := 6) N hN (by decide) (by decide)
          (show Group.rank N = 6 from hr).le
  have hR (i : Fin 3) : gWith (R i) 64 ≤ countCap i := by
    fin_cases i
    · refine le_trans ?_ g_sixty_four_le_1068
      apply Set.ncard_le_ncard _ (classes_finite 64)
      exact Set.image_mono fun _ h => h.1
    · exact g_sixty_four_rank_five_le_seven
    · exact order_sixty_four_rank_six_le_one
  calc
    _ ≤ ∑ i, gWith (Q i) 640 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hchart⟩
      have hd := rank_le_of_card_two_pow N (a := 6) hN
      by_cases h : Group.rank N ≤ 4
      · exact ⟨0, N, hN, h, hchart⟩
      · by_cases h' : Group.rank N = 5
        · exact ⟨1, N, hN, h', hchart⟩
        · exact ⟨2, N, hN, (show Group.rank N = 6 by omega), hchart⟩
    _ ≤ ∑ i, countCap i * chartCap i := Finset.sum_le_sum fun i _ =>
      (hQ i).trans (Nat.mul_le_mul_right _ (hR i))
    _ = _ := by decide +kernel

/-- The two mixed families at order 640 have at most 65,249,280 classes. -/
theorem order640_mixed_sylows_le :
    gWith (fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E) 640 ≤ 65249280 := by
  let Q (i : Fin 2) (E : FiniteGrp.{0}) :=
    (![∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ Nonempty (OrderFiveExtensionChart N E 4),
       ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Nonempty (OrderFiveExtensionChart N E 2)] :
      Fin 2 → Prop) i
  calc
    _ ≤ ∑ i, gWith (Q i) 640 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      intro E hE h
      rcases order640_chart_of_mixed hE h.1 h.2 with h' | h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    _ ≤ _ := by
      rw [Fin.sum_univ_two]
      exact Nat.add_le_add order640_chart_of_thirty_two_le order640_chart_of_sixty_four_le

/-- There are at most 83,239,908 isomorphism classes of groups of order 640. -/
theorem order640_le : g 640 ≤ 83239908 := by
  let Q (i : Fin 3) (E : FiniteGrp.{0}) :=
    (![HasNormalPrime 5 E, HasNormalSylowTwo E,
      ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E] : Fin 3 → Prop) i
  have h := Higman.gWith_le_sum_of_order_cover (P := fun _ => True) Q
    (n := 640) (fun E _ _ => by
      by_cases h5 : HasNormalPrime 5 E
      · exact ⟨0, h5⟩
      by_cases h2 : HasNormalSylowTwo E
      · exact ⟨1, h2⟩
      exact ⟨2, h5, h2⟩)
  rw [Fin.sum_univ_three] at h
  have hsum := Nat.add_le_add gWith_order640_normal_five_le
    (Nat.add_le_add gWith_order640_normal_two_le order640_mixed_sylows_le)
  change gWith (fun _ => True) 640 ≤ gWith (HasNormalPrime 5) 640 + gWith HasNormalSylowTwo 640 +
      gWith (fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E) 640 at h
  have hcover : g 640 ≤ gWith (HasNormalPrime 5) 640 + gWith HasNormalSylowTwo 640 +
      gWith (fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E) 640 := by
    simpa only [g, gWith, and_true] using h
  exact hcover.trans (by omega)

end Erdos1160

/-- info: 'Erdos1160.order640_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order640_le
