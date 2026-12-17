module

public import Erdos1160.OrderSixHundredFortySylow
import Erdos1160.OrderThreeHundredTwenty
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderSixtyFourFiveCentralizer
import Mathlib.Tactic.IntervalCases

/-!
# Counting groups of order 640

A normal Sylow subgroup gives a split extension with an order-128
kernel or complement. If neither Sylow subgroup is normal, the rotation
and complement lift give a chart on an order-32 or order-64 kernel.
-/

@[expose] public section

namespace Erdos1160

local instance order640CountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order640CountPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem five_sq_not_dvd_card_mulAut_order_one_hundred_twenty_eight
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = 128) :
    ¬ 5 ^ 2 ∣ Nat.card (MulAut P) := by
  intro h
  have hdiv := odd_prime_pow_dvd_glCard_of_dvd_mulAut (IsPGroup.of_card (n := 7) hP)
    Nat.prime_five (by decide) h
  have hrank := rank_le_of_card_two_pow P (a := 7) hP
  generalize hr : Group.rank P = d at hdiv hrank
  interval_cases d <;> exact (by decide +kernel : ¬ _ ∣ _) hdiv

private theorem normal_sylow_two_order640_le : gWith HasNormalSylowTwo 640 ≤ 2 * g 128 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 5 7 2 (by decide)
  intro P hP
  let C := Multiplicative (ZMod 5)
  have hC : Nat.card C = 5 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives hC
    (five_sq_not_dvd_card_mulAut_order_one_hundred_twenty_eight hP)
  exact ⟨Bool, inferInstance, (fun b => if b then ψ else 1), by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool], hψ⟩

private theorem gWith_order640_chart_le {a d B C : ℕ} (ha : a ≤ 6) (hd : 0 < d)
    (hC : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ a → ∀ α : MulAut N, orderOf α = 5 →
      Nat.card (Subgroup.centralizer ({α} : Set (MulAut N))) ≤ C)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ a → ∀ α : MulAut N, orderOf α = 5 →
      Nat.card {x : N // α x = x} ≤ B) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ a ∧
      Nonempty (OrderFiveExtensionChart N E d)) 640 ≤ g (2 ^ a) * (8 * (5 * (C * B))) := by
  apply gWith_by_kernel_le
  · rintro N N' E e ⟨c⟩
    exact ⟨c.changeKernel e⟩
  · intro N hN
    let R : Sylow 5 (MulAut N) := default
    have hR : Nat.card R ≤ 8 := by
      have hrank := (rank_le_of_card_two_pow N hN).trans ha
      exact (card_sylow_five_mulAut_of_isPGroup_two_le (IsPGroup.of_card hN) R).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 * (Group.rank N / 4) ≤ 3))
    exact (OrderFiveExtensionChart.gWith_orderFiveExtensionChart_le N hd R (hC N hN) (hB N hN)).trans
      (Nat.mul_le_mul_right (5 * (C * B)) hR)

private theorem order640_chart_of_mixed {G : FiniteGrp.{0}} (hG : Nat.card G = 640)
    (h5 : ¬ HasNormalPrime 5 G) (h2 : ¬ HasNormalSylowTwo G) :
    (∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ Nonempty (OrderFiveExtensionChart N G 4)) ∨
      ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Nonempty (OrderFiveExtensionChart N G 2) := by
  obtain ⟨K, hK, d, r, b, e, hd, hcard, hr, he, hb, hword, hn⟩ :=
    order_six_hundred_forty_mixed_coordinates hG h5 h2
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
  · have hKcard : Nat.card K = 64 := by omega
    exact Or.inr ⟨FiniteGrp.of K, hKcard, ⟨c⟩⟩
  · have hKcard : Nat.card K = 32 := by omega
    exact Or.inl ⟨FiniteGrp.of K, hKcard, ⟨c⟩⟩

/-- At most 196,529,760 isomorphism classes have order 640. -/
theorem g_order640_le : g 640 ≤ 196529760 := by
  let A := classesWith (HasNormalPrime 5) 640
  let B := classesWith HasNormalSylowTwo 640
  let C := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧
    Nonempty (OrderFiveExtensionChart N E 4)) 640
  let D := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧
    Nonempty (OrderFiveExtensionChart N E 2)) 640
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 640} ⊆ (A ∪ B) ∪ (C ∪ D) := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h5 : HasNormalPrime 5 G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, h5⟩, rfl⟩)
    by_cases h2 : HasNormalSylowTwo G
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h2⟩, rfl⟩)
    rcases order640_chart_of_mixed hG h5 h2 with h | h
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
  have hA : A.ncard ≤ 128 * 163888 := (normal_prime_classes_le 5 128 (by decide)).trans
    (Nat.mul_le_mul_left 128 g_one_hundred_twenty_eight_le)
  have hB : B.ncard ≤ 2 * 163888 := normal_sylow_two_order640_le.trans
    (Nat.mul_le_mul_left 2 g_one_hundred_twenty_eight_le)
  have hC : C.ncard ≤ 95 * 2560 :=
    (gWith_order640_chart_le (a := 5) (d := 4) (B := 2) (C := 32) (by decide) (by decide)
      (fun _ hN => card_centralizer_order_five_mulAut_le_thirty_two (Or.inr hN))
      (fun _ hN => card_fixed_by_order_five_le_two_of_card_sixteen_or_thirty_two (Or.inr hN))).trans
      (Nat.mul_le_mul_right _ g_thirty_two_le_ninety_five)
  have hD : D.ncard ≤ 1068 * 163840 :=
    (gWith_order640_chart_le (a := 6) (d := 2) (B := 4) (C := 1024) (by decide) (by decide)
      (fun _ hN => card_centralizer_order_five_mulAut_of_card_sixty_four hN)
      (fun _ hN α hα => (card_fixed_by_order_five_of_card_sixty_four hN α hα).le)).trans
      (Nat.mul_le_mul_right _ g_sixty_four_le_1068)
  have hfinite : ((A ∪ B) ∪ (C ∪ D)).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union
      ((classesWith_finite _ _).union (classesWith_finite _ _))
  calc
    _ ≤ ((A ∪ B) ∪ (C ∪ D)).ncard := Set.ncard_le_ncard hcover hfinite
    _ ≤ (A.ncard + B.ncard) + (C.ncard + D.ncard) := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _))
    _ ≤ (128 * 163888 + 2 * 163888) + (95 * 2560 + 1068 * 163840) :=
      Nat.add_le_add (Nat.add_le_add hA hB) (Nat.add_le_add hC hD)
    _ = _ := rfl

end Erdos1160

/-- info: 'Erdos1160.g_order640_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order640_le
