module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.FiveSylowFrattini
public import Erdos1160.OrderFiveExtensionChartCount
public import Erdos1160.OrderNinetySixNormalThree
public import Erdos1160.OrderThreeHundredTwentyCentralizer
public import Erdos1160.OrderThreeHundredTwentyNormalSylows
public import Erdos1160.OrderThreeHundredTwentySylow

/-!
# The group count at order 320

The mixed Sylow groups have a normal binary kernel of order sixteen or
thirty-two. The rotation action and its normalizer lift give an extension
chart over that kernel.
-/

@[expose] public section

namespace Erdos1160

private theorem gWith_order320_chart_le {a d : ℕ} (ha : a = 4 ∨ a = 5) (hd : 0 < d) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ a ∧
      Nonempty (OrderFiveExtensionChart N E d)) 320 ≤ g (2 ^ a) * 2560 := by
  apply gWith_by_kernel_le
  · rintro N N' E e ⟨c⟩
    exact ⟨c.changeKernel e⟩
  · intro N hN
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let R : Sylow 5 (MulAut N) := default
    have hsmall : Nat.card N = 16 ∨ Nat.card N = 32 := by
      rcases ha with rfl | rfl
      · exact Or.inl hN
      · exact Or.inr hN
    have hR : Nat.card R ≤ 8 := by
      have hrank := rank_le_of_card_two_pow N hN
      exact (card_sylow_five_mulAut_of_isPGroup_two_le (IsPGroup.of_card hN) R).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 * (Group.rank N / 4) ≤ 3))
    exact (OrderFiveExtensionChart.gWith_orderFiveExtensionChart_le N hd R
      (card_centralizer_order_five_mulAut_le_thirty_two hsmall)
      (card_fixed_by_order_five_le_two_of_card_sixteen_or_thirty_two hsmall)).trans
      (Nat.mul_le_mul_right (5 * (32 * 2)) hR)

private theorem order320_chart_of_mixed {G : FiniteGrp.{0}} (hG : Nat.card G = 320)
    (h5 : ¬ HasNormalPrime 5 G) (h2 : ¬ HasNormalSylowTwo G) :
    (∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧ Nonempty (OrderFiveExtensionChart N G 4)) ∨
      ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ Nonempty (OrderFiveExtensionChart N G 2) := by
  obtain ⟨K, hK, d, r, b, e, hd, hcard, hr, he, hb, hword, hn⟩ :=
    order_three_hundred_twenty_mixed_coordinates hG h5 h2
  let : K.Normal := hK
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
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
  · have hKcard : Nat.card K = 32 := by omega
    exact Or.inr ⟨FiniteGrp.of K, hKcard, ⟨c⟩⟩
  · have hKcard : Nat.card K = 16 := by omega
    exact Or.inl ⟨FiniteGrp.of K, hKcard, ⟨c⟩⟩

/-- There are at most 349,528 isomorphism classes of groups of order 320. -/
theorem g_three_hundred_twenty_le : g 320 ≤ 349528 := by
  let A := classesWith (fun G => HasNormalPrime 5 G ∨ HasNormalSylowTwo G) 320
  let B := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧
    Nonempty (OrderFiveExtensionChart N E 4)) 320
  let C := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧
    Nonempty (OrderFiveExtensionChart N E 2)) 320
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 320} ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h5 : HasNormalPrime 5 G
    · exact Or.inl ⟨G, ⟨hG, Or.inl h5⟩, rfl⟩
    by_cases h2 : HasNormalSylowTwo G
    · exact Or.inl ⟨G, ⟨hG, Or.inr h2⟩, rfl⟩
    rcases order320_chart_of_mixed hG h5 h2 with h | h
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
  have hA : A.ncard ≤ 70488 := gWith_order_three_hundred_twenty_normal_sylows_le
  have hB : B.ncard ≤ 14 * 2560 :=
    (gWith_order320_chart_le (a := 4) (d := 4) (Or.inl rfl) (by decide)).trans
      (Nat.mul_le_mul_right _ g_sixteen_le_fourteen)
  have hC : C.ncard ≤ 95 * 2560 :=
    (gWith_order320_chart_le (a := 5) (d := 2) (Or.inr rfl) (by decide)).trans
      (Nat.mul_le_mul_right _ g_thirty_two_le_ninety_five)
  have hfinite : (A ∪ (B ∪ C)).Finite := (classesWith_finite _ _).union
    ((classesWith_finite _ _).union (classesWith_finite _ _))
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover hfinite
    _ ≤ A.ncard + (B.ncard + C.ncard) := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ 349528 := Nat.add_le_add hA (Nat.add_le_add hB hC)

/-- info: 'Erdos1160.g_three_hundred_twenty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_twenty_le

end Erdos1160
