module

public import Erdos1160.Classes

import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.OrderThreeHundredTwentyNormalSylows
import all Erdos1160.OrderFortyEightNormalTwo
import all Erdos1160.OrderThreeHundredTwenty
import Mathlib.Tactic.IntervalCases

/-!
# Counting the possible kernels at order 320

A kernel in the mixed Sylow cases admits an automorphism of order five.
Its Frattini quotient has dimension at least four, restricting the
kernels to the high-rank classes.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem rank_four_le_of_five_rotation {a : ℕ} {N E : FiniteGrp.{0}} {d : ℕ}
    (hN : Nat.card N = 2 ^ a) (c : OrderFiveExtensionChart N E d) : 4 ≤ Group.rank N := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun v : MulAut N => (v : N → N)) DFunLike.coe_injective
  have hdiv := c.order_rotationAction ▸ orderOf_dvd_natCard c.rotationAction
  have hgl := odd_prime_pow_dvd_glCard_of_dvd_mulAut (IsPGroup.of_card hN)
    Nat.prime_five (by decide) (t := 1) (by simpa only [pow_one] using hdiv)
  by_contra! h
  generalize Group.rank N = r at h hgl
  interval_cases r <;> exact (by decide +kernel : ¬ _ ∣ _) hgl

private theorem order320_chart_fixed_kernel_le {a d : ℕ} (ha : a = 4 ∨ a = 5) (hd : 0 < d)
    (N : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ a) :
    gWith (fun E => Nonempty (OrderFiveExtensionChart N E d)) 320 ≤ 1600 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let R : Sylow 5 (MulAut N) := default
  have hsmall : Nat.card N = 16 ∨ Nat.card N = 32 := by
    rcases ha with rfl | rfl
    · exact Or.inl hN
    · exact Or.inr hN
  have hval : (Higman.glCard (Group.rank N)).factorization 5 ≤ 1 := by
    rw [Higman.factorization_glCard_odd_period (e := 4) Nat.prime_five
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
    have hrank := rank_le_of_card_two_pow N hN
    have hd' : Group.rank N / 4 ≤ 1 := by omega
    generalize Group.rank N / 4 = t at hd' ⊢
    interval_cases t <;> decide +kernel
  have hR : Nat.card R ≤ 5 := by
    calc
      _ ≤ 5 ^ (Higman.glCard (Group.rank N)).factorization 5 :=
        Nat.le_of_dvd (pow_pos (by decide) _) (card_sylow_mulAut_dvd_gl_prime_part
          (by decide) (IsPGroup.of_card hN) R)
      _ ≤ 5 ^ 1 := Nat.pow_le_pow_right (by decide) hval
      _ = 5 := rfl
  exact (OrderFiveExtensionChart.gWith_orderFiveExtensionChart_le N hd R
    (card_centralizer_order_five_mulAut_le_thirty_two hsmall)
    (card_fixed_by_order_five_le_two_of_card_sixteen_or_thirty_two hsmall)).trans
    (Nat.mul_le_mul_right (5 * (32 * 2)) hR)

private theorem order320_chart_le_of_high_rank_kernels {a d C : ℕ}
    (ha : a = 4 ∨ a = 5) (hd : 0 < d)
    (hC : gWith (fun G => 4 ≤ Group.rank G) (2 ^ a) ≤ C) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ a ∧
      Nonempty (OrderFiveExtensionChart N E d)) 320 ≤ C * 1600 := by
  classical
  let K := classesWith (fun G => 4 ≤ Group.rank G) (2 ^ a)
  let : Finite K := classesWith_finite _ _
  let : Fintype K := Fintype.ofFinite K
  let N (x : K) := x.property.choose
  have hN (x : K) : Nat.card (N x) = 2 ^ a := x.property.choose_spec.1.1
  have hcls (x : K) : cls (N x) = x.val := x.property.choose_spec.2
  let X := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ a ∧
    Nonempty (OrderFiveExtensionChart N E d)) 320
  let Y (x : K) := classesWith (fun E => Nonempty (OrderFiveExtensionChart (N x) E d)) 320
  have hcover (y : X) : ∃ x : K, y.val ∈ Y x := by
    obtain ⟨E, ⟨hE, K₀, hK₀, ⟨chart⟩⟩, hy⟩ := y.property
    let x : K := ⟨cls K₀, K₀, ⟨hK₀, rank_four_le_of_five_rotation hK₀ chart⟩, rfl⟩
    obtain ⟨e⟩ := (cls_eq_iff (N x) K₀).mp (hcls x)
    exact ⟨x, E, ⟨hE, ⟨chart.changeKernel e⟩⟩, hy⟩
  let code (y : X) : Σ x : K, Y x := ⟨(hcover y).choose, y.val, (hcover y).choose_spec⟩
  have hinj : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun w : Σ x : K, Y x => w.2.val) h)
  let : Finite X := classesWith_finite _ _
  let (x : K) : Finite (Y x) := classesWith_finite _ _
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ x : K, Y x) := Nat.card_le_card_of_injective code hinj
    _ = ∑ x : K, Nat.card (Y x) := Nat.card_sigma
    _ ≤ ∑ _ : K, 1600 := sum_le_sum fun x _ => order320_chart_fixed_kernel_le ha hd (N x) (hN x)
    _ = gWith (fun G => 4 ≤ Group.rank G) (2 ^ a) * 1600 := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
      rfl
    _ ≤ C * 1600 := Nat.mul_le_mul_right _ hC

private theorem order_sixteen_high_rank_classes_le_one :
    gWith (fun G => 4 ≤ Group.rank G) 16 ≤ 1 := by
  have hsub : classesWith (fun G => 4 ≤ Group.rank G) 16 ⊆ {cls BinaryFour} := by
    rintro _ ⟨G, ⟨hG, hr⟩, rfl⟩
    have hn := rank_le_of_card_two_pow G (a := 4) hG
    exact Set.mem_singleton_iff.mpr
      (cls_eq_binaryFour_of_rank (IsPGroup.of_card (n := 4) hG) hG (by omega))
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- The high-rank kernels and the normal Sylow families give at most
83288 isomorphism classes at order 320. -/
theorem g_three_hundred_twenty_le_83288 : g 320 ≤ 83288 := by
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
  have hB : B.ncard ≤ 1600 := order320_chart_le_of_high_rank_kernels
    (a := 4) (d := 4) (Or.inl rfl) (by decide) order_sixteen_high_rank_classes_le_one
  have hC : C.ncard ≤ 11200 := order320_chart_le_of_high_rank_kernels
    (a := 5) (d := 2) (Or.inr rfl) (by decide) g_thirty_two_rank_ge_four_le_seven
  have hfinite : (A ∪ (B ∪ C)).Finite := (classesWith_finite _ _).union
    ((classesWith_finite _ _).union (classesWith_finite _ _))
  calc
    g 320 ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover hfinite
    _ ≤ A.ncard + (B.ncard + C.ncard) := (Set.ncard_union_le A (B ∪ C)).trans
      (Nat.add_le_add_left (Set.ncard_union_le B C) _)
    _ ≤ 83288 := Nat.add_le_add hA (Nat.add_le_add hB hC)

end Erdos1160

/-- info: 'Erdos1160.g_three_hundred_twenty_le_83288' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_twenty_le_83288
