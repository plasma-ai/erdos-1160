module

public import Erdos1160.Order2560Sylow

import all Erdos1160.Order1280Count
import all Erdos1160.OrderThreeHundredTwentyCentralizer
import Erdos1160.DyadicThreeCarry
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order1536Count
import Erdos1160.Order256RankBudget
import Erdos1160.OrderFiveExtensionChartCount
import Erdos1160.RestrictedKernelCount
import Mathlib.Tactic.IntervalCases

/-!
# The group count at order 2560

The two normal Sylow cases use the order-512 count. A mixed group has
a normal binary kernel of order 128 or 256 with an order-five rotation.
At order 256, the high-rank kernels have their own class bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

local instance order2560CountPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem order512_le_two_pow48 : g 512 ≤ 2 ^ 48 := by
  have h := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 9) (by decide)
  change 2 * g 512 ≤ g 1536 at h
  have hc := h.trans order1536_le_two_pow49
  norm_num at hc ⊢
  omega

private theorem factorization_glCard_five_le_two_of_rank_le_nine {d : ℕ} (hd : d ≤ 9) :
    (Higman.glCard d).factorization 5 ≤ 2 := by
  rw [Higman.factorization_glCard_odd_period (p := 5) (e := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
  have hq : d / 4 ≤ 2 := by omega
  have hcheck : ∀ i : Fin 3, i.val.factorial.factorization 5 = 0 := by decide +kernel
  rw [hcheck ⟨d / 4, by omega⟩, add_zero]
  exact hq

private theorem normal_sylow_two_2560_le : gWith HasNormalSylowTwo 2560 ≤ 7 * g 512 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 5 9 7 (by decide)
  intro P hP
  let S : Sylow 5 (MulAut P) := default
  have hdiv := card_sylow_mulAut_dvd_gl_prime_part (by decide : (5 : ℕ) ≠ 2)
    (IsPGroup.of_card hP) S
  have hval := factorization_glCard_five_le_two_of_rank_le_nine (rank_le_of_card_two_pow P hP)
  have hs : Nat.card S ≤ 25 :=
    (Nat.le_of_dvd (pow_pos (by decide : 0 < (5 : ℕ)) _) hdiv).trans
      (Nat.pow_le_pow_right (by decide) hval)
  let : Finite (MulAut P) :=
    Finite.of_injective (fun f : MulAut P => (f : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) :=
    Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
      SetLike.coe_injective
  let C := Multiplicative (ZMod 5)
  have hC : Nat.card C = 5 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = 5}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := (prime_subgroups_card_bound (G := S.toSubgroup) (p := 5)).trans hs
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = 5} + 1 by
    exact Finite.card_option]
  omega

private def HasOrderFiveKernelChart (k d : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ Nonempty (OrderFiveExtensionChart N E d)

private theorem order2560_chart_of_mixed {G : FiniteGrp.{0}} (hG : Nat.card G = 2560)
    (h5 : ¬ HasNormalPrime 5 G) (h2 : ¬ HasNormalSylowTwo G) :
    HasOrderFiveKernelChart 128 4 G ∨ HasOrderFiveKernelChart 256 2 G := by
  obtain ⟨K, hK, d, r, b, e, hd, hcard, hr, he, hb, hword, hn⟩ :=
    order2560_mixed_coordinates hG h5 h2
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

private theorem order2560_chart_of_order128_le :
    gWith (HasOrderFiveKernelChart 128 4) 2560 ≤ 14077872004136960 := by
  have h : gWith (HasOrderFiveKernelChart 128 4) 2560 ≤ g 128 * 85899345920 := by
    apply gWith_by_kernel_le
    · rintro N N' E e ⟨c⟩
      exact ⟨c.changeKernel e⟩
    · intro N hN
      exact order1280_chart_per_kernel_le (k := 7) (d := 4) (r := 7) N hN (by decide)
        (by decide) (rank_le_of_card_two_pow N (a := 7) hN)
  exact h.trans ((Nat.mul_le_mul_right _ g_one_hundred_twenty_eight_le).trans_eq
    (by decide +kernel))

private theorem card_fixed_by_order_five_of_order256_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 256) (a : MulAut N) (ha : orderOf a = 5) :
    Nat.card {x : N // a x = x} ≤ 16 := by
  let A := Subgroup.zpowers a
  let F := orderFiveFixedSubgroup a
  have hA : IsPGroup 5 A := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, ha, pow_one])
  have hNp : IsPGroup 2 N := IsPGroup.of_card (n := 8) hN
  have hproper : F ≠ ⊤ := by
    intro hF
    have he : a = 1 := MulEquiv.ext fun x => (mem_orderFiveFixedSubgroup_iff a x).mp
      (show x ∈ F from hF.symm ▸ Subgroup.mem_top _)
    simp [he] at ha
  have hlt : Nat.card F < Nat.card N := lt_of_not_ge fun h => hproper (F.eq_top_of_le_card h)
  obtain ⟨j, hj⟩ := (hNp.to_subgroup F).exists_card_eq
  have hmod := hA.card_modEq_card_fixedPoints N
  change Nat.card N % 5 = Nat.card F % 5 at hmod
  rw [hN, hj] at hlt hmod
  have hj8 : j < 8 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (show 2 ^ j < 2 ^ 8 from hlt)
  have hj4 : j ≤ 4 := by interval_cases j <;> norm_num at *
  rw [← Nat.card_congr (Equiv.subtypeEquivRight (fun x => mem_orderFiveFixedSubgroup_iff a x))]
  change Nat.card F ≤ _
  rw [hj]
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj4

private def order256ChartCap (r : ℕ) : ℕ :=
  (if r ≤ 7 then 8 else 25) * (5 * (256 ^ (r - 4 + 1) * 16))

private theorem order2560_chart_per_order256_kernel_le (N : FiniteGrp.{0}) {r : ℕ}
    (hN : Nat.card N = 256) (hr : Group.rank N ≤ r) :
    gWith (fun E => Nonempty (OrderFiveExtensionChart N E 2)) 2560 ≤ order256ChartCap r := by
  let R : Sylow 5 (MulAut N) := default
  have hP : IsPGroup 2 N := IsPGroup.of_card (n := 8) hN
  have hR : Nat.card R ≤ (if r ≤ 7 then 8 else 25) := by
    by_cases hs : r ≤ 7
    · rw [ite_eq_left hs]
      exact (card_sylow_five_mulAut_of_isPGroup_two_le hP R).trans
        (show 2 ^ (3 * (Group.rank N / 4)) ≤ 2 ^ 3 from
          Nat.pow_le_pow_right (by decide) (by omega))
    · rw [ite_eq_right hs]
      exact card_sylow_five_mulAut_le_twenty_five (a := 8) hN (by decide) R
  have hC (a : MulAut N) (ha : orderOf a = 5) :
      Nat.card (Subgroup.centralizer ({a} : Set (MulAut N))) ≤ 256 ^ (r - 4 + 1) := by
    rw [← hN]
    exact (card_centralizer_order_five_mulAut_le_power_rank hP a ha).trans
      (Nat.pow_le_pow_right Nat.card_pos (by omega))
  have h := OrderFiveExtensionChart.gWith_orderFiveExtensionChart_le N (n := 2560)
    (d := 2) (by decide) R hC (card_fixed_by_order_five_of_order256_le hN)
  exact h.trans (Nat.mul_le_mul_right _ hR)

private theorem order256_rank_six_le_19340686 :
    gWith (fun P => Group.rank P = 6) 256 ≤ 19340686 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun P => Group.rank P = 6 ∧ frattini P ≤ Subgroup.center P,
      fun P => Group.rank P = 6 ∧ ¬ frattini P ≤ Subgroup.center P]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 256)
    (P := fun P => Group.rank P = 6) (by
      intro P _ hp
      by_cases hc : frattini P ≤ Subgroup.center P
      · exact ⟨0, hp, hc⟩
      · exact ⟨1, hp, hc⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans ((Nat.add_le_add order256_rank_six_central_frattini_le
    order256_rank_six_noncentral_frattini_classes_le).trans_eq (by decide +kernel))

private theorem order2560_chart_of_order256_le :
    gWith (HasOrderFiveKernelChart 256 2) 2560 ≤ 293748082527436800 := by
  let R (i : Fin 4) (N : FiniteGrp.{0}) :=
    (![Group.rank N ≤ 5, Group.rank N = 6, Group.rank N = 7, Group.rank N = 8] : Fin 4 → Prop) i
  let P (N E : FiniteGrp.{0}) := Nonempty (OrderFiveExtensionChart N E 2)
  let Q (i : Fin 4) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ R i N ∧ P N E
  let rankCap : Fin 4 → ℕ := ![5, 6, 7, 8]
  let countCap : Fin 4 → ℕ := ![1966301197, 19340686, 512, 1]
  have hQ (i : Fin 4) : gWith (Q i) 2560 ≤ gWith (R i) 256 * order256ChartCap (rankCap i) := by
    apply gWith_by_restricted_kernel_le (R i) P 256 2560 (order256ChartCap (rankCap i))
    · rintro N N' E e ⟨c⟩
      exact ⟨c.changeKernel e⟩
    · intro N hN hr
      apply order2560_chart_per_order256_kernel_le N hN
      fin_cases i
      · exact hr
      · exact (show Group.rank N = 6 from hr).le
      · exact (show Group.rank N = 7 from hr).le
      · exact (show Group.rank N = 8 from hr).le
  have hR (i : Fin 4) : gWith (R i) 256 ≤ countCap i := by
    fin_cases i
    · refine le_trans ?_ order256_count_le_1966301197
      apply Set.ncard_le_ncard _ (classes_finite 256)
      exact Set.image_mono fun _ h => h.1
    · exact order256_rank_six_le_19340686
    · exact g_two_fifty_six_rank_seven_le_five_hundred_twelve
    · exact g_two_fifty_six_rank_eight_le_one
  calc
    _ ≤ ∑ i, gWith (Q i) 2560 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hchart⟩
      have hd := rank_le_of_card_two_pow N (a := 8) hN
      by_cases h : Group.rank N ≤ 5
      · exact ⟨0, N, hN, h, hchart⟩
      by_cases h6 : Group.rank N = 6
      · exact ⟨1, N, hN, h6, hchart⟩
      by_cases h7 : Group.rank N = 7
      · exact ⟨2, N, hN, h7, hchart⟩
      exact ⟨3, N, hN, (show Group.rank N = 8 by omega), hchart⟩
    _ ≤ ∑ i, countCap i * order256ChartCap (rankCap i) := Finset.sum_le_sum fun i _ =>
      (hQ i).trans (Nat.mul_le_mul_right _ (hR i))
    _ = _ := by decide +kernel

/-- The two mixed charts bound the groups at order 2560 with neither
Sylow subgroup normal. -/
theorem order2560_mixed_sylows_le :
    gWith (fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E) 2560 ≤ 307825954531573760 := by
  let Q : Fin 2 → FiniteGrp.{0} → Prop :=
    ![HasOrderFiveKernelChart 128 4, HasOrderFiveKernelChart 256 2]
  calc
    _ ≤ ∑ i, gWith (Q i) 2560 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      intro E hE h
      rcases order2560_chart_of_mixed hE h.1 h.2 with h' | h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    _ ≤ _ := by
      rw [Fin.sum_univ_two]
      exact (Nat.add_le_add order2560_chart_of_order128_le order2560_chart_of_order256_le).trans_eq
        (by decide +kernel)

/-- The explicit Sylow families bound the full group count at order 2560. -/
theorem order2560_le : g 2560 ≤ 453911467444404224 := by
  let Q : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 5, HasNormalSylowTwo,
      fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E]
  have hcover : g 2560 ≤ ∑ i, gWith (Q i) 2560 := by
    have h := Higman.gWith_le_sum_of_order_cover (P := fun _ => True) Q
      (n := 2560) (fun E _ _ => by
        by_cases h5 : HasNormalPrime 5 E
        · exact ⟨0, h5⟩
        by_cases h2 : HasNormalSylowTwo E
        · exact ⟨1, h2⟩
        exact ⟨2, h5, h2⟩)
    simpa only [g, gWith, and_true] using h
  have h5 := (normal_prime_classes_le 5 512 (by decide)).trans
    (Nat.mul_le_mul_left 512 order512_le_two_pow48)
  have h2 := normal_sylow_two_2560_le.trans (Nat.mul_le_mul_left 7 order512_le_two_pow48)
  rw [Fin.sum_univ_three, add_assoc] at hcover
  exact hcover.trans ((Nat.add_le_add h5 (Nat.add_le_add h2 order2560_mixed_sylows_le)).trans_eq
    (by decide +kernel))

/-- The order-2560 contribution fits the exponent-twelve subtotal. -/
theorem order2560_le_two_pow59 : g 2560 ≤ 2 ^ 59 :=
  order2560_le.trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order2560_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2560_le
