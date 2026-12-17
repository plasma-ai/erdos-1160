module

import all Erdos1160.Order10240Count
import all Erdos1160.Order12288MixedSylowCount
public import Erdos1160.Order12288Count
public import Erdos1160.Order20480RotationCentralizer
public import Erdos1160.FiveBinarySylowCoordinates
public import Erdos1160.Order1024ClassBound
public import Erdos1160.Order1024RankNineCentralCount
import all Erdos1160.Order6144DihedralLangCount
import all Erdos1160.Order2560Count
import all Erdos1160.Order3072DihedralLangCount
import Erdos1160.RestrictedKernelCount
import Erdos1160.OrderFiveExtensionChartCount
import Erdos1160.OrderFiveOrbitCentralizer
import Erdos1160.OrderThreeHundredTwentyCentralizer
import Erdos1160.Order512CentralFrattiniWeighted
import Erdos1160.Order256RankBudget
import Erdos1160.Order1280And1792NormalSylow
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.DyadicThreeCarry

/-! # Group classes at order 20480 in the exponent-fifteen budget -/

@[expose] public section

namespace Erdos1160

local instance order20480PrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem factorization_glCard_five_le_three_of_rank_le_twelve {d : ℕ} (hd : d ≤ 12) :
    (Higman.glCard d).factorization 5 ≤ 3 := by
  rw [Higman.factorization_glCard_odd_period (p := 5) (e := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
  have hq : d / 4 ≤ 3 := by omega
  have hcheck : ∀ i : Fin 4, i.val.factorial.factorization 5 = 0 := by decide +kernel
  rw [hcheck ⟨d / 4, by omega⟩, add_zero]
  exact hq

private theorem normal_sylow_two_20480_le : gWith HasNormalSylowTwo 20480 ≤ 32 * g 4096 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 5 12 32 (by decide)
  intro P hP
  let S : Sylow 5 (MulAut P) := default
  have hdiv := card_sylow_mulAut_dvd_gl_prime_part (by decide : (5 : ℕ) ≠ 2)
    (IsPGroup.of_card hP) S
  have hval := factorization_glCard_five_le_three_of_rank_le_twelve (rank_le_of_card_two_pow P hP)
  have hs : Nat.card S ≤ 125 :=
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

private theorem order20480_chart_of_mixed {G : FiniteGrp.{0}} (hG : Nat.card G = 20480)
    (h5 : ¬ HasNormalPrime 5 G) (h2 : ¬ HasNormalSylowTwo G) :
    HasOrderFiveKernelChart 1024 4 G ∨ HasOrderFiveKernelChart 2048 2 G := by
  obtain ⟨K, hK, d, r, b, e, hd, hcard, hr, he, hb, hword, hn⟩ :=
    fiveBinary_mixed_coordinates (k := 12) hG h5 h2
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

private theorem card_fixed_by_order_five_of_order2048_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 2048) (a : MulAut N) (ha : orderOf a = 5) :
    Nat.card {x : N // a x = x} ≤ 128 := by
  rw [← Nat.card_congr (Equiv.subtypeEquivRight (fun x => mem_orderFiveFixedSubgroup_iff a x))]
  change Nat.card (Order20480.Fixed a) ≤ 128
  rcases Order20480.fixed_card_cases hN a ha with h | h <;> omega

private def order20480ChartCap (k r : ℕ) : ℕ :=
  (if r ≤ 7 then 8 else 25) * (5 * ((2 ^ k) ^ (r - 4 + 1) * 2 ^ (k - 4)))

private theorem order20480_chart_per_kernel_le (N : FiniteGrp.{0}) {k r d : ℕ}
    (hN : Nat.card N = 2 ^ k) (hk : k = 10 ∨ k = 11) (hr : Group.rank N ≤ r) (hd : 0 < d) :
    gWith (fun E => Nonempty (OrderFiveExtensionChart N E d)) 20480 ≤ order20480ChartCap k r := by
  let R : Sylow 5 (MulAut N) := default
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  have hR : Nat.card R ≤ (if r ≤ 7 then 8 else 25) := by
    by_cases hs : r ≤ 7
    · rw [ite_eq_left hs]
      exact (card_sylow_five_mulAut_of_isPGroup_two_le hP R).trans
        (show 2 ^ (3 * (Group.rank N / 4)) ≤ 2 ^ 3 from
          Nat.pow_le_pow_right (by decide) (by omega))
    · rw [ite_eq_right hs]
      have hdiv := card_sylow_mulAut_dvd_gl_prime_part (by decide : (5 : ℕ) ≠ 2) hP R
      have hval := factorization_glCard_five_le_two_of_rank_le_eleven
        ((rank_le_of_card_two_pow N hN).trans (by omega))
      exact (Nat.le_of_dvd (pow_pos (by decide : 0 < (5 : ℕ)) _) hdiv).trans
        (Nat.pow_le_pow_right (by decide) hval)
  have hC (a : MulAut N) (ha : orderOf a = 5) :
      Nat.card (Subgroup.centralizer ({a} : Set (MulAut N))) ≤ (2 ^ k) ^ (r - 4 + 1) := by
    rw [← hN]
    exact (card_centralizer_order_five_mulAut_le_power_rank hP a ha).trans
      (Nat.pow_le_pow_right Nat.card_pos (by omega))
  have hB (a : MulAut N) (ha : orderOf a = 5) : Nat.card {x : N // a x = x} ≤ 2 ^ (k - 4) := by
    rcases hk with rfl | rfl
    · exact card_fixed_by_order_five_of_order1024_le hN a ha
    · exact card_fixed_by_order_five_of_order2048_le hN a ha
  exact (OrderFiveExtensionChart.gWith_orderFiveExtensionChart_le N hd R hC hB).trans
    (Nat.mul_le_mul_right _ hR)

private theorem order20480_chart_of_order1024_le :
    gWith (HasOrderFiveKernelChart 1024 4) 20480 ≤ 10176703628936801459055223803740160 := by
  let R (i : Fin 6) (N : FiniteGrp.{0}) :=
    (![Group.rank N ≤ 5, Group.rank N = 6, Group.rank N = 7, Group.rank N = 8, Group.rank N = 9, Group.rank N = 10] : Fin 6 → Prop) i
  let P (N E : FiniteGrp.{0}) := Nonempty (OrderFiveExtensionChart N E 4)
  let Q (i : Fin 6) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧ R i N ∧ P N E
  let rankCap : Fin 6 → ℕ := ![5, 6, 7, 8, 9, 10]
  let countCap : Fin 6 → ℕ := ![1152921504606846976, 13133066850566543, 9035305195293553, 1127004541208977, 8439200, 1]
  have hQ (i : Fin 6) : gWith (Q i) 20480 ≤ gWith (R i) 1024 * order20480ChartCap 10 (rankCap i) := by
    apply gWith_by_restricted_kernel_le (R i) P 1024 20480 (order20480ChartCap 10 (rankCap i))
    · rintro N N' E e ⟨c⟩
      exact ⟨c.changeKernel e⟩
    · intro N hN hr
      refine order20480_chart_per_kernel_le N hN (by decide) ?_ (by decide)
      fin_cases i
      · exact hr
      · exact (show Group.rank N = 6 from hr).le
      · exact (show Group.rank N = 7 from hr).le
      · exact (show Group.rank N = 8 from hr).le
      · exact (show Group.rank N = 9 from hr).le
      · exact (show Group.rank N = 10 from hr).le
  have hR (i : Fin 6) : gWith (R i) 1024 ≤ countCap i := by
    fin_cases i
    · refine le_trans ?_ order1024_classes_le_two_pow60
      apply Set.ncard_le_ncard _ (classes_finite 1024)
      exact Set.image_mono fun _ h => h.1
    · exact order1024_rank_6_dihedral_kernel_classes_le
    · exact order1024_rank_seven_classes_le
    · exact order1024_rank_8_dihedral_kernel_classes_le
    · exact order1024_rank_nine_central_classes_le
    · exact (rank_two_group_classes_le 10 0).trans_eq (by decide +kernel)
  calc
    _ ≤ ∑ i, gWith (Q i) 20480 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hchart⟩
      have hd := rank_le_of_card_two_pow N (a := 10) hN
      by_cases h5 : Group.rank N ≤ 5
      · exact ⟨0, N, hN, h5, hchart⟩
      by_cases h6 : Group.rank N = 6
      · exact ⟨1, N, hN, h6, hchart⟩
      by_cases h7 : Group.rank N = 7
      · exact ⟨2, N, hN, h7, hchart⟩
      by_cases h8 : Group.rank N = 8
      · exact ⟨3, N, hN, h8, hchart⟩
      by_cases h9 : Group.rank N = 9
      · exact ⟨4, N, hN, h9, hchart⟩
      exact ⟨5, N, hN, (show Group.rank N = 10 by omega), hchart⟩
    _ ≤ ∑ i, countCap i * order20480ChartCap 10 (rankCap i) := Finset.sum_le_sum fun i _ =>
      (hQ i).trans (Nat.mul_le_mul_right _ (hR i))
    _ = _ := by decide +kernel

private def fiveRotationCap (r : ℕ) : ℕ :=
  25 * (5 * (min (2048 ^ (r - 4 + 1)) (max (2048 ^ 2 * 8 ^ 3) (2048 * 128 ^ (r - 4))) * 128))

private theorem five_chart_per_kernel (N : FiniteGrp.{0}) (hN : Nat.card N = 2048) :
    gWith (fun E => Nonempty (OrderFiveExtensionChart N E 2)) 20480 ≤ fiveRotationCap (Group.rank N) := by
  let R : Sylow 5 (MulAut N) := default
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 11) hN
  have hd := card_sylow_mulAut_dvd_gl_prime_part (by decide : (5 : ℕ) ≠ 2) hp R
  have hf := factorization_glCard_five_le_two_of_rank_le_eleven (rank_le_of_card_two_pow N (a := 11) hN)
  have hR : Nat.card R ≤ 25 := (Nat.le_of_dvd (pow_pos (by decide : 0 < (5 : ℕ)) _) hd).trans
    (Nat.pow_le_pow_right (by decide) hf)
  have hC (a : MulAut N) (ha : orderOf a = 5) := le_min
    (hN ▸ card_centralizer_order_five_mulAut_le_power_rank hp a ha) (Order20480.centralizer_cap hN a ha)
  exact (OrderFiveExtensionChart.gWith_orderFiveExtensionChart_le N (by decide : 0 < 2) R hC
    (card_fixed_by_order_five_of_order2048_le hN)).trans (Nat.mul_le_mul_right _ hR)

private theorem five_chart_sum :
    gWith (HasOrderFiveKernelChart 2048 2) 20480 ≤ 2 ^ 135 := by
  let P (N E : FiniteGrp.{0}) := Nonempty (OrderFiveExtensionChart N E 2)
  let Q (r : Fin 12) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 2048 ∧ Group.rank N = r.val ∧ P N E
  have hQ (r : Fin 12) : gWith (Q r) 20480 ≤
      gWith (fun N => Group.rank N = r.val) 2048 * fiveRotationCap r.val :=
    gWith_by_restricted_kernel_le _ P 2048 20480 (fiveRotationCap r.val)
      (fun _ _ _ e ⟨c⟩ => ⟨c.changeKernel e⟩)
      (fun N hN hr => hr ▸ five_chart_per_kernel N hN)
  calc
    _ ≤ ∑ r, gWith (Q r) 20480 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro G _ ⟨N,hN,h⟩
      have hr := rank_le_of_card_two_pow N (a := 11) hN
      exact ⟨⟨Group.rank N,by omega⟩,N,hN,rfl,h⟩
    _ ≤ ∑ r : Fin 12, order2048RankCap r.val * fiveRotationCap r.val :=
      Finset.sum_le_sum fun r _ => (hQ r).trans (Nat.mul_le_mul_right _ (order2048_rank_le _ (by omega)))
    _ ≤ _ := by decide +kernel

private theorem mixed_sum :
    gWith (fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E) 20480 ≤ 10176703628936801459055223803740160 + 2 ^ 135 := by
  let Q : Fin 2 → FiniteGrp.{0} → Prop :=
    ![HasOrderFiveKernelChart 1024 4, HasOrderFiveKernelChart 2048 2]
  calc
    _ ≤ ∑ i, gWith (Q i) 20480 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      intro E hE h
      rcases order20480_chart_of_mixed hE h.1 h.2 with h' | h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    _ ≤ _ := by
      rw [Fin.sum_univ_two]
      exact (Nat.add_le_add order20480_chart_of_order1024_le five_chart_sum).trans_eq
        (by decide +kernel)

/-- The explicit Sylow families bound the full group count at order 20480. -/
theorem order20480_le_two_pow_138 : g 20480 ≤ 2 ^ 138 := by
  let Q : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 5, HasNormalSylowTwo,
      fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E]
  have hcover : g 20480 ≤ ∑ i, gWith (Q i) 20480 := by
    have h := Higman.gWith_le_sum_of_order_cover (P := fun _ => True) Q
      (n := 20480) (fun E _ _ => by
        by_cases h5 : HasNormalPrime 5 E
        · exact ⟨0, h5⟩
        by_cases h2 : HasNormalSylowTwo E
        · exact ⟨1, h2⟩
        exact ⟨2, h5, h2⟩)
    simpa only [g, gWith, and_true] using h
  have h4096 : g 4096 ≤ 990735993348860970138558416725999616 := by
    have hh := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 12) (by decide)
    change 2 * g 4096 ≤ g 12288 at hh
    have hc := order12288_count_le
    omega
  have h5 := (normal_prime_classes_le 5 4096 (by decide)).trans
    (Nat.mul_le_mul_left 4096 h4096)
  have h2 := normal_sylow_two_20480_le.trans (Nat.mul_le_mul_left 32 h4096)
  rw [Fin.sum_univ_three, add_assoc] at hcover
  exact hcover.trans ((Nat.add_le_add h5 (Nat.add_le_add h2 mixed_sum)).trans
    (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.order20480_le_two_pow_138' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order20480_le_two_pow_138
