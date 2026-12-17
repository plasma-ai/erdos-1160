module

import all Erdos1160.Order5120Count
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

/-!
# Group classes at order 10240

The normal Sylow cases use the class bound at order 2048. The other groups have
an order-five rotation on a binary core of order 512 or 1024. The generator rank
of the core bounds the number of rotation charts.
-/

@[expose] public section

namespace Erdos1160

local instance order10240PrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem factorization_glCard_five_le_two_of_rank_le_eleven {d : ℕ} (hd : d ≤ 11) :
    (Higman.glCard d).factorization 5 ≤ 2 := by
  rw [Higman.factorization_glCard_odd_period (p := 5) (e := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
  have hq : d / 4 ≤ 2 := by omega
  have hcheck : ∀ i : Fin 3, i.val.factorial.factorization 5 = 0 := by decide +kernel
  rw [hcheck ⟨d / 4, by omega⟩, add_zero]
  exact hq

private theorem normal_sylow_two_10240_le : gWith HasNormalSylowTwo 10240 ≤ 7 * g 2048 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 5 11 7 (by decide)
  intro P hP
  let S : Sylow 5 (MulAut P) := default
  have hdiv := card_sylow_mulAut_dvd_gl_prime_part (by decide : (5 : ℕ) ≠ 2)
    (IsPGroup.of_card hP) S
  have hval := factorization_glCard_five_le_two_of_rank_le_eleven (rank_le_of_card_two_pow P hP)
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

private theorem order10240_chart_of_mixed {G : FiniteGrp.{0}} (hG : Nat.card G = 10240)
    (h5 : ¬ HasNormalPrime 5 G) (h2 : ¬ HasNormalSylowTwo G) :
    HasOrderFiveKernelChart 512 4 G ∨ HasOrderFiveKernelChart 1024 2 G := by
  obtain ⟨K, hK, d, r, b, e, hd, hcard, hr, he, hb, hword, hn⟩ :=
    fiveBinary_mixed_coordinates (k := 11) hG h5 h2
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

private theorem card_fixed_by_order_five_of_order1024_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 1024) (a : MulAut N) (ha : orderOf a = 5) :
    Nat.card {x : N // a x = x} ≤ 64 := by
  let A := Subgroup.zpowers a
  let F := orderFiveFixedSubgroup a
  have hA : IsPGroup 5 A := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, ha, pow_one])
  have hNp : IsPGroup 2 N := IsPGroup.of_card (n := 10) hN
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
  have hj10 : j < 10 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (show 2 ^ j < 2 ^ 10 from hlt)
  have hj6 : j ≤ 6 := by interval_cases j <;> norm_num at *
  rw [← Nat.card_congr (Equiv.subtypeEquivRight (fun x => mem_orderFiveFixedSubgroup_iff a x))]
  change Nat.card F ≤ _
  rw [hj]
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj6

private def order10240ChartCap (k r : ℕ) : ℕ :=
  (if r ≤ 7 then 8 else 25) * (5 * ((2 ^ k) ^ (r - 4 + 1) * 2 ^ (k - 4)))

private theorem order10240_chart_per_kernel_le (N : FiniteGrp.{0}) {k r d : ℕ}
    (hN : Nat.card N = 2 ^ k) (hk : k = 9 ∨ k = 10) (hr : Group.rank N ≤ r) (hd : 0 < d) :
    gWith (fun E => Nonempty (OrderFiveExtensionChart N E d)) 10240 ≤ order10240ChartCap k r := by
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
    · exact card_fixed_by_order_five_of_order512_le hN a ha
    · exact card_fixed_by_order_five_of_order1024_le hN a ha
  exact (OrderFiveExtensionChart.gWith_orderFiveExtensionChart_le N hd R hC hB).trans
    (Nat.mul_le_mul_right _ hR)

private theorem order10240_chart_of_order512_le :
    gWith (HasOrderFiveKernelChart 512 4) 10240 ≤ 3823633898320857713868800 := by
  let R (i : Fin 5) (N : FiniteGrp.{0}) :=
    (![Group.rank N ≤ 5, Group.rank N = 6, Group.rank N = 7, Group.rank N = 8, Group.rank N = 9] : Fin 5 → Prop) i
  let P (N E : FiniteGrp.{0}) := Nonempty (OrderFiveExtensionChart N E 4)
  let Q (i : Fin 5) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 512 ∧ R i N ∧ P N E
  let rankCap : Fin 5 → ℕ := ![5, 6, 7, 8, 9]
  let countCap : Fin 5 → ℕ := ![281474976710656, 765880465166, 34899688943, 1127782, 5122]
  have hQ (i : Fin 5) : gWith (Q i) 10240 ≤ gWith (R i) 512 * order10240ChartCap 9 (rankCap i) := by
    apply gWith_by_restricted_kernel_le (R i) P 512 10240 (order10240ChartCap 9 (rankCap i))
    · rintro N N' E e ⟨c⟩
      exact ⟨c.changeKernel e⟩
    · intro N hN hr
      refine order10240_chart_per_kernel_le N hN (by decide) ?_ (by decide)
      fin_cases i
      · exact hr
      · exact (show Group.rank N = 6 from hr).le
      · exact (show Group.rank N = 7 from hr).le
      · exact (show Group.rank N = 8 from hr).le
      · exact (show Group.rank N = 9 from hr).le
  have hR (i : Fin 5) : gWith (R i) 512 ≤ countCap i := by
    fin_cases i
    · refine le_trans ?_ order512_le_two_pow48
      apply Set.ncard_le_ncard _ (classes_finite 512)
      exact Set.image_mono fun _ h => h.1
    · exact order512_rank_six_classes_le
    · exact order512_rank_seven_classes_le
    · exact (order512_high_rank_classes_le (r := 8) (by decide) (by decide)).trans_eq (by decide +kernel)
    · exact (order512_high_rank_classes_le (r := 9) (by decide) (by decide)).trans_eq (by decide +kernel)
  calc
    _ ≤ ∑ i, gWith (Q i) 10240 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hchart⟩
      have hd := rank_le_of_card_two_pow N (a := 9) hN
      by_cases h5 : Group.rank N ≤ 5
      · exact ⟨0, N, hN, h5, hchart⟩
      by_cases h6 : Group.rank N = 6
      · exact ⟨1, N, hN, h6, hchart⟩
      by_cases h7 : Group.rank N = 7
      · exact ⟨2, N, hN, h7, hchart⟩
      by_cases h8 : Group.rank N = 8
      · exact ⟨3, N, hN, h8, hchart⟩
      exact ⟨4, N, hN, (show Group.rank N = 9 by omega), hchart⟩
    _ ≤ ∑ i, countCap i * order10240ChartCap 9 (rankCap i) := Finset.sum_le_sum fun i _ =>
      (hQ i).trans (Nat.mul_le_mul_right _ (hR i))
    _ = _ := by decide +kernel

private theorem order10240_chart_of_order1024_le :
    gWith (HasOrderFiveKernelChart 1024 2) 10240 ≤ 10176703628936801459055223803740160 := by
  let R (i : Fin 6) (N : FiniteGrp.{0}) :=
    (![Group.rank N ≤ 5, Group.rank N = 6, Group.rank N = 7, Group.rank N = 8, Group.rank N = 9, Group.rank N = 10] : Fin 6 → Prop) i
  let P (N E : FiniteGrp.{0}) := Nonempty (OrderFiveExtensionChart N E 2)
  let Q (i : Fin 6) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧ R i N ∧ P N E
  let rankCap : Fin 6 → ℕ := ![5, 6, 7, 8, 9, 10]
  let countCap : Fin 6 → ℕ := ![1152921504606846976, 13133066850566543, 9035305195293553, 1127004541208977, 8439200, 1]
  have hQ (i : Fin 6) : gWith (Q i) 10240 ≤ gWith (R i) 1024 * order10240ChartCap 10 (rankCap i) := by
    apply gWith_by_restricted_kernel_le (R i) P 1024 10240 (order10240ChartCap 10 (rankCap i))
    · rintro N N' E e ⟨c⟩
      exact ⟨c.changeKernel e⟩
    · intro N hN hr
      refine order10240_chart_per_kernel_le N hN (by decide) ?_ (by decide)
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
    _ ≤ ∑ i, gWith (Q i) 10240 := by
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
    _ ≤ ∑ i, countCap i * order10240ChartCap 10 (rankCap i) := Finset.sum_le_sum fun i _ =>
      (hQ i).trans (Nat.mul_le_mul_right _ (hR i))
    _ = _ := by decide +kernel

/-- The two mixed charts bound the groups at order 10240 with neither
Sylow subgroup normal. -/
theorem order10240_mixed_sylows_le :
    gWith (fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E) 10240 ≤ 10176703632760435357376081517608960 := by
  let Q : Fin 2 → FiniteGrp.{0} → Prop :=
    ![HasOrderFiveKernelChart 512 4, HasOrderFiveKernelChart 1024 2]
  calc
    _ ≤ ∑ i, gWith (Q i) 10240 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      intro E hE h
      rcases order10240_chart_of_mixed hE h.1 h.2 with h' | h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    _ ≤ _ := by
      rw [Fin.sum_univ_two]
      exact (Nat.add_le_add order10240_chart_of_order512_le order10240_chart_of_order1024_le).trans_eq
        (by decide +kernel)

/-- The explicit Sylow families bound the full group count at order 10240. -/
theorem order10240_le : g 10240 ≤ 10181084262772810319921642229370880 := by
  let Q : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 5, HasNormalSylowTwo,
      fun E => ¬ HasNormalPrime 5 E ∧ ¬ HasNormalSylowTwo E]
  have hcover : g 10240 ≤ ∑ i, gWith (Q i) 10240 := by
    have h := Higman.gWith_le_sum_of_order_cover (P := fun _ => True) Q
      (n := 10240) (fun E _ _ => by
        by_cases h5 : HasNormalPrime 5 E
        · exact ⟨0, h5⟩
        by_cases h2 : HasNormalSylowTwo E
        · exact ⟨1, h2⟩
        exact ⟨2, h5, h2⟩)
    simpa only [g, gWith, and_true] using h
  have h5 := (normal_prime_classes_le 5 2048 (by decide)).trans
    (Nat.mul_le_mul_left 2048 order2048_classes_le_of_order6144)
  have h2 := normal_sylow_two_10240_le.trans (Nat.mul_le_mul_left 7 order2048_classes_le_of_order6144)
  rw [Fin.sum_univ_three, add_assoc] at hcover
  exact hcover.trans ((Nat.add_le_add h5 (Nat.add_le_add h2 order10240_mixed_sylows_le)).trans_eq
    (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.order10240_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order10240_le
