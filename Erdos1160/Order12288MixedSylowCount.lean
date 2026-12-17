module

public import Erdos1160.Order6144MixedSylow
import all Erdos1160.Order6144DihedralLangCount
import all Erdos1160.Order6144NormalSylow
import all Erdos1160.Order12288NormalSylowRankCount
import all Erdos1160.Order2560Count
import all Erdos1160.Order768NormalSylowBudget

@[expose] public section

open Equiv Finset

namespace Erdos1160

private theorem order12288_mixed_sylow_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 12288)
    (h2 : ¬ HasNormalSylowTwo G) (h3 : ¬ HasNormalThree G) :
    ExtensionOfKernelOrder 512 (Perm (Fin 4)) G ∨
      ∃ N : FiniteGrp.{0}, Nat.card N = 2048 ∧ HasAtMostFixedDihedralRotation N 128 G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 G := default
  have hG' : Nat.card G = 3 * 2 ^ 12 := hG
  obtain ⟨hk, S, _, d, hprod⟩ :=
    odd_part_three_normal_core_rotation_fixed G 12 hG' P (fun h => h2 ⟨P, h⟩)
  let c := Nat.card {x : P.normalCore // S.conjAct d.rotation x = x}
  change Nat.card (Sylow 3 G) * c = 2048 at hprod
  have hn : Nat.card (Sylow 3 G) ≠ 1 := by
    intro he
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp he.le
    let T : Sylow 3 G := default
    have hT := (sylow_card_index_of_card_eq_two_pow_mul_prime T (by decide)
      (hG'.trans (mul_comm _ _))).1
    exact h3 ⟨T, T.normal_of_subsingleton, hT⟩
  have test : ∀ n ∈ (2048 : ℕ).divisors, n ≡ 1 [MOD 3] → n ≠ 1 → n = 4 ∨ 16 ≤ n := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨⟨c, hprod.symm⟩, by decide⟩) (card_sylow_modEq_one 3 G) hn with h4 | h16
  · rcases odd_part_three_of_four_sylows hG' h4 with ⟨N, hN, hNc⟩ | ⟨f, hf, hker⟩
    · have hp : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by
        rw [hNc, hG]
        decide +kernel
      exact (h2 ⟨Sylow.ofCard N hp, hN⟩).elim
    have hk' : Nat.card f.ker = 512 := by omega
    exact Or.inl (hk' ▸ extensionOfKernelOrder_of_quotient f.ker
      (QuotientGroup.quotientKerEquivOfSurjective f hf))
  · have hc : c ≤ 128 := by
      have hmul := Nat.mul_le_mul_right c h16
      rw [hprod] at hmul
      omega
    exact Or.inr ⟨FiniteGrp.of P.normalCore, hk, S, d, hc⟩

private def symmetricKernelWeight (r : ℕ) : ℕ :=
  binaryInvolutionSum r * 2 ^ (r * (9 - r)) *
    3 ^ (r / 2 + (r / 2).factorial.factorization 3) * 512 ^ 2

private theorem symmetric_kernel_le (N : FiniteGrp.{0}) (hN : Nat.card N = 512) :
    gWith (fun G => Nonempty (GroupExtension N G (Perm (Fin 4)))) 12288 ≤ 144000000000000000000 := by
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 9) hN
  have ha := card_mulAut_frattini_involutive_le_involutionSum N hp (n := 9) hN
  have h := gWith_symmetric_four_binary_fixed_kernel_le hp (m := 1024)
    (hN ▸ (by decide : 512 ∣ 1024)) (by decide) ha
  have hz : Nat.card (Subgroup.center N) ≤ 512 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hN
  rw [hN] at h
  have hcap : ∀ r : Fin 10, symmetricKernelWeight r.val ≤ 144000000000000000000 := by decide +kernel
  exact (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 2))).trans
    (hcap ⟨Group.rank N, (rank_le_of_card_two_pow N (a := 9) hN).trans_lt (by decide)⟩)

private theorem symmetric_sum_le :
    gWith (ExtensionOfKernelOrder 512 (Perm (Fin 4))) 12288 ≤ 40532396646334464000000000000000000 := by
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (Perm (Fin 4)))
  have h := gWith_by_kernel_le P 512 12288 144000000000000000000
    (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩) symmetric_kernel_le
  exact h.trans ((Nat.mul_le_mul_right _ order512_le_two_pow48).trans_eq (by decide))

private def order2048JointInverterCap (r : ℕ) : ℕ :=
  ![0, 0, 1536, 98304, 6291456, 138412032, 1988100096, 10972299264,
    36669751296, 49539121152, 91674378240, 123847802880]
    ⟨r % 12, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 12000 in
private theorem joint_lang_inverter_arithmetic2048 :
    ∀ (r d j : Fin 12) (k : Fin 6), 1 ≤ k.val → d.val + 2 * k.val = r.val →
      j.val ≤ 11 - r.val → 2 ^ j.val * 2 ^ d.val ≤ 128 →
      ((binaryInvolutionSum d.val * movingInverterCap1024 k.val) *
        ((2 ^ j.val) ^ d.val * (2 ^ (11 - r.val) / 2 ^ j.val) ^ k.val)) *
        (2 ^ j.val * 2 ^ d.val) ≤ order2048JointInverterCap r.val := by
  intro r
  fin_cases r <;> decide +kernel

private theorem card_order2048_joint_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 2048)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ 128) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} * Nat.card {x : N // a x = x} ≤ order2048JointInverterCap (Group.rank N) := by
  refine card_binary_joint_inverters_le (n := 11) hN (by decide) 128 order2048JointInverterCap ?_ a ha hF
  intro r d j k hr hk hk' hdim hj hf
  exact joint_lang_inverter_arithmetic2048 ⟨r, by omega⟩ ⟨d, by omega⟩
    ⟨j, by omega⟩ ⟨k, by omega⟩ hk hdim hj hf

private def dihedralWeight (r : ℕ) : ℕ :=
  order1024RotationCap r * order2048JointInverterCap r / 3

private theorem dihedral_fixed_kernel_le (N : FiniteGrp.{0}) (hN : Nat.card N = 2048) :
    gWith (HasAtMostFixedDihedralRotation N 128) 12288 ≤ dihedralWeight (Group.rank N) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 11 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hP : (Nat.card P - 1) / 2 ≤ order1024RotationCap (Group.rank N) := by
    have hcard := Nat.le_of_dvd (by positivity) hdiv
    unfold order1024RotationCap
    omega
  have h := three_mul_gWith_atMostFixed_dihedral_rotation_le N hN' (by decide : 128 < 2 ^ 11) P hP
    (card_order2048_joint_inverters_le hN)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  rw [hN, show 2048 * 6 = 12288 by decide] at h
  simpa only [Nat.mul_comm _ 3] using h

private def order2048RankCap (d : ℕ) : ℕ :=
  if d ≤ 4 then order2048CoveredRankCap d
  else if d = 5 then centralFrattiniRankBound 11 d + noncentralParentCap d
  else noncentralParentCap d

private theorem order2048_rank_le (d : ℕ) (hd : d ≤ 11) :
    gWith (fun P => Group.rank P = d) 2048 ≤ order2048RankCap d := by
  by_cases hlo : d ≤ 4
  · rw [order2048RankCap, ite_eq_left hlo]
    exact (Higman.gWith_le_of_order_cover (fun _ _ hr => ⟨Or.inl (Or.inl (hr.symm ▸ hlo)), hr⟩)).trans
      (order2048_covered_rank_le d hd)
  rw [order2048RankCap, ite_eq_right hlo]
  by_cases h5 : d = 5
  · subst d
    rw [ite_eq_left rfl]
    let F : Fin 2 → FiniteGrp.{0} → Prop :=
      ![fun P => Group.rank P = 5 ∧ frattini P ≤ Subgroup.center P,
        fun P => Group.rank P = 5 ∧ ¬ frattini P ≤ Subgroup.center P]
    have h := Higman.gWith_le_sum_of_order_cover F (n := 2048) (P := fun P => Group.rank P = 5) (by
      intro P _ hr
      by_cases hc : frattini P ≤ Subgroup.center P
      · exact ⟨0, hr, hc⟩
      · exact ⟨1, hr, hc⟩)
    rw [Fin.sum_univ_two] at h
    exact h.trans (Nat.add_le_add (central_frattini_rank_classes_le 11 5 (by decide))
      (noncentral_parent_le 5 (by decide) (by decide)))
  rw [ite_eq_right h5]
  have hge : 6 ≤ d := by omega
  interval_cases d
  · exact order2048_rank_six_center_weighted_le
  · exact order2048_rank_seven_parent_bound
  · exact order2048_rank_eight_parent_bound
  · exact rank_two_group_classes_scalarRoot_le 9 1
  · exact rank_two_group_classes_scalarRoot_le 10 0
  · exact rank_two_group_classes_singleStep_le 11 0

private theorem dihedral_sum_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2048 ∧ HasAtMostFixedDihedralRotation N 128 E) 12288 ≤
      1205849565937169056435663406977908736 := by
  let P (N E : FiniteGrp.{0}) := HasAtMostFixedDihedralRotation N 128 E
  let Q (r : Fin 12) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 2048 ∧ Group.rank N = r.val ∧ P N E
  have hQ (r : Fin 12) :
      gWith (Q r) 12288 ≤ gWith (fun N => Group.rank N = r.val) 2048 * dihedralWeight r.val :=
    gWith_by_restricted_kernel_le _ P 2048 12288 (dihedralWeight r.val)
      (fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h)
      (fun N hN hr => hr ▸ dihedral_fixed_kernel_le N hN)
  calc
    _ ≤ ∑ r, gWith (Q r) 12288 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro G _ ⟨N, hN, h⟩
      have hr := rank_le_of_card_two_pow N (a := 11) hN
      exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, h⟩
    _ ≤ ∑ r : Fin 12, order2048RankCap r.val * dihedralWeight r.val :=
      sum_le_sum fun r _ => (hQ r).trans (Nat.mul_le_mul_right _ (order2048_rank_le _ (by omega)))
    _ = _ := by decide +kernel

/-- Bound all classes of order 12288 whose Sylow two and three subgroups both fail to be normal. -/
theorem order12288_mixed_sylow_le :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 12288 ≤
      1250000000000000000000000000000000000 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![ExtensionOfKernelOrder 512 (Perm (Fin 4)),
      fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2048 ∧ HasAtMostFixedDihedralRotation N 128 E]
  have hc := Higman.gWith_le_sum_of_order_cover F (n := 12288)
    (P := fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) (by
      rintro G hG ⟨h2, h3⟩
      rcases order12288_mixed_sylow_cases G hG h2 h3 with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩)
  rw [Fin.sum_univ_two] at hc
  exact hc.trans ((Nat.add_le_add symmetric_sum_le dihedral_sum_le).trans (by decide))

end Erdos1160

/-- info: 'Erdos1160.order12288_mixed_sylow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order12288_mixed_sylow_le
