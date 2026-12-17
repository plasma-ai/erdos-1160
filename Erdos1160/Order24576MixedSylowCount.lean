module

public import Erdos1160.Order6144MixedSylow
import all Erdos1160.Order6144DihedralLangCount
import all Erdos1160.BinaryTernaryTwelveInverters
import all Erdos1160.Order12288NormalSylowRankFive
import Erdos1160.Order1024ClassBound
import all Erdos1160.Order6144NormalSylow
import all Erdos1160.Order12288NormalSylowRankCount
import all Erdos1160.Order2560Count
import all Erdos1160.Order768NormalSylowBudget

@[expose] public section

open Equiv Finset

namespace Erdos1160

private theorem order24576_mixed_sylow_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 24576)
    (h2 : ¬ HasNormalSylowTwo G) (h3 : ¬ HasNormalThree G) :
    ExtensionOfKernelOrder 1024 (Perm (Fin 4)) G ∨
      ∃ N : FiniteGrp.{0}, Nat.card N = 4096 ∧ HasAtMostFixedDihedralRotation N 256 G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 G := default
  have hG' : Nat.card G = 3 * 2 ^ 13 := hG
  obtain ⟨hk, S, _, d, hprod⟩ :=
    odd_part_three_normal_core_rotation_fixed G 13 hG' P (fun h => h2 ⟨P, h⟩)
  let c := Nat.card {x : P.normalCore // S.conjAct d.rotation x = x}
  change Nat.card (Sylow 3 G) * c = 4096 at hprod
  have hn : Nat.card (Sylow 3 G) ≠ 1 := by
    intro he
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp he.le
    let T : Sylow 3 G := default
    have hT := (sylow_card_index_of_card_eq_two_pow_mul_prime T (by decide)
      (hG'.trans (mul_comm _ _))).1
    exact h3 ⟨T, T.normal_of_subsingleton, hT⟩
  have test : ∀ n ∈ (4096 : ℕ).divisors, n ≡ 1 [MOD 3] → n ≠ 1 → n = 4 ∨ 16 ≤ n := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨⟨c, hprod.symm⟩, by decide⟩) (card_sylow_modEq_one 3 G) hn with h4 | h16
  · rcases odd_part_three_of_four_sylows hG' h4 with ⟨N, hN, hNc⟩ | ⟨f, hf, hker⟩
    · have hp : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by
        rw [hNc, hG]
        decide +kernel
      exact (h2 ⟨Sylow.ofCard N hp, hN⟩).elim
    have hk' : Nat.card f.ker = 1024 := by omega
    exact Or.inl (hk' ▸ extensionOfKernelOrder_of_quotient f.ker
      (QuotientGroup.quotientKerEquivOfSurjective f hf))
  · have hc : c ≤ 256 := by
      have hmul := Nat.mul_le_mul_right c h16
      rw [hprod] at hmul
      omega
    exact Or.inr ⟨FiniteGrp.of P.normalCore, hk, S, d, hc⟩

private def symmetricKernelWeight (r : ℕ) : ℕ :=
  binaryInvolutionSum r * 2 ^ (r * (10 - r)) *
    3 ^ (r / 2 + (r / 2).factorial.factorization 3) * 1024 ^ 2

private theorem symmetric_kernel_le (N : FiniteGrp.{0}) (hN : Nat.card N = 1024) :
    gWith (fun G => Nonempty (GroupExtension N G (Perm (Fin 4)))) 24576 ≤ 1383660473988565325316096 := by
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 10) hN
  have ha := card_mulAut_frattini_involutive_le_involutionSum N hp (n := 10) hN
  have h := gWith_symmetric_four_binary_fixed_kernel_le hp (m := 1024)
    (hN ▸ (by decide : 1024 ∣ 1024)) (by decide) ha
  have hz : Nat.card (Subgroup.center N) ≤ 1024 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hN
  rw [hN] at h
  have hcap : ∀ r : Fin 11, symmetricKernelWeight r.val ≤ 1383660473988565325316096 := by decide +kernel
  exact (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 2))).trans
    (hcap ⟨Group.rank N, (rank_le_of_card_two_pow N (a := 10) hN).trans_lt (by decide)⟩)

private theorem symmetric_sum_le :
    gWith (ExtensionOfKernelOrder 1024 (Perm (Fin 4))) 24576 ≤ 1595251915535919788116370201974913101725696 := by
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (Perm (Fin 4)))
  have h := gWith_by_kernel_le P 1024 24576 1383660473988565325316096
    (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩) symmetric_kernel_le
  exact h.trans ((Nat.mul_le_mul_right _ order1024_classes_le_two_pow60).trans_eq (by decide))

private def order4096JointInverterCap (r : ℕ) : ℕ :=
  ![0, 0, 3072, 393216, 50331648, 2214592512, 63619203072, 702227152896, 4693728165888, 12682015014912, 20336577871872, 31705037537280, 50841444679680]
    ⟨r % 13, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 12000 in
private theorem joint_lang_inverter_arithmetic4096 :
    ∀ (r d j : Fin 13) (k : Fin 7), 1 ≤ k.val → d.val + 2 * k.val = r.val →
      j.val ≤ 12 - r.val → 2 ^ j.val * 2 ^ d.val ≤ 256 →
      ((binaryInvolutionSum d.val * movingInverterCap4096 k.val) *
        ((2 ^ j.val) ^ d.val * (2 ^ (12 - r.val) / 2 ^ j.val) ^ k.val)) *
        (2 ^ j.val * 2 ^ d.val) ≤ order4096JointInverterCap r.val := by
  intro r
  fin_cases r <;> decide +kernel

private theorem card_order4096_joint_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 4096)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ 256) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} * Nat.card {x : N // a x = x} ≤ order4096JointInverterCap (Group.rank N) := by
  refine card_binary_joint_inverters_le_twelve (n := 12) hN (by decide) 256 order4096JointInverterCap ?_ a ha hF
  intro r d j k hr hk hk' hdim hj hf
  exact joint_lang_inverter_arithmetic4096 ⟨r, by omega⟩ ⟨d, by omega⟩
    ⟨j, by omega⟩ ⟨k, by omega⟩ hk hdim hj hf

private def dihedralWeight (r : ℕ) : ℕ :=
  order1024RotationCap r * order4096JointInverterCap r / 3

private theorem dihedral_fixed_kernel_le (N : FiniteGrp.{0}) (hN : Nat.card N = 4096) :
    gWith (HasAtMostFixedDihedralRotation N 256) 24576 ≤ dihedralWeight (Group.rank N) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 12 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hP : (Nat.card P - 1) / 2 ≤ order1024RotationCap (Group.rank N) := by
    have hcard := Nat.le_of_dvd (by positivity) hdiv
    unfold order1024RotationCap
    omega
  have h := three_mul_gWith_atMostFixed_dihedral_rotation_le N hN' (by decide : 256 < 2 ^ 12) P hP
    (card_order4096_joint_inverters_le hN)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  rw [hN, show 4096 * 6 = 24576 by decide] at h
  simpa only [Nat.mul_comm _ 3] using h

private def order4096RankCap (d : ℕ) : ℕ :=
  if d ≤ 3 then coveredKernelCap d
  else if d = 4 then 328229049645847177870151730069504
  else if d = 5 then centralFrattiniRankBound 12 5 + 3367004774463760798428206678933504
  else highRankKernelCap d

private theorem order4096_rank_le (d : ℕ) (hd : d ≤ 12) :
    gWith (fun P => Group.rank P = d) 4096 ≤ order4096RankCap d := by
  by_cases hlo : d ≤ 3
  · rw [order4096RankCap, ite_eq_left hlo]
    exact (Higman.gWith_le_of_order_cover (fun _ _ hr => ⟨Or.inl (Or.inl (hr ▸ hlo)), hr⟩)).trans
      (covered_kernel_le d hd)
  rw [order4096RankCap, ite_eq_right hlo]
  by_cases h4 : d = 4
  · subst d
    exact order4096_rank_four_le_depth_histogram
  rw [ite_eq_right h4]
  by_cases h5 : d = 5
  · subst d
    rw [ite_eq_left rfl]
    let F : Fin 2 → FiniteGrp.{0} → Prop :=
      ![fun P => Group.rank P = 5 ∧ frattini P ≤ Subgroup.center P, Order4096NoncentralRankFive]
    have h := Higman.gWith_le_sum_of_order_cover F (n := 4096) (P := fun P => Group.rank P = 5) (by
      intro P _ hr
      by_cases hc : frattini P ≤ Subgroup.center P
      · exact ⟨0, hr, hc⟩
      · exact ⟨1, hr, hc⟩)
    rw [Fin.sum_univ_two] at h
    exact h.trans (Nat.add_le_add (central_frattini_rank_classes_le 12 5 (by decide))
      order4096_noncentral_rank_five_le)
  rw [ite_eq_right h5]
  exact high_rank_kernel_le d (by omega) hd

private theorem dihedral_sum_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 4096 ∧ HasAtMostFixedDihedralRotation N 256 E) 24576 ≤
      29831975921870091229972706378689150859784224768 := by
  let P (N E : FiniteGrp.{0}) := HasAtMostFixedDihedralRotation N 256 E
  let Q (r : Fin 13) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 4096 ∧ Group.rank N = r.val ∧ P N E
  have hQ (r : Fin 13) :
      gWith (Q r) 24576 ≤ gWith (fun N => Group.rank N = r.val) 4096 * dihedralWeight r.val :=
    gWith_by_restricted_kernel_le _ P 4096 24576 (dihedralWeight r.val)
      (fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h)
      (fun N hN hr => hr ▸ dihedral_fixed_kernel_le N hN)
  calc
    _ ≤ ∑ r, gWith (Q r) 24576 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro G _ ⟨N, hN, h⟩
      have hr := rank_le_of_card_two_pow N (a := 12) hN
      exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, h⟩
    _ ≤ ∑ r : Fin 13, order4096RankCap r.val * dihedralWeight r.val :=
      sum_le_sum fun r _ => (hQ r).trans (Nat.mul_le_mul_right _ (order4096_rank_le _ (by omega)))
    _ ≤ _ := by decide +kernel

/-- Bound all classes of order 24576 whose Sylow two and three subgroups both fail to be normal. -/
theorem order24576_mixed_sylow_le :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 24576 ≤
      29833571173785627149760822748891125772885950464 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![ExtensionOfKernelOrder 1024 (Perm (Fin 4)),
      fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 4096 ∧ HasAtMostFixedDihedralRotation N 256 E]
  have hc := Higman.gWith_le_sum_of_order_cover F (n := 24576)
    (P := fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) (by
      rintro G hG ⟨h2, h3⟩
      rcases order24576_mixed_sylow_cases G hG h2 h3 with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩)
  rw [Fin.sum_univ_two] at hc
  exact hc.trans ((Nat.add_le_add symmetric_sum_le dihedral_sum_le).trans (by decide))

end Erdos1160

/-- info: 'Erdos1160.order24576_mixed_sylow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order24576_mixed_sylow_le
