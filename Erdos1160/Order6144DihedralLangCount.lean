module

public import Erdos1160.Order3072RankFiveDihedral
public import Erdos1160.BinaryTernaryFrattiniLangGenerators
import Erdos1160.BinaryInvolutionSum
import Erdos1160.BinaryTernaryMovingSix
import Erdos1160.FrattiniImageSylowThree
import Erdos1160.FrattiniMixedLangOrbitCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderFiveHundredTwelveRankTwo
import Erdos1160.Order512RankThreeVerifiedCount
import Erdos1160.Order512RankFourCount
import Erdos1160.Order1536NormalThreeWeighted
import Erdos1160.Order512CentralFrattiniWeighted
import Erdos1160.Order512RankSixNoncentralBudget
import Erdos1160.RestrictedKernelCount
import all Erdos1160.BinaryTernaryInverterSplit
import all Erdos1160.BinaryTernaryMovingDimensions
import all Erdos1160.OrderSixtyFourFrattiniInverters
import all Erdos1160.Order1536NoncentralFrattiniReduction
import all Erdos1160.Order3072RankFiveDihedral

import all Erdos1160.Order3072DihedralLangCount
public import Erdos1160.Order1024RankSixFrattiniCount

@[expose] public section

namespace Erdos1160

private def movingInverterCap1024 (k : ℕ) : ℕ :=
  if k = 1 then 3 else if k = 2 then 30 else if k = 3 then 1395 else if k = 4 then 200787 else 109221651

private theorem card_moving_inverters_le1024
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (hfree : ∀ x, a x = x → x = 0)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 5) (hm : Module.finrank (ZMod 2) V = 2 * k) :
    Nat.card (BinaryInverters a) ≤ movingInverterCap1024 k := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  interval_cases k
  · exact card_binary_inverters_le_three ha hfree hm
  · exact card_binary_inverters_le_thirty ha hfree hm (five_le_card_invariant_binary_planes a ha hfree hm)
  · exact card_binary_inverters_le_1395 ha hfree hm
  · have h := (card_binary_inverters_le_moved_subspaces ha hfree (by decide : 0 < 4) hm).trans
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    rw [Higman.card_dimSubspace_eq_gaussCard, ← Higman.gaussProduct_eq_gaussCard, hm] at h
    exact h.trans_eq (by decide +kernel)

  · have h := (card_binary_inverters_le_moved_subspaces ha hfree (by decide : 0 < 5) hm).trans
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    rw [Higman.card_dimSubspace_eq_gaussCard, ← Higman.gaussProduct_eq_gaussCard, hm] at h
    exact h.trans_eq (by decide +kernel)

private def order1024JointInverterCap (r : ℕ) : ℕ :=
  ![0, 0, 768, 24576, 786432, 8650752, 62128128, 171442176, 286482432, 428605440, 716206080]
    ⟨r % 11, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 12000 in
private theorem joint_lang_inverter_arithmetic1024 :
    ∀ (r d j : Fin 11) (k : Fin 6), 1 ≤ k.val → d.val + 2 * k.val = r.val →
      j.val ≤ 10 - r.val → 2 ^ j.val * 2 ^ d.val ≤ 64 →
      ((binaryInvolutionSum d.val * movingInverterCap1024 k.val) *
        ((2 ^ j.val) ^ d.val * (2 ^ (10 - r.val) / 2 ^ j.val) ^ k.val)) *
        (2 ^ j.val * 2 ^ d.val) ≤ order1024JointInverterCap r.val := by
  intro r
  fin_cases r <;> decide +kernel

private theorem moving_finrank_eq_two_mul_of_rank_le_eleven
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (hne : a ≠ 1)
    (hV : Module.finrank (ZMod 2) V ≤ 11) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ Module.finrank (ZMod 2) (ternaryMoving a) = 2 * k := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let M := ternaryMoving a
  let m := Module.finrank (ZMod 2) M
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  have hmod := binary_card_mod_three_of_fixed_free (ternaryMovingRotation a ha)
    (ternaryMovingRotation_cube a ha) (ternaryMovingRotation_free a ha)
  change Nat.card M % 3 = 1 at hmod
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hmod
  have hm0 : m ≠ 0 := by
    intro hm
    have hM : M = ⊥ := Submodule.finrank_eq_zero.mp hm
    have hF : ternaryFixed a = ⊤ := by
      simpa only [show ternaryMoving a = ⊥ from hM, sup_bot_eq] using
        (ternaryFixed_isCompl_moving a ha).sup_eq_top
    apply hne
    apply LinearEquiv.ext
    intro x
    exact (mem_ternaryFixed_iff a x).mp (hF.symm ▸ Submodule.mem_top)
  have hm11 := (Submodule.finrank_le M).trans hV
  change m ≤ 11 at hm11
  change 2 ^ m % 3 = 1 at hmod
  have harith : ∀ i : Fin 12, 2 ^ i.val % 3 = 1 → i.val ≠ 0 →
      ∃ k : Fin 6, 1 ≤ k.val ∧ i.val = 2 * k.val := by decide +kernel
  obtain ⟨k, hk, hmk⟩ := harith ⟨m, by omega⟩ hmod hm0
  exact ⟨k.val, hk, by omega, hmk⟩

private theorem card_binary_joint_inverters_le {n : ℕ} {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 2 ^ n) (hn : n ≤ 11) (F : ℕ) (B : ℕ → ℕ)
    (hnum : ∀ r d j k : ℕ, r ≤ n → 1 ≤ k → k ≤ 5 → d + 2 * k = r →
      j ≤ n - r → 2 ^ j * 2 ^ d ≤ F →
      (binaryInvolutionSum d * movingInverterCap1024 k) *
        ((2 ^ j) ^ d * (2 ^ (n - r) / 2 ^ j) ^ k) * (2 ^ j * 2 ^ d) ≤ B r)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ F) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} * Nat.card {x : N // a x = x} ≤ B (Group.rank N) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := n) hN
  have hune : u ≠ 1 := frattini_order_three_ne_one hp a ha
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change (binaryMulAutLinearEquiv V (MulAut.congr e (f a))) ^ 3 = 1
    rw [← map_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, map_one]
  have hαne : α ≠ 1 := by
    intro h
    apply hune
    have hA : A = 1 := (binaryMulAutLinearEquiv V).injective
      (h.trans (map_one (binaryMulAutLinearEquiv V)).symm)
    exact (MulAut.congr e).injective (hA.trans (map_one (MulAut.congr e)).symm)
  have hdim : Module.finrank (ZMod 2) V = Group.rank N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨hr, hΦ⟩ := card_frattini_of_two_pow_card (n := n) hN
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let M := ternaryMoving α
  let m := Module.finrank (ZMod 2) M
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hfcpow] at hprod
  change Nat.card {x : N // a x = x} = s * 2 ^ d at hprod
  have hsplit := (ternaryFixed_finrank_add_moving α hα).trans hdim
  change d + m = Group.rank N at hsplit
  obtain ⟨k, hk, hk', hm⟩ := moving_finrank_eq_two_mul_of_rank_le_eleven α hα hαne (hdim.trans_le (hr.trans hn))
  change m = 2 * k at hm
  let J := (frattiniSubgroupAut N a).toMonoidHom.eqLocus (MonoidHom.id (frattini N))
  have hs' : Nat.card {x : frattini N // frattiniSubgroupAut N a x = x} = s := by
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    exact ⟨congrArg Subtype.val, fun he => Subtype.ext he⟩
  have hsdvd : s ∣ 2 ^ (n - Group.rank N) := by
    have h := Subgroup.card_subgroup_dvd_card J
    change Nat.card {x : frattini N // frattiniSubgroupAut N a x = x} ∣ Nat.card (frattini N) at h
    rwa [hs', hΦ] at h
  obtain ⟨j, hj, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hsdvd
  let q := Nat.card (Set.range (automorphismDisplacement (frattiniSubgroupAut N a)))
  have hq : q * s = 2 ^ (n - Group.rank N) := by
    have h := card_automorphismDisplacement_range_mul_fixed (frattiniSubgroupAut N a)
    rw [hs', hΦ] at h
    exact h
  have hq' : q = 2 ^ (n - Group.rank N) / 2 ^ j := by
    rw [← hq, hs, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hK : Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤ s ^ d * q ^ k := by
    obtain ⟨g, w, hg, hgen⟩ := exists_binary_ternary_frattini_lang_generators_of_moving_finrank hp a ha e hm
    have hc := card_frattini_kernel_centralizer_le_of_fixed_and_lang_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin] at hc
    exact hc
  have hInv :
      Nat.card {b : MulAut Q // b ^ 2 = 1 ∧ b * u = u⁻¹ * b} = Nat.card (BinaryInverters α) := by
    rw [← card_binary_mulAut_inverters_eq A]
    apply Nat.card_congr ((MulAut.congr e).toEquiv.subtypeEquiv ?_)
    intro b
    change (b ^ 2 = 1 ∧ b * u = u⁻¹ * b) ↔
      (MulAut.congr e b ^ 2 = 1 ∧ MulAut.congr e b * MulAut.congr e u =
        (MulAut.congr e u)⁻¹ * MulAut.congr e b)
    simp only [← map_pow, ← map_one (MulAut.congr e), ← map_inv, ← map_mul,
      (MulAut.congr e).injective.eq_iff]
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  let ρ := ternaryMovingRotation α hα
  have hM := card_moving_inverters_le1024 ρ (ternaryMovingRotation_cube α hα)
    (ternaryMovingRotation_free α hα) k hk hk' hm
  have hB := (card_binary_inverters_le_involutionSum_mul_moving α hα).trans
    (Nat.mul_le_mul_left _ hM)
  change Nat.card (BinaryInverters α) ≤ binaryInvolutionSum d * movingInverterCap1024 k at hB
  have hF' : 2 ^ j * 2 ^ d ≤ F := by rwa [hprod, hs] at hF
  have hdim' : d + 2 * k = Group.rank N := by omega
  have hbound := hnum (Group.rank N) d j k hr hk hk' hdim' hj hF'
  refine (Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul hB hK))).trans ?_
  rw [hprod, hs, hq']
  exact hbound

private theorem card_order1024_joint_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 1024)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ 64) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} * Nat.card {x : N // a x = x} ≤ order1024JointInverterCap (Group.rank N) := by
  refine card_binary_joint_inverters_le (n := 10) hN (by decide) 64 order1024JointInverterCap ?_ a ha hF
  intro r d j k hr hk hk' hdim hj hf
  exact joint_lang_inverter_arithmetic1024 ⟨r, by omega⟩ ⟨d, by omega⟩
    ⟨j, by omega⟩ ⟨k, by omega⟩ hk hdim hj hf

private def order1024RotationCap (r : ℕ) : ℕ :=
  (3 ^ (r / 2 + (r / 2).factorial.factorization 3) - 1) / 2

private def order1024DihedralWeight (r : ℕ) : ℕ :=
  order1024RotationCap r * order1024JointInverterCap r / 3

private theorem gWith_order6144_dihedral_fixed_kernel_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 1024) :
    gWith (HasAtMostFixedDihedralRotation N 64) 6144 ≤ order1024DihedralWeight (Group.rank N) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 10 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hP : (Nat.card P - 1) / 2 ≤ order1024RotationCap (Group.rank N) := by
    have hcard := Nat.le_of_dvd (by positivity) hdiv
    unfold order1024RotationCap
    omega
  have h := three_mul_gWith_atMostFixed_dihedral_rotation_le N hN' (by decide : 64 < 2 ^ 10) P hP
    (card_order1024_joint_inverters_le hN)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  rw [hN, show 1024 * 6 = 6144 by decide] at h
  simpa only [Nat.mul_comm _ 3] using h

private theorem order1024_rank_6_dihedral_kernel_classes_le :
    gWith (fun N => Group.rank N = 6) 1024 ≤ 13133066850566543 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun N => Group.rank N = 6 ∧ frattini N ≤ Subgroup.center N,
      fun N => Group.rank N = 6 ∧ ¬ frattini N ≤ Subgroup.center N]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024) (P := fun N => Group.rank N = 6) (by
    intro N _ hr
    by_cases hΦ : frattini N ≤ Subgroup.center N
    · exact ⟨0, hr, hΦ⟩
    · exact ⟨1, hr, hΦ⟩)
  rw [Fin.sum_univ_two] at h
  have hc : gWith (F 0) 1024 ≤ 2441927931756943 :=
    (central_frattini_rank_classes_le 10 6 (by decide)).trans_eq (by decide +kernel)
  have hn : gWith (F 1) 1024 ≤ 10691138918809600 := order1024_rank_six_noncentral_frattini_le
  exact h.trans ((Nat.add_le_add hc hn).trans_eq (by decide))

private theorem order1024_rank_8_dihedral_kernel_classes_le :
    gWith (fun N => Group.rank N = 8) 1024 ≤ 1127004541208977 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun N => Group.rank N = 8 ∧ frattini N ≤ Subgroup.center N,
      fun N => Group.rank N = 8 ∧ ¬ frattini N ≤ Subgroup.center N]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024) (P := fun N => Group.rank N = 8) (by
    intro N _ hr
    by_cases hΦ : frattini N ≤ Subgroup.center N
    · exact ⟨0, hr, hΦ⟩
    · exact ⟨1, hr, hΦ⟩)
  rw [Fin.sum_univ_two] at h
  have hc : gWith (F 0) 1024 ≤ 1104634366353 :=
    (central_frattini_rank_classes_le 10 8 (by decide)).trans_eq (by decide +kernel)
  have hn : gWith (F 1) 1024 ≤ 1125899906842624 := order1024_rank_eight_noncentral_frattini_classes_le
  exact h.trans ((Nat.add_le_add hc hn).trans_eq (by decide))

theorem gWith_order6144_dihedral_le (c4 c5 : ℕ)
    (h4 : gWith (fun P => Group.rank P = 4) 1024 ≤ c4)
    (h5 : gWith (fun P => Group.rank P = 5) 1024 ≤ c5) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧
      HasAtMostFixedDihedralRotation N 64 E) 6144 ≤ 46988297454832991515303936 + 1048576 * c4 + 11534336 * c5 := by
  let P (N E : FiniteGrp.{0}) := HasAtMostFixedDihedralRotation N 64 E
  let Q (r : Fin 11) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧ Group.rank N = r.val ∧ P N E
  let caps : Fin 11 → ℕ := ![0, 0, 113975547133952, 22467180083806208, c4,
    c5, 13133066850566543, 9035305195293553, 1127004541208977, 140737488355328, 1]
  have hQ (r : Fin 11) : gWith (Q r) 6144 ≤
      gWith (fun N => Group.rank N = r.val) 1024 * order1024DihedralWeight r.val := by
    apply gWith_by_restricted_kernel_le _ P 1024 6144 (order1024DihedralWeight r.val)
    · exact fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h
    · intro N hN hr
      rw [← hr]
      exact gWith_order6144_dihedral_fixed_kernel_le N hN
  have hK (r : Fin 11) :
      gWith (fun N => Group.rank N = r.val) 1024 ≤ caps r ∨ order1024DihedralWeight r.val = 0 := by
    fin_cases r
    · exact Or.inr (by decide +kernel)
    · exact Or.inr (by decide +kernel)
    · exact Or.inl order1024_rank_two_classes_le
    · exact Or.inl order1024_rank_three_le
    · exact Or.inl h4
    · exact Or.inl h5
    · exact Or.inl order1024_rank_6_dihedral_kernel_classes_le
    · exact Or.inl order1024_rank_seven_classes_le
    · exact Or.inl order1024_rank_8_dihedral_kernel_classes_le
    · left
      change gWith (fun N => Group.rank N = 9) 1024 ≤ 140737488355328
      exact (rank_two_group_classes_le 9 1).trans_eq (by decide +kernel)
    · left
      change gWith (fun N => Group.rank N = 10) 1024 ≤ 1
      exact (rank_two_group_classes_le 10 0).trans_eq (by decide +kernel)
  calc
    _ ≤ ∑ r, gWith (Q r) 6144 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hP⟩
      have hr := (card_frattini_of_two_pow_card (n := 10) hN).1
      exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, hP⟩
    _ ≤ ∑ r, caps r * order1024DihedralWeight r.val := Finset.sum_le_sum fun r _ => by
      refine (hQ r).trans ?_
      rcases hK r with h | h
      · exact Nat.mul_le_mul_right _ h
      · rw [h, mul_zero, mul_zero]
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change 0 * order1024DihedralWeight 0 + (0 * order1024DihedralWeight 1 +
        (113975547133952 * order1024DihedralWeight 2 + (22467180083806208 * order1024DihedralWeight 3 +
        (c4 * order1024DihedralWeight 4 + (c5 * order1024DihedralWeight 5 +
        (13133066850566543 * order1024DihedralWeight 6 + (9035305195293553 * order1024DihedralWeight 7 +
        (1127004541208977 * order1024DihedralWeight 8 + (140737488355328 * order1024DihedralWeight 9 +
        1 * order1024DihedralWeight 10))))))))) = _
      have hw0 : order1024DihedralWeight 0 = 0 := by decide +kernel
      have hw1 : order1024DihedralWeight 1 = 0 := by decide +kernel
      have hw2 : order1024DihedralWeight 2 = 256 := by decide +kernel
      have hw3 : order1024DihedralWeight 3 = 8192 := by decide +kernel
      have hw4 : order1024DihedralWeight 4 = 1048576 := by decide +kernel
      have hw5 : order1024DihedralWeight 5 = 11534336 := by decide +kernel
      have hw6 : order1024DihedralWeight 6 = 828375040 := by decide +kernel
      have hw7 : order1024DihedralWeight 7 = 2285895680 := by decide +kernel
      have hw8 : order1024DihedralWeight 8 = 11554791424 := by decide +kernel
      have hw9 : order1024DihedralWeight 9 = 17287086080 := by decide +kernel
      have hw10 : order1024DihedralWeight 10 = 86899671040 := by decide +kernel
      rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10]
      ring

theorem gWith_order6144_dihedral_le_of_order1024 (h1024 : g 1024 ≤ 2 ^ 61) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧
      HasAtMostFixedDihedralRotation N 64 E) 6144 ≤ 76002517125584091708252160 := by
  have hr (r : ℕ) : gWith (fun P => Group.rank P = r) 1024 ≤ 2 ^ 61 := by
    have h : gWith (fun P => Group.rank P = r) 1024 ≤ g 1024 :=
      Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 1024)
    exact h.trans h1024
  exact (gWith_order6144_dihedral_le _ _ (hr 4) (hr 5)).trans_eq (by decide +kernel)

end Erdos1160
