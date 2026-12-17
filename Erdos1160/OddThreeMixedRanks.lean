module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Rank

import Erdos1160.BinaryInvolutionSum
import all Erdos1160.BinaryTernaryTwelveInverters
import all Erdos1160.DihedralBoundedFixedRotationCount
import Erdos1160.FourSylowThree
import Erdos1160.FrattiniInvolutionLift
import Erdos1160.FrattiniImageSylowThree
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order1536MixedSylowCases
import all Erdos1160.Order24576MixedSylowCount
import all Erdos1160.PrimeBinaryCover
import Erdos1160.Order3072MixedSylow
import all Erdos1160.Order6144DihedralLangCount
public import Erdos1160.MarkedReflectionProfile
public import Erdos1160.MarkedDihedralExtension
public import Erdos1160.OddThreeNormalRanks
import all Erdos1160.BinaryRankStep
import Erdos1160.RestrictedKernelCount

/-! # Groups of odd part three with two nonnormal Sylow subgroups -/

@[expose] public section

open Equiv CategoryTheory Finset GroupExtension

namespace Erdos1160.BinaryParents

private theorem mixed_cases {n : ℕ} (hn : 4 ≤ n) (G : FiniteGrp.{0})
    (hG : Nat.card G = 3 * 2 ^ (n + 1)) (h2 : ¬ HasNormalSylowTwo G) (h3 : ¬ HasNormalThree G) :
    ExtensionOfKernelOrder (2 ^ (n - 2)) (Perm (Fin 4)) G ∨
      ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ n ∧
        HasAtMostFixedDihedralRotation N (2 ^ (n - 4)) G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨K, hk, S, d, hprod⟩ := odd_part_three_nonnormal_two_rotation_fixed G (n + 1) hG h2
  let c := Nat.card {x : K // S.conjAct d.rotation x = x}
  change Nat.card (Sylow 3 G) * c = 2 ^ n at hprod
  have hn1 : Nat.card (Sylow 3 G) ≠ 1 := by
    intro he
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp he.le
    let T : Sylow 3 G := default
    have hT := (sylow_card_index_of_card_eq_two_pow_mul_prime T (by decide)
      (hG.trans (mul_comm _ _))).1
    exact h3 ⟨T, T.normal_of_subsingleton, hT⟩
  have hcount : Nat.card (Sylow 3 G) = 4 ∨ 16 ≤ Nat.card (Sylow 3 G) := by
    obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show Nat.card (Sylow 3 G) ∣ 2 ^ n from ⟨c, hprod.symm⟩)
    have hc := card_sylow_modEq_one 3 G
    rw [hl] at hn1 hc ⊢
    by_cases h : 4 ≤ l
    · exact Or.inr (Nat.pow_le_pow_right Nat.two_pos h)
    interval_cases l <;> first | decide | exact (hn1 rfl).elim | exact (by revert hc; decide)
  rcases hcount with h4 | h16
  · rcases odd_part_three_of_four_sylows hG h4 with ⟨N, hN, hNc⟩ | ⟨f, hf, hker⟩
    · have hp : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by
        rw [hNc, hG, Nat.factorization_mul (by decide) (by positivity),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          show Nat.factorization 3 2 = 0 by decide +kernel, zero_add]
      exact (h2 ⟨Sylow.ofCard N hp, hN⟩).elim
    have hk' : Nat.card f.ker = 2 ^ (n - 2) := by
      have he : 2 ^ (n + 1) = 2 ^ (n - 2) * 8 := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show n - 2 + 3 = n + 1 by omega]
      rw [he] at hker
      omega
    exact Or.inl (hk' ▸ extensionOfKernelOrder_of_quotient f.ker
      (QuotientGroup.quotientKerEquivOfSurjective f hf))
  · have hc : c ≤ 2 ^ (n - 4) := by
      have hmul := Nat.mul_le_mul_right c h16
      rw [hprod, show 2 ^ n = 2 ^ (n - 4) * 16 by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.sub_add_cancel hn]] at hmul
      omega
    exact Or.inr ⟨K, hk, S, d, hc⟩

private def symmetricWeight (k r : ℕ) : ℕ :=
  binaryInvolutionSum r * 2 ^ (r * (k - r)) *
    3 ^ (r / 2 + (r / 2).factorial.factorization 3) * (2 ^ k) ^ 2

private theorem symmetric_sum_le {n B C : ℕ} (hn : 4 ≤ n) (hB : g (2 ^ (n - 2)) ≤ B)
    (hC : ∀ r : Fin (n - 2 + 1), symmetricWeight (n - 2) r.val ≤ C) :
    gWith (ExtensionOfKernelOrder (2 ^ (n - 2)) (Perm (Fin 4))) (3 * 2 ^ (n + 1)) ≤ B * C := by
  let k := n - 2
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (Perm (Fin 4)))
  apply le_trans _ (Nat.mul_le_mul_right C hB)
  apply gWith_by_kernel_le P (2 ^ k) _ C (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩)
  intro N hN
  have hp : IsPGroup 2 N := IsPGroup.of_card hN
  have ha := card_mulAut_frattini_involutive_le_involutionSum N hp hN
  have hmod : 4 ^ k % 3 = 1 := by
    rw [Nat.pow_mod, show 4 % 3 = 1 by decide, one_pow, show 1 % 3 = 1 by decide]
  have h := gWith_symmetric_four_binary_fixed_kernel_le hp
    (hN ▸ (pow_dvd_pow_of_dvd (by decide : 2 ∣ 4) k)) hmod ha
  have hz : Nat.card (Subgroup.center N) ≤ 2 ^ k :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hN
  have he : 24 * Nat.card N = 3 * 2 ^ (n + 1) := by
    rw [hN, show n + 1 = k + 3 by unfold k; omega, pow_add]
    ring
  rw [he] at h
  exact (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 2))).trans
    (hC ⟨Group.rank N, Nat.lt_succ_of_le (rank_le_of_card_two_pow N hN)⟩)

private def joint (n d k j : ℕ) : ℕ :=
  binaryFixedSum d * Higman.gaussProduct (2 * k) k *
    ((2 ^ j) ^ d * (2 ^ (n - (d + 2 * k)) / 2 ^ j) ^ k) * 2 ^ j

private def jointAt (n r k : ℕ) : ℕ :=
    let d := r - 2 * k
    if d ≤ n - 4 then
      (range (min (n - r) (n - 4 - d) + 1)).sup (joint n d k)
    else 0

private def jointBound (n r : ℕ) : ℕ :=
  (Finset.Icc 1 (r / 2)).sup (jointAt n r)

private theorem joint_le {n : ℕ} {N : Type} [Group N] [Finite N] (hN : Nat.card N = 2 ^ n)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ 2 ^ (n - 4)) :
    Nat.card (MarkedReflection a) ≤ jointBound n (Group.rank N) := by
  obtain ⟨d, j, k, he, hj, hk, hfix, h⟩ := marked_reflection_profile hN a ha
  rw [hfix, ← pow_add] at hF
  have hsum := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hF
  apply h.trans
  rw [← he]
  unfold jointBound
  have hmem : k ∈ Finset.Icc 1 ((d + 2 * k) / 2) := Finset.mem_Icc.mpr ⟨hk, by omega⟩
  apply le_trans _ (Finset.le_sup (f := jointAt n (d + 2 * k)) hmem)
  simp only [jointAt, Nat.add_sub_cancel, ite_eq_left (show d ≤ n - 4 by omega)]
  exact Finset.le_sup (f := joint n d k) (b := j) (mem_range.mpr (by omega))

private def weight (n r : ℕ) : ℕ :=
  order1024RotationCap r * jointBound n r / 3

private theorem fixed_kernel_le {n : ℕ} (hn : 4 ≤ n) (N : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ n) :
    gWith (HasAtMostFixedDihedralRotation N (2 ^ (n - 4))) (3 * 2 ^ (n + 1)) ≤
      weight n (Group.rank N) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN) P
  have hP : (Nat.card P - 1) / 2 ≤ order1024RotationCap (Group.rank N) := by
    have hcard := Nat.le_of_dvd (by positivity) hdiv
    unfold order1024RotationCap
    omega
  have hf : 2 ^ (n - 4) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  have h := mul_gWith_dihedral_rotation_le_of_fixed_count N hN hf
    (R := (· ≤ 2 ^ (n - 4))) (fun _ h => h) P hP
    (fun a ha hfix => (three_mul_marked_reflections_le N (IsPGroup.of_card hN) a ha).trans
      (joint_le hN a ha hfix))
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  rw [hN, show 2 ^ n * 6 = 3 * 2 ^ (n + 1) by rw [pow_succ]; ring] at h
  rw [Nat.mul_comm _ 3]
  exact h

end Erdos1160.BinaryParents
