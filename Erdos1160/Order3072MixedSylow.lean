module

public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.Order1536MixedSylowCases
public import Erdos1160.Order3072NormalSylow

import Erdos1160.BinaryInvolutionSum
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniSylowThree
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.TwoThreeFourCoprimeLiftCount
import all Erdos1160.FrattiniInvolutionLift
import all Erdos1160.OddFifteenActionCover
import all Erdos1160.OrderNinetySixSymmetricFour
import all Erdos1160.OrderOneHundredNinetyTwoSymmetricFour
import all Erdos1160.SymmetricFourCentralExtension

/-!
# Mixed Sylow families at order 3072

The number of Sylow three-subgroups separates the symmetric quotient
from three dihedral quotient families. The symmetric quotient count
uses the binary involutions in the Frattini quotient of the kernel.
-/

@[expose] public section

open CategoryTheory Equiv Finset

namespace Erdos1160

/-- An order-512 dihedral kernel with the stated rotation fixed count. -/
def HasDihedralKernel512RotationFixed (c : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ K : FiniteGrp.{0}, Nat.card K = 512 ∧
    ∃ S : GroupExtension K G (DihedralGroup 3), ∃ d : S.DihedralLifts,
      Nat.card {x : K // S.conjAct d.rotation x = x} = c

/-- Both nonnormal Sylow subgroups force an order-128 symmetric kernel
or one of the three rotation fixed counts over the order-512 core. -/
theorem order3072_mixed_sylow_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 3072)
    (h2 : ¬ HasNormalSylowTwo G) (h3 : ¬ HasNormalThree G) :
    ExtensionOfKernelOrder 128 (Perm (Fin 4)) G ∨
      HasDihedralKernel512RotationFixed 2 G ∨
      HasDihedralKernel512RotationFixed 8 G ∨
      HasDihedralKernel512RotationFixed 32 G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hG' : Nat.card G = 3 * 2 ^ 10 := hG
  obtain ⟨K, hK, S, d, hprod⟩ := odd_part_three_nonnormal_two_rotation_fixed G 10 hG' h2
  change Nat.card K = 512 at hK
  change Nat.card (Sylow 3 G) * Nat.card {x : K // S.conjAct d.rotation x = x} = 512 at hprod
  have hdiv : Nat.card (Sylow 3 G) ∣ 2 ^ 9 := ⟨_, hprod.symm⟩
  obtain ⟨j, hj, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hmod := card_sylow_modEq_one (p := 3) (G := G)
  change Nat.card (Sylow 3 G) % 3 = 1 at hmod
  have hn : j ≠ 0 := by
    intro hj0
    rw [hj0, pow_zero] at hcard
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hcard.le
    let T : Sylow 3 G := default
    have hT := (sylow_card_index_of_card_eq_two_pow_mul_prime T (by decide)
      (hG'.trans (mul_comm _ _))).1
    exact h3 ⟨T, T.normal_of_subsingleton, hT⟩
  have hcases : Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 16 ∨
      Nat.card (Sylow 3 G) = 64 ∨ Nat.card (Sylow 3 G) = 256 := by
    rw [hcard] at hmod ⊢
    interval_cases j
    · exact (hn rfl).elim
    · norm_num at hmod
    · decide
    · norm_num at hmod
    · decide
    · norm_num at hmod
    · decide
    · norm_num at hmod
    · decide
    · norm_num at hmod
  rcases hcases with hc | hc | hc | hc
  · rcases odd_part_three_of_four_sylows hG' hc with ⟨N, hN, hNcard⟩ | ⟨f, hf, hker⟩
    · have hpow : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by
        rw [hNcard, hG]
        decide +kernel
      exact (h2 ⟨Sylow.ofCard N hpow, hN⟩).elim
    have hfker : Nat.card f.ker = 128 := by omega
    exact Or.inl (hfker ▸ extensionOfKernelOrder_of_quotient f.ker
      (QuotientGroup.quotientKerEquivOfSurjective f hf))
  · exact Or.inr (Or.inr (Or.inr ⟨K, hK, S, d, by rw [hc] at hprod; omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨K, hK, S, d, by rw [hc] at hprod; omega⟩))
  · exact Or.inr (Or.inl ⟨K, hK, S, d, by rw [hc] at hprod; omega⟩)

/-- Count extensions of a symmetric four quotient over a binary kernel by its
Frattini involutions, Sylow three automorphisms, and two central relator values. -/
theorem gWith_symmetric_four_binary_fixed_kernel_le {N : Type} [Group N] [Finite N]
    (hP : IsPGroup 2 N) {m : ℕ} (hm : Nat.card N ∣ m) (hmod : m % 3 = 1) {A : ℕ}
    (hA : Nat.card {f : MulAut N // frattiniQuotientMulAut N f ^ 2 = 1} ≤ A) :
    gWith (fun G => Nonempty (GroupExtension N G (Perm (Fin 4)))) (24 * Nat.card N) ≤
      A * 3 ^ (Group.rank N / 2 + (Group.rank N / 2).factorial.factorization 3) *
        Nat.card (Subgroup.center N) ^ 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N))
    DFunLike.coe_injective
  let S : Sylow 3 (MulAut N) := default
  let T := {f : MulAut N // frattiniQuotientMulAut N f ^ 2 = 1}
  let action (i : T × S.toSubgroup) (t : Bool) : MulAut N :=
    if t then i.2.val else i.1.val
  have hcover (d : TwoThreeFourLiftData N) (hd : d.InnerAdmissible) :
      ∃ i, ∃ e : MulAut N, ∀ t n, e (d.action t n) = action i t (e n) := by
    obtain ⟨e, he⟩ := exists_conj_mem_sylow_of_pow_eq_one S hd.action_cube
    have hsq : frattiniQuotientMulAut N (MulAut.conj e (d.action false)) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, hd.square_inner]
      simp only [MulAut.conj_apply, map_mul, map_inv,
        frattiniQuotientMulAut_conj_eq_one hP, mul_one, mul_inv_cancel]
    refine ⟨(⟨_, hsq⟩, ⟨_, he⟩), e, fun t n => ?_⟩
    cases t <;> exact action_intertwines_of_conj rfl n
  have h := gWith_two_three_four_of_coprime_lift_power_le
    hm hmod twoPermutation_sq threePermutation_cube
    two_mul_threePermutation_fourth symmetric_four_two_three_generates action hcover
  have hS := Nat.le_of_dvd (by positivity)
    (card_sylow_three_mulAut_dvd_three_pow_frattini hP S)
  rw [Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hS))

private theorem symmetric_four_order3072_fixed_kernel_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 128) {A : ℕ}
    (hA : Nat.card {f : MulAut N // frattiniQuotientMulAut N f ^ 2 = 1} ≤ A) :
    gWith (fun G => Nonempty (GroupExtension N G (Perm (Fin 4)))) 3072 ≤
      A * 3 ^ (Group.rank N / 2 + (Group.rank N / 2).factorial.factorization 3) * 128 ^ 2 := by
  have h := gWith_symmetric_four_binary_fixed_kernel_le (IsPGroup.of_card (p := 2) (n := 7) hN)
    (m := 256) (hN ▸ (by decide : 128 ∣ 256)) (by decide) hA
  have hZ : Nat.card (Subgroup.center N) ≤ 128 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hN
  rw [hN] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hZ 2))

private theorem symmetric_four_order3072_rank_weight_le (d : ℕ) (hd : d ≤ 7) :
    binaryInvolutionSum d * 2 ^ (d * (7 - d)) *
      3 ^ (d / 2 + (d / 2).factorial.factorization 3) * 128 ^ 2 ≤ 42801800675328 := by
  interval_cases d <;> decide +kernel

/-- The symmetric quotient family with an order-128 kernel contributes
at most 7,014,701,509,078,155,264 classes at order 3072. -/
theorem gWith_order3072_symmetric_four_le :
    gWith (ExtensionOfKernelOrder 128 (Perm (Fin 4))) 3072 ≤ 7014701509078155264 := by
  have h := gWith_by_kernel_le
    (fun N E => Nonempty (GroupExtension N E (Perm (Fin 4)))) 128 3072 42801800675328
      (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩) ?_
  · exact h.trans ((Nat.mul_le_mul_right _ g_one_hundred_twenty_eight_le).trans_eq (by decide))
  · intro N hN
    have hp : IsPGroup 2 N := IsPGroup.of_card (n := 7) hN
    have hA := card_mulAut_frattini_involutive_le_involutionSum N hp (n := 7) hN
    exact (symmetric_four_order3072_fixed_kernel_le hN hA).trans
      (symmetric_four_order3072_rank_weight_le _ (rank_le_of_card_two_pow N (a := 7) hN))

/-- At order 3072 the two normal families and the symmetric quotient
have bounds. The other classes occur in the three dihedral families. -/
theorem order3072_le_normal_and_dihedral :
    g 3072 ≤ 1388 * g 1024 +
      (7014701509078155264 + (gWith (HasDihedralKernel512RotationFixed 2) 3072 +
        (gWith (HasDihedralKernel512RotationFixed 8) 3072 +
          gWith (HasDihedralKernel512RotationFixed 32) 3072))) := by
  let A := classesWith HasNormalThree 3072
  let B := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 3072
  let C := classesWith (ExtensionOfKernelOrder 128 (Perm (Fin 4))) 3072
  let D (c : ℕ) := classesWith (HasDihedralKernel512RotationFixed c) 3072
  have hf (c : ℕ) : (D c).Finite := classesWith_finite _ _
  have hA : A.Finite := classesWith_finite _ _
  have hB : B.Finite := classesWith_finite _ _
  have hC : C.Finite := classesWith_finite _ _
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 3072} ⊆
      (A ∪ B) ∪ (C ∪ (D 2 ∪ (D 8 ∪ D 32))) := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h3 : HasNormalThree G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, h3⟩, rfl⟩)
    by_cases h2 : HasNormalSylowTwo G
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h2, h3⟩, rfl⟩)
    rcases order3072_mixed_sylow_cases G hG h2 h3 with h | h | h | h
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)))
  have hab := (Set.ncard_union_le A B).trans normal_sylow_order3072_le
  have hdihedral : (D 2 ∪ (D 8 ∪ D 32)).ncard ≤ (D 2).ncard + ((D 8).ncard + (D 32).ncard) :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
  calc
    _ ≤ ((A ∪ B) ∪ (C ∪ (D 2 ∪ (D 8 ∪ D 32)))).ncard :=
      Set.ncard_le_ncard hsub ((hA.union hB).union (hC.union ((hf 2).union ((hf 8).union (hf 32)))))
    _ ≤ _ := (Set.ncard_union_le _ _).trans (Nat.add_le_add hab
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add gWith_order3072_symmetric_four_le hdihedral)))

/-- The order-3072 allowance follows from the order-1024 bound and the
combined count in the three dihedral families. -/
theorem order3072_le_two_pow67_of_group_counts
    (h1024 : g 1024 ≤ 2 ^ 56)
    (hdihedral : gWith (HasDihedralKernel512RotationFixed 2) 3072 +
      (gWith (HasDihedralKernel512RotationFixed 8) 3072 +
        gWith (HasDihedralKernel512RotationFixed 32) 3072) ≤ 40543310555954282496) :
    g 3072 ≤ 2 ^ 67 := by
  exact (order3072_le_normal_and_dihedral.trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ h1024) (Nat.add_le_add_left hdihedral _))).trans_eq
    (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order3072_le_two_pow67_of_group_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3072_le_two_pow67_of_group_counts
