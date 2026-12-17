module

public import Erdos1160.GroupExtensionKernelCount
import Erdos1160.BinaryInvolutionSum
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniSylowThree
import all Erdos1160.FrattiniInvolutionLift
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RestrictedKernelCount
import Erdos1160.TwoThreeFourCoprimeLiftCount
import all Erdos1160.OddFifteenActionCover
import Erdos1160.OrderNinetySixNormalThree
import all Erdos1160.OrderNinetySixSymmetricFour
import all Erdos1160.OrderOneHundredNinetyTwoSymmetricFour
import Mathlib.Tactic.IntervalCases

/-!
# Symmetric quotients at order 768

A lift of the three-cycle can be chosen to have cube one. For a
fixed order-32 kernel, a Frattini involution count bounds the
possible actions of the lifted transposition.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private def symmetricKernelCost (d : ℕ) : ℕ :=
  binaryInvolutionSum d * 2 ^ (d * (5 - d)) *
    3 ^ (d / 2 + (d / 2).factorial.factorization 3) * 32 ^ 2

private theorem gWith_symmetric_four_fixed_kernel_thirty_two_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 32) :
    gWith (fun G => Nonempty (GroupExtension N G (Equiv.Perm (Fin 4)))) 768 ≤
      symmetricKernelCost (Group.rank N) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N))
    DFunLike.coe_injective
  let S : Sylow 3 (MulAut N) := default
  let T := {f : MulAut N // frattiniQuotientMulAut N f ^ 2 = 1}
  let action (i : T × S.toSubgroup) (t : Bool) : MulAut N :=
    if t then i.2.val else i.1.val
  have hN₂ : Nat.card N = 2 ^ 5 := hN
  have hP : IsPGroup 2 N := IsPGroup.of_card hN₂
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
    (m := 64) (hN ▸ (by decide : 32 ∣ 64)) (by decide) twoPermutation_sq threePermutation_cube
    two_mul_threePermutation_fourth symmetric_four_two_three_generates action hcover
  have hT := card_mulAut_frattini_involutive_le_involutionSum N hP hN₂
  have hS := Nat.le_of_dvd (by positivity)
    (card_sylow_three_mulAut_dvd_three_pow_frattini hP S)
  have hZ : Nat.card (Subgroup.center N) ≤ 32 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hN
  rw [hN, Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul hT hS) (Nat.pow_le_pow_left hZ 2))

/-- At most 860,946,432 isomorphism classes of groups of order 768 have a
symmetric quotient with kernel of order 32. -/
theorem gWith_order768_symmetric_four_le :
    gWith (ExtensionOfKernelOrder 32 (Equiv.Perm (Fin 4))) 768 ≤ 860946432 := by
  let P (N G : FiniteGrp.{0}) := Nonempty (GroupExtension N G (Equiv.Perm (Fin 4)))
  let R (b : Bool) (N : FiniteGrp.{0}) :=
    if b then 4 ≤ Group.rank N else Group.rank N ≤ 3
  let B (b : Bool) : ℕ := if b then 64290816 else 4325376
  have htransport (N N' G : FiniteGrp.{0}) (e : N' ≃* N) (h : P N G) : P N' G :=
    ⟨changeKernel e h.some⟩
  have hcount (b : Bool) :
      gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ R b N ∧ P N G) 768 ≤
        gWith (R b) 32 * B b := by
    apply gWith_by_restricted_kernel_le _ P 32 768 _ htransport
    intro N hN hr
    refine (gWith_symmetric_four_fixed_kernel_thirty_two_le N hN).trans ?_
    have hd := rank_le_of_card_two_pow N (a := 5) hN
    cases b
    · change Group.rank N ≤ 3 at hr
      change symmetricKernelCost (Group.rank N) ≤ 4325376
      generalize hd' : Group.rank N = d at hr hd ⊢
      interval_cases d <;> decide +kernel
    · change 4 ≤ Group.rank N at hr
      change symmetricKernelCost (Group.rank N) ≤ 64290816
      generalize hd' : Group.rank N = d at hr hd ⊢
      interval_cases d <;> decide +kernel
  have hlow : gWith (R false) 32 ≤ 95 := by
    refine (Set.ncard_le_ncard (Set.image_mono ?_) (classes_finite 32)).trans
      g_thirty_two_le_ninety_five
    intro N hN
    exact hN.1
  have hhigh : gWith (R true) 32 ≤ 7 := g_thirty_two_rank_ge_four_le_seven
  have h := Higman.gWith_le_sum_of_order_cover
    (fun b : Bool => fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ R b N ∧ P N G)
    (P := ExtensionOfKernelOrder 32 (Equiv.Perm (Fin 4))) (n := 768) (by
      rintro G _ ⟨N, hN, hP⟩
      by_cases hr : 4 ≤ Group.rank N
      · exact ⟨true, N, hN, hr, hP⟩
      · exact ⟨false, N, hN, by change Group.rank N ≤ 3; omega, hP⟩)
  rw [Fintype.univ_bool, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  exact h.trans ((Nat.add_le_add
    ((hcount true).trans (Nat.mul_le_mul_right _ hhigh))
    ((hcount false).trans (Nat.mul_le_mul_right _ hlow))).trans_eq (by decide))

end Erdos1160

/-- info: 'Erdos1160.gWith_order768_symmetric_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order768_symmetric_four_le
