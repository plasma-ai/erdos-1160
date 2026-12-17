module

public import Erdos1160.DihedralTwoFixedRotationCount
public import Erdos1160.FrattiniImageSylowThree
public import Erdos1160.OrderNinetySixNormalThree
public import Erdos1160.OrderThirtyTwoFrattiniInverters
public import Erdos1160.RestrictedKernelCount

/-!
# The dihedral-quotient family at order 192

The per-kernel count uses the Frattini action of the rotation and the
centralizer of that rotation in the Frattini automorphism kernel.
-/

@[expose] public section

open GroupExtension

namespace Erdos1160

private theorem gWith_two_fixed_order_thirty_two_kernel_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 32) :
    gWith (HasTwoFixedDihedralRotation N) 192 ≤ 240 ∧
      (Group.rank N ≤ 3 → gWith (HasTwoFixedDihedralRotation N) 192 ≤ 48) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 5 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hcard : Nat.card P ≤ 3 ^ (Group.rank N / 2 + (Group.rank N / 2).factorial.factorization 3) :=
    Nat.le_of_dvd (by positivity) hdiv
  have hr := (card_frattini_of_order_thirty_two hN).1
  have hvaluation : (Group.rank N / 2).factorial.factorization 3 = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt (by omega)
  rw [hvaluation, add_zero] at hcard
  have hfour : (Nat.card P - 1) / 2 ≤ 4 := by
    have hpow : 3 ^ (Group.rank N / 2) ≤ 9 := by
      exact Nat.pow_le_pow_right (by decide : 0 < 3) (show Group.rank N / 2 ≤ 2 by omega)
    omega
  have hone (hsmall : Group.rank N ≤ 3) : (Nat.card P - 1) / 2 ≤ 1 := by
    have hpow : 3 ^ (Group.rank N / 2) ≤ 3 := by
      exact Nat.pow_le_pow_right (by decide : 0 < 3) (show Group.rank N / 2 ≤ 1 by omega)
    omega
  have hlarge := gWith_two_fixed_dihedral_rotation_le N hN' (by decide) P hfour
    (fun a ha hF => (card_order_thirty_two_inverters_le hN a ha hF).1)
  have hsmall (h : Group.rank N ≤ 3) :=
    gWith_two_fixed_dihedral_rotation_le N hN' (by decide) P (hone h)
      (fun a ha hF => (card_order_thirty_two_inverters_le hN a ha hF).2 h)
  simp only [hN] at hlarge hsmall
  exact ⟨hlarge, hsmall⟩

private theorem hasTwoFixedDihedralRotation_change_kernel
    (N N' E : FiniteGrp.{0}) (e : N' ≃* N) (h : HasTwoFixedDihedralRotation N E) :
    HasTwoFixedDihedralRotation N' E := by
  obtain ⟨S, d, hd⟩ := h
  refine ⟨changeKernel e S, DihedralLifts.withKernel d e, ?_⟩
  change Nat.card {x : N' // (changeKernel e S).conjAct d.rotation x = x} = 2
  rw [changeKernel_conjAct, ← hd]
  apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro x
  change e.symm (S.conjAct d.rotation (e x)) = x ↔ S.conjAct d.rotation (e x) = e x
  exact MulEquiv.symm_apply_eq e

/-- The order-32 kernels contribute at most 6240 order-192 classes to
the dihedral family with two fixed points of the rotation. -/
theorem gWith_order_one_hundred_ninety_two_dihedral_le :
    gWith (fun E => ∃ N : FiniteGrp.{0},
      Nat.card N = 32 ∧ HasTwoFixedDihedralRotation N E) 192 ≤ 6240 := by
  let low (N : FiniteGrp.{0}) := Group.rank N ≤ 3
  let high (N : FiniteGrp.{0}) := 4 ≤ Group.rank N
  let H (N E : FiniteGrp.{0}) := HasTwoFixedDihedralRotation N E
  let branch (R : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ R N ∧ H N E
  have hlow : gWith (branch low) 192 ≤ 95 * 48 := by
    apply (gWith_by_restricted_kernel_le low H 32 192 48
      hasTwoFixedDihedralRotation_change_kernel
      (fun N hN hR => (gWith_two_fixed_order_thirty_two_kernel_le N hN).2 hR)).trans
    apply Nat.mul_le_mul_right
    apply le_trans _ g_thirty_two_le_ninety_five
    apply Set.ncard_le_ncard _ (classes_finite 32)
    rintro _ ⟨N, ⟨hN, _⟩, rfl⟩
    exact ⟨N, hN, rfl⟩
  have hhigh : gWith (branch high) 192 ≤ 7 * 240 := by
    exact (gWith_by_restricted_kernel_le high H 32 192 240
      hasTwoFixedDihedralRotation_change_kernel
      (fun N hN _ => (gWith_two_fixed_order_thirty_two_kernel_le N hN).1)).trans
      (Nat.mul_le_mul_right _ g_thirty_two_rank_ge_four_le_seven)
  let X := classesWith (branch low) 192
  let Y := classesWith (branch high) 192
  have hcover : classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ H N E) 192 ⊆ X ∪ Y := by
    rintro _ ⟨E, ⟨hE, N, hN, h⟩, rfl⟩
    by_cases hl : Group.rank N ≤ 3
    · exact Or.inl ⟨E, ⟨hE, N, hN, hl, h⟩, rfl⟩
    · exact Or.inr ⟨E, ⟨hE, N, hN, by omega, h⟩, rfl⟩
  calc
    _ ≤ (X ∪ Y).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite (branch low) 192).union (classesWith_finite (branch high) 192))
    _ ≤ X.ncard + Y.ncard := Set.ncard_union_le _ _
    _ ≤ 6240 := Nat.add_le_add hlow hhigh

end Erdos1160

/--
info: 'Erdos1160.gWith_order_one_hundred_ninety_two_dihedral_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order_one_hundred_ninety_two_dihedral_le
