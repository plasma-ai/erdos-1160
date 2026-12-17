module

public import Erdos1160.BinaryInvolutionSum
public import Erdos1160.OrderTwoFiftySixHighRank
public import Erdos1160.RestrictedKernelCount
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Erdos1160.FrattiniInvolutionLift
import Erdos1160.Order1280And1792NormalSylow
import all Erdos1160.PrimeDihedralExtensionCount

/-!
# Dihedral extensions of order 3584 with rank-eight kernel

The reflection acts as an involution on the Frattini quotient.
At rank eight the resulting involution count controls the reflection
choices for the single kernel class.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

private theorem gWith_dihedralPrime_fixed_kernel_le_frattini_involutions
    (N : Type) [Group N] [Finite N] {p a : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ a)
    (R : Sylow p (MulAut N)) :
    gWith (fun E => Nonempty (GroupExtension N E (DihedralGroup p)))
      (Nat.card N * (2 * p)) ≤
      Nat.card R * (binaryInvolutionSum (Group.rank N) *
        2 ^ (Group.rank N * (a - Group.rank N))) * Nat.card N := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let P (E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (DihedralGroup p))
  let X := classesWith P (Nat.card N * (2 * p))
  let A := {s : MulAut N // (frattiniQuotientMulAut N s) ^ 2 = 1}
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension N E (DihedralGroup p))
      (d : S.DihedralPrimeLifts), S.conjAct d.rotation ∈ R.toSubgroup ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, ⟨S⟩⟩, hE⟩ := x.property
    obtain ⟨T, d, hd⟩ := exists_prime_dihedral_lifts_in_sylow hp2 hN S R
    exact ⟨E, T, d, hd, hE⟩
  choose E S d hd using hrep
  have hreflection (x : X) :
      (frattiniQuotientMulAut N ((S x).conjAct (d x).reflection)) ^ 2 = 1 := by
    apply frattiniQuotientMulAut_extension_lift_sq_eq_one hP (S x)
    rw [(d x).rightHom_reflection, sq, DihedralGroup.sr_mul_self]
  let encode (x : X) : (R × A) × N :=
    ((⟨(S x).conjAct (d x).rotation, (hd x).1⟩,
      ⟨(S x).conjAct (d x).reflection, hreflection x⟩), (d x).square)
  have hinj : Function.Injective encode := by
    intro x y hxy
    have h := (d x).mulEquiv_of_same_data (d y)
      (congrArg (fun v : (R × A) × N => v.1.1.val) hxy)
      (congrArg (fun v : (R × A) × N => v.1.2.val) hxy)
      (congrArg Prod.snd hxy)
    apply Subtype.ext
    exact (hd x).2.symm.trans (((cls_eq_iff _ _).2 h).trans (hd y).2)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ((R × A) × N) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card R * Nat.card A * Nat.card N := by rw [Nat.card_prod, Nat.card_prod]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (card_mulAut_frattini_involutive_le_involutionSum N hP hN))

private theorem binaryInvolutionSum_eight : binaryInvolutionSum 8 = 6619979776 := by
  decide +kernel

/-- Count the order-3584 classes with a dihedral quotient and a rank-eight
binary kernel of order 256. -/
theorem gWith_order3584_dihedral_rank_eight_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 8 ∧
      Nonempty (GroupExtension N E (DihedralGroup 7))) 3584 ≤ 83041026310144 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (DihedralGroup 7))
  let R (N : FiniteGrp.{0}) := Group.rank N = 8
  have hcover : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ R N ∧ P N E) 3584 ≤
      gWith R 256 * 83041026310144 := by
    apply gWith_by_restricted_kernel_le
    · rintro N N' E e ⟨S⟩
      exact ⟨changeKernel e S⟩
    · intro N hN hr
      change Group.rank N = 8 at hr
      let T : Sylow 7 (MulAut N) := default
      have h := gWith_dihedralPrime_fixed_kernel_le_frattini_involutions N
        (p := 7) (a := 8) (by decide) hN T
      have hcount : gWith (P N) 3584 ≤ Nat.card T * 6619979776 * 256 := by
        simpa only [hN, hr, binaryInvolutionSum_eight, Nat.sub_self, Nat.mul_zero, pow_zero,
          Nat.mul_one] using h
      have hT := card_sylow_seven_mulAut_le_forty_nine (a := 8) hN (by decide) T
      exact hcount.trans ((Nat.mul_le_mul_right 256 (Nat.mul_le_mul_right 6619979776 hT)).trans_eq
        (by decide +kernel))
  exact (hcover.trans (Nat.mul_le_mul_right _ g_two_fifty_six_rank_eight_le_one)).trans_eq
    (Nat.one_mul _)

end Erdos1160

/--
info: 'Erdos1160.gWith_order3584_dihedral_rank_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3584_dihedral_rank_eight_le
