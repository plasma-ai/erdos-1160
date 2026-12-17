module

public import Erdos1160.Order1792DihedralStructure

/-!
# Dihedral extensions at order 3584

When neither Sylow subgroup is normal, the quotient of order fourteen
has a lift whose rotation action on the binary kernel is nontrivial.
That action remains nontrivial on the Frattini quotient.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension

local instance order3584PrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- An inverted nontrivial rotation of order seven remains nontrivial on the Frattini quotient. -/
theorem seven_dihedral_frattini_action {N E : Type} [Group N] [Finite N]
    [Group E] [Finite E] (S : GroupExtension N E (DihedralGroup 7))
    (d : S.DihedralPrimeLifts) (hne : S.conjAct d.rotation ≠ 1) (hN : IsPGroup 2 N) :
    orderOf (frattiniQuotientMulAut N (S.conjAct d.rotation)) = 7 ∧
      MulAut.conj (frattiniQuotientMulAut N (S.conjAct d.reflection))
        (frattiniQuotientMulAut N (S.conjAct d.rotation)) =
          (frattiniQuotientMulAut N (S.conjAct d.rotation))⁻¹ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f := (frattiniQuotientMulAut N).comp S.conjAct
  have hrot : orderOf (S.conjAct d.rotation) = 7 := orderOf_eq_prime
    (by rw [← map_pow, d.rotation_power, map_one]) hne
  have hfne : f d.rotation ≠ 1 := by
    intro he
    let R := (frattiniQuotientMulAut N).ker
    let r : R := ⟨S.conjAct d.rotation, he⟩
    have hr : orderOf r = 7 := (Subgroup.orderOf_coe r).symm.trans hrot
    obtain ⟨a, ha⟩ := (isPGroup_ker_frattiniQuotientMulAut N
      hN).exists_card_eq
    have hdiv : 7 ∣ 2 ^ a := hr ▸ ha ▸ orderOf_dvd_natCard r
    exact (by decide : ¬ 7 ∣ 2) (Nat.prime_seven.dvd_of_dvd_pow hdiv)
  change orderOf (f d.rotation) = 7 ∧ MulAut.conj (f d.reflection) (f d.rotation) = (f d.rotation)⁻¹
  refine ⟨orderOf_eq_prime (by rw [← map_pow, d.rotation_power, map_one]) hfne, ?_⟩
  rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, d.conjugation, map_inv]

/-- An invertible order-seven rotation on a binary kernel needs at least six generators
when its inverse is conjugate to it. -/
theorem seven_dihedral_kernel_rank_ge_six {N E : Type} [Group N] [Finite N]
    [Group E] [Finite E] (S : GroupExtension N E (DihedralGroup 7))
    (d : S.DihedralPrimeLifts) (hne : S.conjAct d.rotation ≠ 1) (hpg : IsPGroup 2 N) :
    6 ≤ Group.rank N := by
  obtain ⟨hrot, hinv⟩ := seven_dihedral_frattini_action S d hne hpg
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c⟩ := frattini_binary_coordinates hpg
  let V := N ⧸ frattini N
  let : IsMulCommutative V := ⟨⟨fun x y => c.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  by_contra! hr
  have hdiv : Nat.card V ∣ 32 := by
    change Nat.card (N ⧸ frattini N) ∣ 2 ^ 5
    rw [card_frattini_quotient_two_pow_rank hpg]
    exact pow_dvd_pow 2 (by omega)
  exact no_seven_inversion_on_small_two_of_dvd_thirty_two hdiv hrot hinv

/-- The kernel of a mixed extension of order 3584 has order 256 and a
nontrivial Frattini rotation action inverted by the reflection action. -/
theorem order3584_dihedral_frattini_action {N E : Type} [Group N] [Finite N]
    [Group E] [Finite E] (S : GroupExtension N E (DihedralGroup 7))
    (d : S.DihedralPrimeLifts) (hne : S.conjAct d.rotation ≠ 1) (hN : Nat.card N = 256) :
    orderOf (frattiniQuotientMulAut N (S.conjAct d.rotation)) = 7 ∧
      MulAut.conj (frattiniQuotientMulAut N (S.conjAct d.reflection))
        (frattiniQuotientMulAut N (S.conjAct d.rotation)) =
          (frattiniQuotientMulAut N (S.conjAct d.rotation))⁻¹ :=
  seven_dihedral_frattini_action S d hne (IsPGroup.of_card (n := 8) hN)

/-- Inverting the rotation in a nontrivial dihedral action at order 3584
requires a kernel with generator rank at least six. -/
theorem order3584_dihedral_kernel_rank_ge_six {N E : Type} [Group N] [Finite N]
    [Group E] [Finite E] (S : GroupExtension N E (DihedralGroup 7))
    (d : S.DihedralPrimeLifts) (hne : S.conjAct d.rotation ≠ 1) (hN : Nat.card N = 256) :
    6 ≤ Group.rank N :=
  seven_dihedral_kernel_rank_ge_six S d hne (IsPGroup.of_card (n := 8) hN)

/-- When neither Sylow subgroup is normal, an order-3584 group has a
dihedral quotient with a kernel of order 256 and generator rank at least six. -/
theorem order3584_mixed_dihedral_extension (E : FiniteGrp.{0})
    (hE : Nat.card E = 3584) (h2 : ¬ HasNormalSylowTwo E) (h7 : ¬ HasNormalPrime 7 E) :
    ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ 6 ≤ Group.rank N ∧
      Nonempty (GroupExtension N E (DihedralGroup 7)) := by
  obtain ⟨N, hN, ⟨S⟩⟩ := extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
    (p := 7) (a := 9) E hE (by decide) h2
  obtain ⟨r, s, hr, hs, hp, hc⟩ := prime_dihedral_lifts (p := 7) (a := 9) (by decide)
    S.rightHom S.rightHom_surjective hE
  let d : S.DihedralPrimeLifts := ⟨r, s, hr, hs, hp, hc⟩
  have hrank := order3584_dihedral_kernel_rank_ge_six S d (order1792_rotation_action_ne_one S d h7) hN
  exact ⟨N, hN, hrank, ⟨S⟩⟩

end Erdos1160

/-- info: 'Erdos1160.order3584_mixed_dihedral_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3584_mixed_dihedral_extension
