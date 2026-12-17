module

public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.PrimeDihedralExtensionCount
public import Erdos1160.PrimeThreeModFourDihedral
public import Erdos1160.SevenReflectionSmallTwo

/-!
# Dihedral extensions at order 1792

When neither Sylow subgroup is normal, the quotient of order fourteen
has a lift whose rotation action on the binary kernel is nontrivial.
That action remains nontrivial on the Frattini quotient.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension

local instance order1792PrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The kernel of a mixed extension of order 1792 has order 128 and a
nontrivial Frattini rotation action inverted by the reflection action. -/
theorem order1792_dihedral_frattini_action {N E : Type} [Group N] [Finite N]
    [Group E] [Finite E] (S : GroupExtension N E (DihedralGroup 7))
    (d : S.DihedralPrimeLifts) (hne : S.conjAct d.rotation ≠ 1) (hN : Nat.card N = 128) :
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
      (IsPGroup.of_card (p := 2) (n := 7) hN)).exists_card_eq
    have hdiv : 7 ∣ 2 ^ a := hr ▸ ha ▸ orderOf_dvd_natCard r
    exact (by decide : ¬ 7 ∣ 2) (Nat.prime_seven.dvd_of_dvd_pow hdiv)
  change orderOf (f d.rotation) = 7 ∧ MulAut.conj (f d.reflection) (f d.rotation) = (f d.rotation)⁻¹
  refine ⟨orderOf_eq_prime (by rw [← map_pow, d.rotation_power, map_one]) hfne, ?_⟩
  rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, d.conjugation, map_inv]

/-- Inverting the rotation in a nontrivial dihedral action at order 1792
requires a kernel with generator rank at least six. -/
theorem order1792_dihedral_kernel_rank_ge_six {N E : Type} [Group N] [Finite N]
    [Group E] [Finite E] (S : GroupExtension N E (DihedralGroup 7))
    (d : S.DihedralPrimeLifts) (hne : S.conjAct d.rotation ≠ 1) (hN : Nat.card N = 128) :
    6 ≤ Group.rank N := by
  obtain ⟨hrot, hinv⟩ := order1792_dihedral_frattini_action S d hne hN
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hpg := IsPGroup.of_card (p := 2) (n := 7) hN
  obtain ⟨c⟩ := frattini_binary_coordinates hpg
  let V := N ⧸ frattini N
  let : IsMulCommutative V := ⟨⟨fun x y => c.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  by_contra! hr
  have hdiv : Nat.card V ∣ 32 := by
    change Nat.card (N ⧸ frattini N) ∣ 2 ^ 5
    rw [card_frattini_quotient_two_pow_rank hpg]
    exact pow_dvd_pow 2 (by omega)
  exact no_seven_inversion_on_small_two_of_dvd_thirty_two hdiv hrot hinv

/-- In a dihedral extension whose Sylow seven-subgroups are nonnormal,
the rotation lift acts nontrivially. -/
theorem order1792_rotation_action_ne_one {N : Type} [Group N] [Finite N] {E : FiniteGrp.{0}}
    (S : GroupExtension N E (DihedralGroup 7)) (d : S.DihedralPrimeLifts)
    (h7 : ¬ HasNormalPrime 7 E) :
    S.conjAct d.rotation ≠ 1 := by
  intro he
  let R := Subgroup.zpowers d.rotation
  let H := Subgroup.normalizer (R : Set E)
  have hr : d.rotation ∈ H := Subgroup.le_normalizer (Subgroup.mem_zpowers _)
  have hs : d.reflection ∈ H := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change R.map (MulAut.conj d.reflection).toMonoidHom = R
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (d.reflection * d.rotation * d.reflection⁻¹) = R
    rw [d.conjugation, Subgroup.zpowers_inv]
  have hN (n : N) : S.inl n ∈ H := by
    have hc : d.rotation * S.inl n * d.rotation⁻¹ = S.inl n := by
      rw [← S.inl_conjAct_comm, he, MulAut.one_apply]
    apply Subgroup.centralizer_le_normalizer
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Commute.zpow_left (show Commute d.rotation (S.inl n) from mul_inv_eq_iff_eq_mul.mp hc) j
  have hsection (q : DihedralGroup 7) : d.toSection q ∈ H := by
    cases q with
    | r i => exact H.pow_mem hr i.val
    | sr i => exact H.mul_mem hs (H.pow_mem hr i.val)
  have htop : H = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨n, hn⟩ : x * (d.toSection (S.rightHom x))⁻¹ ∈ S.inl.range := by
      have hq : S.rightHom (d.toSection (S.rightHom x)) = S.rightHom x :=
        d.toSection.rightInverse_rightHom (S.rightHom x)
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hq, mul_inv_cancel]
    have hx : x = S.inl n * d.toSection (S.rightHom x) := by
      rw [hn, inv_mul_cancel_right]
    exact hx ▸ H.mul_mem (hN n) (hsection (S.rightHom x))
  have hrne : d.rotation ≠ 1 := by
    intro h
    have hh := congrArg S.rightHom h
    rw [d.rightHom_rotation, map_one, DihedralGroup.one_def] at hh
    exact (one_ne_zero : (1 : ZMod 7) ≠ 0) (DihedralGroup.r.inj hh)
  have hR : Nat.card R = 7 := (Nat.card_zpowers _).trans (orderOf_eq_prime d.rotation_power hrne)
  exact h7 ⟨R, Subgroup.normalizer_eq_top_iff.mp htop, hR⟩

/-- When neither Sylow subgroup is normal, an order-1792 group has a
dihedral quotient with a kernel of order 128 and generator rank at least six. -/
theorem order1792_mixed_dihedral_extension (E : FiniteGrp.{0})
    (hE : Nat.card E = 1792) (h2 : ¬ HasNormalSylowTwo E) (h7 : ¬ HasNormalPrime 7 E) :
    ∃ N : FiniteGrp.{0}, Nat.card N = 128 ∧ 6 ≤ Group.rank N ∧
      Nonempty (GroupExtension N E (DihedralGroup 7)) := by
  obtain ⟨N, hN, ⟨S⟩⟩ := extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
    (p := 7) (a := 8) E hE (by decide) h2
  obtain ⟨r, s, hr, hs, hp, hc⟩ := prime_dihedral_lifts (p := 7) (a := 8) (by decide)
    S.rightHom S.rightHom_surjective hE
  let d : S.DihedralPrimeLifts := ⟨r, s, hr, hs, hp, hc⟩
  have hrank := order1792_dihedral_kernel_rank_ge_six S d (order1792_rotation_action_ne_one S d h7) hN
  exact ⟨N, hN, hrank, ⟨S⟩⟩

end Erdos1160

/-- info: 'Erdos1160.order1792_mixed_dihedral_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1792_mixed_dihedral_extension
