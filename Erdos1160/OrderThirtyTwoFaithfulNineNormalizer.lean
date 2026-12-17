module

public import Erdos1160.NormalizerSylowTwo

import Erdos1160.BinaryTwoThreeBlockSylow
import Erdos1160.BinaryTernaryInverterBounds
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniInvolutiveLiftCount
import Erdos1160.FrattiniSylowThree
import Erdos1160.PrimeSquareAutRank
import all Erdos1160.Order1152SylowCore

/-!
# Two-subgroups of faithful order-nine action normalizers on order-32 kernels

The linear image contributes at most sixteen automorphisms. The lift
through the Frattini quotient contributes at most sixteen more.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos1160

private theorem card_two_subgroup_of_nine_normalizer_le {G : Type*} [Group G] [Finite G]
    (S U : Subgroup G) (hS : IsPGroup 2 S)
    (hle : S ≤ Subgroup.normalizer (U : Set G)) (hU : Nat.card U = 9)
    (hcentral : ∀ x ∈ Subgroup.centralizer (U : Set G), x ^ 3 = 1) :
    Nat.card S ≤ 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut U) := Finite.of_injective (fun a : MulAut U => (a : U → U))
    DFunLike.coe_injective
  let f := U.normalizerMonoidHom.comp (Subgroup.inclusion hle)
  have hk (x : f.ker) : x = 1 := by
    have hmem : Subgroup.inclusion hle x.val ∈ U.normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp x.property)
    have hx : x.val.val ∈ Subgroup.centralizer (U : Set G) := by
      rwa [Subgroup.normalizerMonoidHom_ker] at hmem
    have hthree : orderOf x.val.val ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr (hcentral _ hx)
    obtain ⟨n, hn⟩ := hS.exists_orderOf_dvd_pow x.val
    have htwo : orderOf x.val.val ∣ 2 ^ n := by
      rw [Subgroup.orderOf_coe]
      exact hn
    have hone := orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_left n) htwo hthree)
    exact Subtype.ext (Subtype.ext hone)
  let : Subsingleton f.ker := ⟨fun x y => (hk x).trans (hk y).symm⟩
  obtain ⟨T, hT⟩ := (hS.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  have hcard := Subgroup.card_ker_mul_card_range f
  rw [show Nat.card f.ker = 1 from Nat.card_unique, one_mul] at hcard
  rw [← hcard]
  exact (Subgroup.card_le_of_le hT).trans
    (card_sylow_two_mulAut_prime_square_le_of_mod_four_eq_three (p := 3) (by decide) hU T)

private theorem pow_three_of_mem_centralizer_of_card_nine {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (U W : Subgroup G)
    (hG : 3 ^ (Nat.card G).factorization 3 = 9) (hU : Nat.card U = 9) (hW : Nat.card W = 9)
    (hWcentral : ∀ x ∈ Subgroup.centralizer (W : Set G), x ^ 3 = 1)
    {x : G} (hx : x ∈ Subgroup.centralizer (U : Set G)) : x ^ 3 = 1 := by
  let P : Sylow 3 G := Sylow.ofCard U (hU.trans hG.symm)
  let Q : Sylow 3 G := Sylow.ofCard W (hW.trans hG.symm)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  let e := MulAut.conj g
  have he : U.map e.toMonoidHom = W := by
    change (g • P).toSubgroup = Q.toSubgroup
    exact congrArg Sylow.toSubgroup hg
  have hxe : e x ∈ Subgroup.centralizer ((U.map e.toMonoidHom : Subgroup G) : Set G) :=
    Subgroup.map_centralizer_le_centralizer_image (U : Set G) e.toMonoidHom
      (Subgroup.mem_map_of_mem e.toMonoidHom hx)
  rw [he] at hxe
  apply e.injective
  rw [map_pow, map_one]
  exact hWcentral _ hxe

/-- For an order-nine subgroup in the automorphism group of a kernel of order
32, the two-part of the normalizer has order at most 256. -/
theorem card_normalizerSylowTwo_order32_le_of_card_nine {P : Type} [Group P] [Finite P]
    (hP : Nat.card P = 32) (U : Subgroup (MulAut P)) (hU : Nat.card U = 9) :
    Nat.card (normalizerSylowTwo U) ≤ 256 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut P) := Finite.of_injective (fun f : MulAut P => (f : P → P))
    DFunLike.coe_injective
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 5) hP
  let d := Group.rank P
  have hdlo : 4 ≤ d := rank_four_le_of_nine_dvd_mulAut hp (hU ▸ U.card_subgroup_dvd_card)
  have hdhi : d ≤ 5 := rank_le_of_card_two_pow P (a := 5) hP
  let r := d - 4
  have hr : r ≤ 1 := by
    dsimp only [r]
    omega
  have hd : d = 4 ∨ d = 5 := by omega
  let V := P ⧸ frattini P
  let W := BinaryTwoThreeBlockSpace r
  let A := W ≃ₗ[ZMod 2] W
  let : Finite A := Finite.of_injective (fun f : A => (f : W → W)) DFunLike.coe_injective
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let eW : (Fin d → ZMod 2) ≃ₗ[ZMod 2] W := LinearEquiv.ofFinrankEq _ _ (by
    simp only [W, BinaryTwoThreeBlockSpace, BinaryThreeBlockPlane, Module.finrank_prod,
      Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, r]
    omega)
  let a : MulAut V ≃* A :=
    (MulAut.congr (e.trans (AddEquiv.toMultiplicative eW.toAddEquiv))).trans (binaryMulAutLinearEquiv W)
  have hA : Nat.card A = Higman.glCard d :=
    (Nat.card_congr a.toEquiv).symm.trans (card_mulAut_frattini_quotient_eq_glCard hp)
  have hAthree : 3 ^ (Nat.card A).factorization 3 = 9 := by
    rw [hA]
    rcases hd with hd | hd <;> rw [hd] <;> decide +kernel
  let f := frattiniQuotientMulAut P
  obtain ⟨R, hR⟩ := (IsPGroup.of_card (p := 3) (n := 2) hU).exists_le_sylow
  have hf : Function.Injective (f.subgroupMap U) := by
    intro x y heq
    apply Subtype.ext
    let xR : R := ⟨x.val, hR x.property⟩
    let yR : R := ⟨y.val, hR y.property⟩
    have hxy : (f.domRestrict R.toSubgroup) xR = (f.domRestrict R.toSubgroup) yR :=
      congrArg Subtype.val heq
    exact congrArg (fun z : R => (z : MulAut P))
      (frattiniQuotientMulAut_injective_on_sylow_three hp R hxy)
  have hUimage : Nat.card (U.map f) = 9 :=
    (Nat.card_congr (MulEquiv.ofBijective (f.subgroupMap U)
      ⟨hf, f.subgroupMap_surjective U⟩).toEquiv).symm.trans hU
  let S := normalizerSylowTwo U
  have hS : IsPGroup 2 S := isPGroup_normalizerSylowTwo U
  have hSle : S ≤ Subgroup.normalizer (U : Set (MulAut P)) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  let I := S.map f
  let C := (U.map f).map a.toMonoidHom
  let J := I.map a.toMonoidHom
  have hC : Nat.card C = 9 :=
    (Subgroup.card_map_of_injective a.injective).trans hUimage
  have hJ : IsPGroup 2 J := (hS.map f).map a.toMonoidHom
  have hJle : J ≤ Subgroup.normalizer (C : Set A) := by
    have hI := (Subgroup.map_mono hSle).trans (Subgroup.le_normalizer_map f)
    exact (Subgroup.map_mono hI).trans (Subgroup.le_normalizer_map a.toMonoidHom)
  have hJcard : Nat.card J ≤ 16 := card_two_subgroup_of_nine_normalizer_le J C hJ hJle hC
    (fun _ hx => pow_three_of_mem_centralizer_of_card_nine C (binaryThreeBlockSubgroup r) hAthree
      hC (card_binaryThreeBlockSubgroup r)
      (fun _ hy => pow_three_of_mem_binaryThreeBlockSubgroup_centralizer hr hy) hx)
  have hIcard : Nat.card I ≤ 16 := (Subgroup.card_map_of_injective a.injective).symm.trans_le hJcard
  let inject (x : S) : (f ⁻¹' (I : Set (MulAut V))) :=
    ⟨x, Subgroup.mem_map_of_mem f x.property⟩
  have hinject : Function.Injective inject := fun _ _ h =>
    Subtype.ext (congrArg (fun x : (f ⁻¹' (I : Set (MulAut V))) => (x : MulAut P)) h)
  have hpow : 2 ^ (d * (5 - d)) ≤ 16 := by
    rcases hd with hd | hd <;> rw [hd] <;> decide
  calc
    _ ≤ Nat.card (f ⁻¹' (I : Set (MulAut V))) := Nat.card_le_card_of_injective inject hinject
    _ ≤ Nat.card I * 2 ^ (d * (5 - d)) :=
      card_preimage_frattiniQuotientMulAut_le P hp (n := 5) hP _
    _ ≤ 256 := Nat.mul_le_mul hIcard hpow

end Erdos1160

/--
info: 'Erdos1160.card_normalizerSylowTwo_order32_le_of_card_nine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_normalizerSylowTwo_order32_le_of_card_nine
