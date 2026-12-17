module

public import Erdos1160.DihedralExactFixedRotationCount
public import Erdos1160.FrattiniImageSylowThree
public import Erdos1160.OrderThirtyTwoFrattiniInverters

import Erdos1160.BinaryPlaneInverterCount
import Erdos1160.BinaryTernaryFrattiniLangGenerators
import Erdos1160.FrattiniMixedLangOrbitCount

/-!
# Rank-four dihedral kernels with sixteen rotation-fixed elements

On the binary Frattini quotient the rotation moves a plane or the whole
four-dimensional space. Fixed-lift offsets and Lang displacements give
the reflection count in each case.
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

/-- A rank-four rotation fixing sixteen kernel elements has a fixed plane on
the Frattini quotient or acts there without nonidentity fixed points. Count
the reflection actions using the lift bound for the corresponding case. -/
theorem card_order256_rank_four_sixteen_fixed_inverters_stratified
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hR : Group.rank N = 4)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 16) :
    let q := Nat.card {x : N ⧸ frattini N // frattiniQuotientMulAut N a x = x}
    let c := Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b}
    (q = 4 ∧ c ≤ 768) ∨ (q = 1 ∧ c ≤ 30) := by
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) := Finite.of_injective
    (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hu : u ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change f a ^ 3 = 1
    rw [← map_pow, hpow, map_one]
  have hune : u ≠ 1 := frattini_order_three_ne_one hp a ha
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    change (binaryMulAutLinearEquiv V (MulAut.congr e u)) ^ 3 = 1
    rw [← map_pow, ← map_pow, hu, map_one, map_one]
  have hαne : α ≠ 1 := by
    intro h
    apply hune
    have hA : A = 1 := (binaryMulAutLinearEquiv V).injective
      (h.trans (map_one (binaryMulAutLinearEquiv V)).symm)
    exact (MulAut.congr e).injective (hA.trans (map_one (MulAut.congr e)).symm)
  have hdim : Module.finrank (ZMod 2) V = 4 := by
    simp [V, Module.finrank_fintype_fun_eq_card, hR]
  have hΦ : Nat.card (frattini N) = 16 := by
    have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
    rw [hN, card_frattini_quotient_two_pow_rank hp, hR] at h
    omega
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  let l := Nat.card (Set.range (automorphismDisplacement (frattiniSubgroupAut N a)))
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hfcpow, hF] at hprod
  change 16 = s * 2 ^ d at hprod
  have hcardfix : Nat.card {x : frattini N // frattiniSubgroupAut N a x = x} = s := by
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro z
    exact ⟨fun h => congrArg (fun w : frattini N => (w : N)) h, fun h => Subtype.ext h⟩
  have hlprod := card_automorphismDisplacement_range_mul_fixed (frattiniSubgroupAut N a)
  rw [hcardfix, hΦ] at hlprod
  change l * s = 16 at hlprod
  have hsplit := ternaryFixed_finrank_add_moving α hα
  rw [hdim] at hsplit
  change d + Module.finrank (ZMod 2) (ternaryMoving α) = 4 at hsplit
  have hmov := ternary_moving_finrank_eq_two_or_four α hα hαne (hdim.le.trans (by decide))
  have hLift {k : ℕ} (hk : k = 1 ∨ k = 2)
      (hm : Module.finrank (ZMod 2) (ternaryMoving α) = 2 * k) :
      Nat.card ((centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤ s ^ d * l ^ k := by
    obtain ⟨g, x, hg, hgen⟩ := exists_binary_ternary_frattini_lang_generators hp a ha e hk hm
    have hc := card_frattini_kernel_centralizer_le_of_fixed_and_lang_orbit_generators a 3 g x hg hgen
    simpa only [Nat.card_fin] using hc
  have hInv :
      Nat.card {b : MulAut Q // b ^ 2 = 1 ∧ b * u = u⁻¹ * b} = Nat.card (BinaryInverters α) := by
    rw [← card_binary_mulAut_inverters_eq A]
    apply Nat.card_congr ((MulAut.congr e).toEquiv.subtypeEquiv ?_)
    intro b
    change (b ^ 2 = 1 ∧ b * u = u⁻¹ * b) ↔
      (MulAut.congr e b ^ 2 = 1 ∧ MulAut.congr e b * MulAut.congr e u =
        (MulAut.congr e u)⁻¹ * MulAut.congr e b)
    simp only [← map_pow, ← map_one (MulAut.congr e), ← map_inv, ← map_mul, (MulAut.congr e).injective.eq_iff]
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  rcases hmov with hm | hm
  · have hd : d = 2 := by omega
    have hs : s = 4 := by rw [hd] at hprod; omega
    have hl : l = 4 := by rw [hs] at hlprod; omega
    have hK := hLift (Or.inl rfl : 1 = 1 ∨ 1 = 2) hm
    rw [hd, hs, hl] at hK
    have hi := card_binary_inverters_le_four_mul_moving α hα hd
    let M := ternaryMoving α
    let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
    have hi' := card_binary_inverters_le_three (ternaryMovingRotation_cube α hα)
      (ternaryMovingRotation_free α hα) hm
    refine Or.inl ⟨by rw [hfcpow, hd]; decide, hb.trans ?_⟩
    exact (Nat.mul_le_mul (hi.trans (Nat.mul_le_mul_left _ hi')) hK).trans (by decide +kernel)
  · have hd : d = 0 := by omega
    have hs : s = 16 := by rw [hd, pow_zero, mul_one] at hprod; exact hprod.symm
    have hl : l = 1 := by rw [hs] at hlprod; omega
    have hK := hLift (Or.inr rfl : 2 = 1 ∨ 2 = 2) hm
    rw [hd, hs, hl] at hK
    have hi := card_binary_inverters_le_thirty_of_moving_finrank α hα
      (by change d ≤ 1; omega) hm
    refine Or.inr ⟨by rw [hfcpow, hd]; decide, hb.trans ?_⟩
    exact (Nat.mul_le_mul hi hK).trans (by decide +kernel)

/-- A rotation fixing sixteen elements of a rank-four group of order 256
has at most 768 inverting automorphisms that square to the identity on the
Frattini quotient. -/
theorem card_order256_rank_four_sixteen_fixed_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hR : Group.rank N = 4)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 16) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} ≤ 768 := by
  rcases card_order256_rank_four_sixteen_fixed_inverters_stratified hN hR a ha hF with h | h
  · exact h.2
  · exact h.2.trans (by decide)

/-- Each rank-four order-256 kernel yields at most 49,152 extensions with
dihedral quotient and sixteen rotation-fixed elements. -/
theorem gWith_order1536_rank_four_sixteen_fixed_kernel_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 256) (hR : Group.rank N = 4) :
    gWith (HasExactFixedDihedralRotation N 16) 1536 ≤ 49152 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 8 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hnum : (3 : ℕ) ^ ((4 : ℕ) / 2 + ((4 : ℕ) / 2).factorial.factorization 3) = 9 := by
    decide +kernel
  rw [hR, hnum] at hdiv
  have hP : (Nat.card P - 1) / 2 ≤ 4 := by
    have hcard : Nat.card P ≤ 9 := Nat.le_of_dvd (by decide) hdiv
    omega
  have h := gWith_exactFixed_dihedral_rotation_le N hN' (by decide : 16 < 2 ^ 8) P hP
    (fun a ha hF => card_order256_rank_four_sixteen_fixed_inverters_le hN hR a ha hF)
  rwa [hN] at h

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_rank_four_sixteen_fixed_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_rank_four_sixteen_fixed_kernel_le
