module

public import Erdos1160.DihedralExactFixedRotationCount
public import Erdos1160.ClassTwoKernelRankCount
import Erdos1160.FrattiniImageSylowThree
import Erdos1160.OrderThirtyTwoFrattiniInverters
import Erdos1160.RestrictedKernelCount

/-!
# Four rotation-fixed elements at rank five

The rank-five Frattini quotient has one fixed vector dimension and four
moving dimensions. Two rotation orbits and a fixed generator control the
lifts of its linear inverters.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension

private theorem card_order256_rank_five_four_fixed_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 5)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 4) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ 3840 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) := Finite.of_injective
    (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hΦ : Nat.card (frattini N) = 8 := by
    have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
    rw [hN, card_frattini_quotient_two_pow_rank hp, hr] at h
    omega
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change (binaryMulAutLinearEquiv V (MulAut.congr e (f a))) ^ 3 = 1
    rw [← map_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, map_one]
  have hαne : α ≠ 1 := by
    intro h
    apply frattini_order_three_ne_one hp a ha
    have hA : A = 1 := (binaryMulAutLinearEquiv V).injective
      (h.trans (map_one (binaryMulAutLinearEquiv V)).symm)
    exact (MulAut.congr e).injective (hA.trans (map_one (MulAut.congr e)).symm)
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let m := Module.finrank (ZMod 2) (ternaryMoving α)
  let s := Nat.card {x : frattini N // a (x : N) = x}
  have hdim : Module.finrank (ZMod 2) V = 5 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr]
  have hsplit : d + m = 5 := (ternaryFixed_finrank_add_moving α hα).trans hdim
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hfl := (card_frattini_fixed_le hp a ha).trans hF.le
  change Nat.card {x : Q // u x = x} ≤ 4 at hfl
  rw [hfcpow] at hfl
  have hd : d ≤ 2 := by
    by_contra! hn
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ d by omega)
    omega
  have hm := ternary_moving_finrank_eq_two_or_four α hα hαne hdim.le
  change m = 2 ∨ m = 4 at hm
  have hm₄ : m = 4 := by omega
  have hd₁ : d = 1 := by omega
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hF, hfcpow, hd₁, pow_one] at hprod
  have hs : s = 2 := by omega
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
  obtain ⟨g, w, hg, hgen⟩ := exists_binary_ternary_frattini_generators hp a ha e
    (Or.inr rfl : 2 = 1 ∨ 2 = 2) (show m = 2 * 2 from hm₄)
  have hK := card_frattini_kernel_centralizer_le_of_orbit_generators a 3 g w hg hgen
  rw [Nat.card_fin, Nat.card_fin, hΦ] at hK
  change _ ≤ s ^ d * 8 ^ 2 at hK
  rw [hs, hd₁] at hK
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  exact hb.trans (Nat.mul_le_mul
    (card_binary_inverters_le_thirty_of_moving_finrank α hα hd₁.le hm₄) hK)

/-- For each order-256 kernel of rank five, at most 61,440 classes have an
exactly four-point rotation-fixed set and the specified dihedral quotient. -/
theorem gWith_rank_five_four_fixed_dihedral_kernel_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 256) (hr : Group.rank N = 5) :
    gWith (HasExactFixedDihedralRotation N 4) 1536 ≤ 61440 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini hp P
  have hpcard := Nat.le_of_dvd (by positivity) hdiv
  have hnine : (3 : ℕ) ^ (5 / 2 + (5 / 2).factorial.factorization 3) = 9 := by decide +kernel
  rw [hr, hnine] at hpcard
  have hP : (Nat.card P - 1) / 2 ≤ 4 := by omega
  have h := gWith_exactFixed_dihedral_rotation_le N hN (by decide : 4 < 2 ^ 8) P hP
    (fun a ha hF => card_order256_rank_five_four_fixed_inverters_le hN hr a ha hF)
  simpa only [hN] using h

/-- The rank-five kernels with central elementary square subgroup contribute at
most 882,572,881,920 classes to the dihedral family with four fixed elements. -/
theorem gWith_order1536_dihedral_rank_five_four_fixed_central_square_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
      (Higman.HasCentralElementarySquares N ∧ Group.rank N = 5) ∧
      HasExactFixedDihedralRotation N 4 E) 1536 ≤ 882572881920 := by
  let R (N : FiniteGrp.{0}) := Higman.HasCentralElementarySquares N ∧ Group.rank N = 5
  let H (N E : FiniteGrp.{0}) := HasExactFixedDihedralRotation N 4 E
  have h := gWith_by_restricted_kernel_le R H 256 1536 61440
    (fun N N' E e h => hasExactFixedDihedralRotation_changeKernel N N' E e h)
    (fun N hN hR => gWith_rank_five_four_fixed_dihedral_kernel_le N hN hR.2)
  have hR : gWith R 256 ≤ 14364793 := (Higman.central_elementary_square_count_rank_le 5 3).trans
    (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_right _ hR)

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_five_four_fixed_dihedral_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_five_four_fixed_dihedral_kernel_le

/-- info: 'Erdos1160.gWith_order1536_dihedral_rank_five_four_fixed_central_square_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_dihedral_rank_five_four_fixed_central_square_le
