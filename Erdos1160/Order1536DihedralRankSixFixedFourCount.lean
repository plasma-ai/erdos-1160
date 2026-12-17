module

public import Erdos1160.DihedralExactFixedRotationCount
public import Erdos1160.ClassTwoKernelRankCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniImageSylowThree
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RestrictedKernelCount
import Erdos1160.BinaryPlaneInverterCount
import Erdos1160.BinaryTernaryFrattiniGenerators
import all Erdos1160.Order1536DihedralHighRankInverters
import all Erdos1160.BinaryTernaryMovingDimensions

/-!
# Four rotation-fixed elements at rank six

An order-256 kernel of rank six has a Frattini subgroup of order four.
The binary rotation has a fixed space of dimension zero or two, giving
different lifts of the linear inverters.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension

private theorem card_rank_six_four_fixed_inverters_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 256) (hr : Group.rank N = 6) (a : MulAut N)
    (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 4)
    (hcentralizer : (∀ x : frattini N, a (x : N) = x) →
      Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf
        (frattiniQuotientMulAut N).ker) ≤ 1) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ 1920 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hΦ : Nat.card (frattini N) = 4 := by
    have hc := (frattini N).card_eq_card_quotient_mul_card_subgroup
    rw [hN, card_frattini_quotient_two_pow_rank hp, hr] at hc
    omega
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change (binaryMulAutLinearEquiv V (MulAut.congr e (f a))) ^ 3 = 1
    rw [← map_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, map_one]
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let m := Module.finrank (ZMod 2) (ternaryMoving α)
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hdim : Module.finrank (ZMod 2) V = 6 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr]
  have hsplit : d + m = 6 := (ternaryFixed_finrank_add_moving α hα).trans hdim
  have hfcard := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfcard
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfcard, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hfl := (card_frattini_fixed_le hp a ha).trans hF.le
  change Nat.card {x : Q // u x = x} ≤ 4 at hfl
  rw [hfcpow] at hfl
  change 2 ^ d ≤ 4 at hfl
  have hd : d ≤ 2 := by
    by_contra! hn
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ d by omega)
    omega
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hF, hfcpow] at hprod
  change 4 = s * 2 ^ d at hprod
  have hmod := binary_card_mod_three_of_fixed_free (ternaryMovingRotation α hα)
    (ternaryMovingRotation_cube α hα) (ternaryMovingRotation_free α hα)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hmod
  change 2 ^ m % 3 = 1 at hmod
  have hm : m = 4 ∨ m = 6 := by
    have htest : ∀ j : Fin 7, 4 ≤ j.val → 2 ^ j.val % 3 = 1 → j.val = 4 ∨ j.val = 6 := by
      decide +kernel
    have hmle : 4 ≤ m := by omega
    let j : Fin 7 := ⟨m, by omega⟩
    exact htest j hmle hmod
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
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  apply hb.trans
  rcases hm with hm | hm
  · have hd₂ : d = 2 := by omega
    rw [hd₂] at hprod
    have hs : s = 1 := by omega
    have hM := card_binary_inverters_le_four_mul_moving α hα hd₂
    let W := ternaryMoving α
    let : Module.Finite (ZMod 2) W := Module.Finite.of_finite
    have hcube := ternaryMovingRotation_cube α hα
    have hfree := ternaryMovingRotation_free α hα
    have hinv := hM.trans (Nat.mul_le_mul_left _
      (card_binary_inverters_le_thirty hcube hfree hm
        (five_le_card_invariant_binary_planes (ternaryMovingRotation α hα) hcube hfree hm)))
    obtain ⟨g, w, hg, hgen⟩ := exists_binary_ternary_frattini_generators hp a ha e
      (Or.inr rfl : 2 = 1 ∨ 2 = 2) (show m = 2 * 2 from hm)
    have hK := card_frattini_kernel_centralizer_le_of_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin, hΦ] at hK
    change _ ≤ s ^ d * 4 ^ 2 at hK
    rw [hs, one_pow, one_mul] at hK
    exact Nat.mul_le_mul hinv hK
  · have hd₀ : d = 0 := by omega
    rw [hd₀, pow_zero, mul_one] at hprod
    have hs : s = Nat.card (frattini N) := hprod.symm.trans hΦ.symm
    have hpoint (x : frattini N) : a (x : N) = x := by
      have hbij := (Nat.bijective_iff_injective_and_card
        (Subtype.val : {y : frattini N // a (y : N) = (y : N)} → frattini N)).mpr
          ⟨Subtype.val_injective, hs⟩
      obtain ⟨y, hy⟩ := hbij.surjective x
      exact hy ▸ y.property
    have hK := hcentralizer hpoint
    have hL := card_binary_inverters_le_moving α hα (by show d ≤ 1; omega)
    have hM := card_binary_moving_inverters_le_gauss α hα 3 (by decide) (show m = 2 * 3 from hm)
    have hcap : Higman.gaussCard (2 * 3) 3 = 1395 := by
      rw [Higman.gaussCard_eq_product_div (by decide : 3 ≤ 2 * 3)]
      decide +kernel
    have hB := hL.trans (hM.trans_eq hcap)
    exact (Nat.mul_le_mul hB hK).trans (by decide)

private theorem gWith_rank_six_four_fixed_kernel_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 256) (hr : Group.rank N = 6)
    (hcentralizer : ∀ a : MulAut N, orderOf a = 3 → Nat.card {x : N // a x = x} = 4 →
      (∀ x : frattini N, a (x : N) = x) →
        Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf
          (frattiniQuotientMulAut N).ker) ≤ 1) :
    gWith (HasExactFixedDihedralRotation N 4) 1536 ≤ 307200 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini hp P
  have hpcard := Nat.le_of_dvd (by positivity) hdiv
  have h81 : (3 : ℕ) ^ (6 / 2 + (6 / 2).factorial.factorization 3) = 81 := by decide +kernel
  rw [hr, h81] at hpcard
  have hP : (Nat.card P - 1) / 2 ≤ 40 := by omega
  have h := gWith_exactFixed_dihedral_rotation_le N hN (by decide : 4 < 2 ^ 8) P hP
    (fun a ha hF => card_rank_six_four_fixed_inverters_le hN hr a ha hF (hcentralizer a ha hF))
  simpa only [hN] using h

/-- The rank-six class count with four rotation-fixed elements, reduced to the
central square structure and the pointwise-fixed Frattini centralizer. -/
theorem gWith_order1536_dihedral_rank_six_four_fixed_le_of_frattini
    (hSquares : ∀ (N : FiniteGrp.{0}) (a : MulAut N), Nat.card N = 256 →
      Group.rank N = 6 → orderOf a = 3 → Nat.card {x : N // a x = x} = 4 →
      Higman.HasCentralElementarySquares N)
    (hcentralizer : ∀ (N : FiniteGrp.{0}) (a : MulAut N), Nat.card N = 256 →
      Group.rank N = 6 → orderOf a = 3 → Nat.card {x : N // a x = x} = 4 →
      (∀ x : frattini N, a (x : N) = x) →
        Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf
          (frattiniQuotientMulAut N).ker) ≤ 1) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
      HasExactFixedDihedralRotation N 4 E) 1536 ≤ 5297075404800 := by
  let R (N : FiniteGrp.{0}) := Higman.HasCentralElementarySquares N ∧ Group.rank N = 6
  let H (N E : FiniteGrp.{0}) := HasExactFixedDihedralRotation N 4 E
  let P (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ R N ∧ H N E
  have hRestricted : gWith P 1536 ≤ gWith R 256 * 307200 := by
    apply gWith_by_restricted_kernel_le R H 256 1536 307200
    · exact fun N N' E e h => hasExactFixedDihedralRotation_changeKernel N N' E e h
    · intro N hN hr
      exact gWith_rank_six_four_fixed_kernel_le N hN hr.2 (fun a ha hF => hcentralizer N a hN hr.2 ha hF)
  have hCover : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
      HasExactFixedDihedralRotation N 4 E) 1536 ≤ gWith P 1536 := by
    apply Higman.gWith_le_of_order_cover
    rintro E _ ⟨N, hN, hr, S, d, hF⟩
    let a := S.conjAct d.rotation
    have ha : orderOf a = 3 := orderOf_eq_prime (by
      change S.conjAct d.rotation ^ 3 = 1
      rw [← map_pow, d.rotation_cube, map_one]) (by
        intro h
        change Nat.card {x : N // a x = x} = 4 at hF
        simp [h, hN] at hF)
    exact ⟨N, hN, ⟨hSquares N a hN hr ha hF, hr⟩, S, d, hF⟩
  have hR : gWith R 256 ≤ 17243084 := (Higman.central_elementary_square_count_rank_le 6 2).trans
    (by decide +kernel)
  exact hCover.trans (hRestricted.trans (Nat.mul_le_mul_right _ hR))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_dihedral_rank_six_four_fixed_le_of_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_dihedral_rank_six_four_fixed_le_of_frattini
