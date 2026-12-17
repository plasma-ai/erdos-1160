module

public import Erdos1160.Order1536SixteenFixedCyclicFrattini
public import Erdos1160.HigmanClassTwo
import Erdos1160.BinaryFourSharpInvolutions
import Erdos1160.ClassTwoKernelRankCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.BinaryTernaryInverterSplit
import all Erdos1160.Order256SixteenFixedInverters

/-!
# Sixteen rotation-fixed elements with elementary Frattini subgroup at rank six

The rotation fixes two or four quotient dimensions according to its
action on the Frattini subgroup. The involution count on the four
fixed dimensions gives a uniform reflection bound.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

private theorem card_binary_inverters_le_restriction_product
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) :
    Nat.card (BinaryInverters a) ≤
      Nat.card {e : ternaryFixed a ≃ₗ[ZMod 2] ternaryFixed a // e ^ 2 = 1} *
        Nat.card (BinaryInverters (ternaryMovingRotation a ha)) := by
  let F := ternaryFixed a
  let M := ternaryMoving a
  let : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let : Finite (F ≃ₗ[ZMod 2] F) :=
    Finite.of_injective (fun e : F ≃ₗ[ZMod 2] F => (e : F → F)) DFunLike.coe_injective
  let : Finite (M ≃ₗ[ZMod 2] M) :=
    Finite.of_injective (fun e : M ≃ₗ[ZMod 2] M => (e : M → M)) DFunLike.coe_injective
  have hF (b : BinaryInverters a) (x : F) : b.val x ∈ F := by
    have hx := (mem_ternaryFixed_iff a x).mp x.property
    have he : b.val (x : V) = a (a (b.val (x : V))) :=
      (congrArg b.val hx.symm).trans (inverter_apply ha b.property.2 x)
    exact (mem_ternaryFixed_iff a _).mpr
      ((congrArg a he).trans (ternary_cube_apply ha (b.val x)))
  let I := {e : F ≃ₗ[ZMod 2] F // e ^ 2 = 1}
  let fix (b : BinaryInverters a) : I := ⟨binaryRestrict F b.val (hF b), by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change b.val (b.val x) = (x : V)
    exact congrArg (fun e : V ≃ₗ[ZMod 2] V => e (x : V)) b.property.1⟩
  let encode (b : BinaryInverters a) : I × BinaryInverters (ternaryMovingRotation a ha) :=
    (fix b,
      ⟨ternaryMovingInverter a b.val ha b.property.2,
        ternaryMovingInverter_sq a b.val ha b.property.2 b.property.1,
        ternaryMovingInverter_mul_rotation a b.val ha b.property.2⟩)
  have hinj : Function.Injective encode := by
    intro b c h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have hx : x ∈ ternaryFixed a ⊔ ternaryMoving a := by
      rw [(ternaryFixed_isCompl_moving a ha).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have hy' : b.val y = c.val y :=
      congrArg (fun p => ((p.1.val ⟨y, hy⟩ : F) : V)) h
    have hz' : b.val z = c.val z :=
      congrArg (fun p => ((p.2.val ⟨z, hz⟩ : M) : V)) h
    rw [map_add, map_add, hy', hz']
  have hc := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod] at hc
  exact hc

/-- At rank six, a rotation fixing sixteen elements gives at most 3792
Frattini-involutive reflection actions. -/
theorem card_order256_rank_six_sixteen_fixed_inverters_le_sharp
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 6)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 16) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} ≤ 3792 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let ρ := f a
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) := Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hρ : ρ ^ 3 = 1 := by
    change f a ^ 3 = 1
    rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e ρ
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    change (binaryMulAutLinearEquiv V (MulAut.congr e ρ)) ^ 3 = 1
    rw [← map_pow, ← map_pow, hρ, map_one, map_one]
  have hd : Module.finrank (ZMod 2) V = 6 := by
    simp [V, Module.finrank_fintype_fun_eq_card, hr]
  have hαne : α ≠ 1 := by
    have hρne : ρ ≠ 1 := frattini_order_three_ne_one hp a ha
    intro h
    apply hρne
    have hA : A = 1 := (binaryMulAutLinearEquiv V).injective
      (h.trans (map_one (binaryMulAutLinearEquiv V)).symm)
    exact (MulAut.congr e).injective (hA.trans (map_one (MulAut.congr e)).symm)
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hqc := card_frattini_quotient_two_pow_rank hp
  have hΦc := (frattini N).card_eq_card_quotient_mul_card_subgroup
  rw [hN, hqc, hr] at hΦc
  have hΦ : Nat.card (frattini N) = 4 := by omega
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // ρ x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // ρ x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hF, hfcpow] at hprod
  change 16 = s * 2 ^ d at hprod
  have hs : s ≤ 4 := (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hΦ
  have hDlow : 2 ≤ d := by
    have hpow : 2 ^ 4 ≤ (2 : ℕ) ^ (2 + d) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide, hprod]
      exact Nat.mul_le_mul_right _ hs
    have hp' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
    omega
  have hsplit := ternaryFixed_finrank_add_moving α hα
  change d + Module.finrank (ZMod 2) (ternaryMoving α) = _ at hsplit
  have hm := ternary_moving_finrank_eq_two_or_four_of_moving_le α hα hαne (by omega)
  rcases hm with hm | hm
  · have hD : d = 4 := by omega
    have hs' : s = 1 := by rw [hD] at hprod; omega
    obtain ⟨g, w, hg, hgen⟩ := exists_binary_ternary_frattini_generators hp a ha e
      (Or.inl rfl : 1 = 1 ∨ 1 = 2) hm
    have hLift := card_frattini_kernel_centralizer_le_of_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin, hΦ] at hLift
    change Nat.card ((centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤
      s ^ d * 4 ^ 1 at hLift
    rw [hs', hD, one_pow, one_mul, pow_one] at hLift
    have hInv :
        Nat.card {b : MulAut Q // b ^ 2 = 1 ∧ b * ρ = ρ⁻¹ * b} = Nat.card (BinaryInverters α) := by
      rw [← card_binary_mulAut_inverters_eq A]
      apply Nat.card_congr ((MulAut.congr e).toEquiv.subtypeEquiv ?_)
      intro b
      change (b ^ 2 = 1 ∧ b * ρ = ρ⁻¹ * b) ↔
        (MulAut.congr e b ^ 2 = 1 ∧ MulAut.congr e b * MulAut.congr e ρ =
          (MulAut.congr e ρ)⁻¹ * MulAut.congr e b)
      simp only [← map_pow, ← map_one (MulAut.congr e), ← map_inv, ← map_mul,
        (MulAut.congr e).injective.eq_iff]
    let M := ternaryMoving α
    let τ := ternaryMovingRotation α hα
    let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
    have hMove := card_binary_inverters_le_three (ternaryMovingRotation_cube α hα)
      (ternaryMovingRotation_free α hα) hm
    have hFix := card_binary_involutions_finrank_four_le_316 hD
    have hBin := (card_binary_inverters_le_restriction_product α hα).trans (Nat.mul_le_mul hFix hMove)
    have h := card_inverters_le_of_hom f a
    rw [hInv] at h
    exact h.trans ((Nat.mul_le_mul hBin hLift).trans (by decide))
  · have hD : d = 2 := by omega
    have hs' : s = 4 := by rw [hD] at hprod; omega
    have hpoint : ∀ x : frattini N, a (x : N) = x := by
      let X := {x : frattini N // a (x : N) = (x : N)}
      let i : X → frattini N := Subtype.val
      let : Fintype X := Fintype.ofFinite X
      let : Fintype (frattini N) := Fintype.ofFinite _
      have hcard : Fintype.card X = Fintype.card (frattini N) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact hs'.trans hΦ.symm
      have hi : Function.Surjective i :=
        (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp Subtype.val_injective
      intro x
      obtain ⟨y, rfl⟩ := hi x
      exact y.property
    exact (card_order256_rank_six_sixteen_fixed_inverters_le_of_pointwise
      hN hr hΦ a ha hF hpoint).trans (by decide)

/-- The rank-six central elementary branch at order 1536 and fixed count
sixteen has at most the verified rank-six core count times its fibre weight. -/
theorem gWith_order1536_sixteen_fixed_central_elementary_rank_six_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
      (Group.rank N = 6 ∧ Higman.HasCentralElementarySquares N) ∧
      HasExactFixedDihedralRotation N 16 E) 1536 ≤ 41846895697920 := by
  let R (N : FiniteGrp.{0}) := Group.rank N = 6 ∧ Higman.HasCentralElementarySquares N
  have hR : gWith R 256 ≤ 17243084 := by
    have h : gWith R 256 ≤ Higman.classTwoKernelRankBound 6 2 := by
      simpa only [R, and_comm, show (2 : ℕ) ^ (6 + 2) = 256 by decide] using
        Higman.central_elementary_square_count_rank_le 6 2
    exact h.trans (by decide +kernel)
  have h := gWith_by_restricted_kernel_le R
    (fun N E => HasExactFixedDihedralRotation N 16 E) 256 1536 2426880
    (fun N N' E e h => hasExactFixedDihedralRotation_changeKernel N N' E e h) (by
      rintro N hN ⟨hr, _⟩
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
      have hN' : Nat.card N = 2 ^ 8 := hN
      have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
      have hP : (Nat.card P - 1) / 2 ≤ 40 := by
        have hcard := Nat.le_of_dvd (by positivity) hdiv
        rw [hr] at hcard
        exact (Nat.div_le_div_right (Nat.sub_le_sub_right hcard 1)).trans (by decide +kernel)
      have h := gWith_exactFixed_dihedral_rotation_le N hN' (by decide : 16 < 2 ^ 8) P hP
        (fun a ha hF => card_order256_rank_six_sixteen_fixed_inverters_le_sharp hN hr a ha hF)
      rwa [hN] at h)
  exact h.trans ((Nat.mul_le_mul_right _ hR).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_sixteen_fixed_central_elementary_rank_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_sixteen_fixed_central_elementary_rank_six_le
