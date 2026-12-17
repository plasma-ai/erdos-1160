module

public import Erdos1160.FrattiniFixedPointLifts
public import Erdos1160.InverterKernelCount
public import Erdos1160.OrderThirtyTwoFrattiniInverters
import all Erdos1160.BinaryTernaryInverterSplit
import all Erdos1160.BinaryTernaryMovingDimensions
import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.HigmanFixedSpaceStabilizer

/-!
# Inverting a rotation on high-rank order-256 kernels

The fixed and moving parts of the Frattini quotient stay invariant under an
inverter. Its action on the moving part is determined by a half-dimensional
binary subspace.
-/

@[expose] public section

namespace Erdos1160

private theorem card_binary_inverters_le_fixed_mul_moving
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) :
    Nat.card (BinaryInverters a) ≤
      Higman.glCard (Module.finrank (ZMod 2) (ternaryFixed a)) *
        Nat.card (BinaryInverters (ternaryMovingRotation a ha)) := by
  let F := ternaryFixed a
  let M := ternaryMoving a
  let : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let : Finite (F ≃ₗ[ZMod 2] F) := Finite.of_injective
    (fun e : F ≃ₗ[ZMod 2] F => (e : F → F)) DFunLike.coe_injective
  let : Finite (M ≃ₗ[ZMod 2] M) := Finite.of_injective
    (fun e : M ≃ₗ[ZMod 2] M => (e : M → M)) DFunLike.coe_injective
  have hmap (b : BinaryInverters a) (x : F) : b.val x ∈ F := by
    have hx := (mem_ternaryFixed_iff a x).mp x.property
    have he : b.val (x : V) = a (a (b.val (x : V))) :=
      (congrArg b.val hx.symm).trans (inverter_apply ha b.property.2 x)
    exact (mem_ternaryFixed_iff a _).mpr
      ((congrArg a he).trans (ternary_cube_apply ha (b.val (x : V))))
  let encode (b : BinaryInverters a) : (F ≃ₗ[ZMod 2] F) ×
      BinaryInverters (ternaryMovingRotation a ha) :=
    (binaryRestrict F b.val (hmap b),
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
    have hy' : b.val y = c.val y := congrArg (fun p => ((p.1 ⟨y, hy⟩ : F) : V)) h
    have hz' : b.val z = c.val z := congrArg (fun p => ((p.2.val ⟨z, hz⟩ : M) : V)) h
    rw [map_add, map_add, hy', hz']
  have hc := Nat.card_le_card_of_injective encode hinj
  rwa [Nat.card_prod, Higman.binaryLinearAut_card] at hc

private theorem card_binary_moving_inverters_le_gauss
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (k : ℕ) (hk : 0 < k)
    (hm : Module.finrank (ZMod 2) (ternaryMoving a) = 2 * k) :
    Nat.card (BinaryInverters (ternaryMovingRotation a ha)) ≤ Higman.gaussCard (2 * k) k := by
  let M := ternaryMoving a
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  calc
    _ ≤ Nat.card (Higman.DimSubspace M k) := by
      exact (card_binary_inverters_le_moved_subspaces
        (ternaryMovingRotation_cube a ha) (ternaryMovingRotation_free a ha) hk hm).trans
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    _ = _ := by rw [Higman.card_dimSubspace_eq_gaussCard, hm]

private theorem rank_seven_eight_inverter_exponent_arithmetic (r d k : ℕ)
    (hr0 : 7 ≤ r) (hr : r ≤ 8) (hd : d ≤ 4) (hk0 : 0 < k) (hk : k ≤ 4)
    (hadd : d + 2 * k = r) :
    Higman.glCard d * Higman.gaussCard (2 * k) k ≤ if r = 7 then 5880 else 705600 := by
  have h : ∀ (r : Fin 9) (d k : Fin 5), 7 ≤ r.val → 0 < k.val →
      d.val + 2 * k.val = r.val →
      Higman.glCard d.val * Higman.gaussCard (2 * k.val) k.val ≤
        if r.val = 7 then 5880 else 705600 := by
    intro r d k hr hk hadd
    have hkd : k.val ≤ 2 * k.val := by omega
    rw [Higman.gaussCard_eq_product_div hkd]
    revert r d k
    decide +kernel
  exact h ⟨r, by omega⟩ ⟨d, by omega⟩ ⟨k, by omega⟩ hr0 hk0 hadd

/-- Frattini inverter counts for order-256 kernels of ranks seven and eight. -/
theorem card_order_two_fifty_six_high_rank_inverters_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 256) (hR : 7 ≤ Group.rank N) (a : MulAut N)
    (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ 16) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤
      if Group.rank N = 7 then 5880 * 128 else 705600 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let r := Group.rank N
  let Q := N ⧸ frattini N
  let V := Fin r → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hr : r ≤ 8 := rank_le_of_card_two_pow N (a := 8) hN
  change 7 ≤ r at hR
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change (binaryMulAutLinearEquiv V (MulAut.congr e (f a))) ^ 3 = 1
    rw [← map_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, map_one]
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let m := Module.finrank (ZMod 2) (ternaryMoving α)
  have hsplit := ternaryFixed_finrank_add_moving α hα
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsplit
  change d + m = r at hsplit
  have hfcard := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfcard
  have hfl := (card_frattini_fixed_le hp a ha).trans hF
  change Nat.card {x : Q // u x = x} ≤ 16 at hfl
  rw [hfcard, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hfl
  have hd : d ≤ 4 := by
    by_contra! hn
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ d by omega)
    change 2 ^ d ≤ 16 at hfl
    omega
  have hmod := binary_card_mod_three_of_fixed_free (ternaryMovingRotation α hα)
    (ternaryMovingRotation_cube α hα) (ternaryMovingRotation_free α hα)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hmod
  change 2 ^ m % 3 = 1 at hmod
  have hm : m = 4 ∨ m = 6 ∨ m = 8 := by
    have hTest : ∀ j : Fin 9, 3 ≤ j.val → 2 ^ j.val % 3 = 1 →
      j.val = 4 ∨ j.val = 6 ∨ j.val = 8 := by decide +kernel
    have hmlo : 3 ≤ m := by omega
    let j : Fin 9 := ⟨m, by omega⟩
    exact hTest j hmlo hmod
  obtain ⟨k, hk0, hk, hk'⟩ : ∃ k : ℕ, 0 < k ∧ k ≤ 4 ∧ m = 2 * k := by
    rcases hm with hm | hm | hm
    · exact ⟨2, by decide, by decide, hm⟩
    · exact ⟨3, by decide, by decide, hm⟩
    · exact ⟨4, by decide, by decide, hm⟩
  have hL := (card_binary_inverters_le_fixed_mul_moving α hα).trans (Nat.mul_le_mul_left _
    (card_binary_moving_inverters_le_gauss α hα k hk0 hk'))
  have hcap := hL.trans (rank_seven_eight_inverter_exponent_arithmetic r d k hR hr hd hk0 hk (by omega))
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
  have hdiv := card_ker_frattiniQuotientMulAut_dvd N
  have hΦ := (frattini N).card_eq_card_quotient_mul_card_subgroup
  rw [card_frattini_quotient_two_pow_rank hp, hN] at hΦ
  have hsize : Nat.card (frattini N) = 2 ^ (8 - r) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    rw [← hΦ, ← pow_add, Nat.add_sub_of_le hr]
    decide
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  have hΦpos : 0 < Nat.card (frattini N) := Nat.card_pos
  have hK : Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤
      Nat.card (frattini N) ^ r :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (Nat.le_of_dvd (pow_pos hΦpos _) hdiv)
  apply hb.trans
  apply (Nat.mul_le_mul hcap hK).trans
  change _ ≤ if r = 7 then 5880 * 128 else 705600
  rcases (show r = 7 ∨ r = 8 by omega) with h | h <;> rw [hsize, h] <;> decide

end Erdos1160

/-- info: 'Erdos1160.card_order_two_fifty_six_high_rank_inverters_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order_two_fifty_six_high_rank_inverters_le
