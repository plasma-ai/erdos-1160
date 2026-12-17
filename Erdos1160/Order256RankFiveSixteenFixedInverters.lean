module

public import Erdos1160.OrderThirtyTwoFrattiniInverters
import Erdos1160.BinaryThreeSharpInvolutions
import all Erdos1160.BinaryTernaryInverterSplit

/-!
# Inverting an order-three action with three fixed Frattini dimensions

An involutive inverter restricts to square-one actions on the fixed space
and the moving plane. These restrictions determine its Frattini action.
-/

@[expose] public section

namespace Erdos1160

private theorem card_binary_inverters_fixed_three_le
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hF : Module.finrank (ZMod 2) (ternaryFixed a) = 3) :
    Nat.card (BinaryInverters a) ≤ 22 * Nat.card (BinaryInverters (ternaryMovingRotation a ha)) := by
  let F := ternaryFixed a
  let M := ternaryMoving a
  let : Finite (F ≃ₗ[ZMod 2] F) :=
    Finite.of_injective (fun e : F ≃ₗ[ZMod 2] F => (e : F → F)) DFunLike.coe_injective
  let : Finite (M ≃ₗ[ZMod 2] M) :=
    Finite.of_injective (fun e : M ≃ₗ[ZMod 2] M => (e : M → M)) DFunLike.coe_injective
  have hmap (b : BinaryInverters a) (x : F) : b.val x ∈ F := by
    have hx := (mem_ternaryFixed_iff a x).mp x.property
    have he : b.val (x : V) = a (a (b.val (x : V))) :=
      (congrArg b.val hx.symm).trans (inverter_apply ha b.property.2 x)
    exact (mem_ternaryFixed_iff a _).mpr
      ((congrArg a he).trans (ternary_cube_apply ha (b.val x)))
  let I := {e : F ≃ₗ[ZMod 2] F // e ^ 2 = 1}
  let fixed (b : BinaryInverters a) : I := ⟨binaryRestrict F b.val (hmap b), by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change b.val (b.val x) = (x : V)
    exact DFunLike.congr_fun b.property.1 (x : V)⟩
  let encode (b : BinaryInverters a) : I × BinaryInverters (ternaryMovingRotation a ha) :=
    (fixed b,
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
    have hy' : b.val y = c.val y := congrArg (fun p => ((p.1.val ⟨y, hy⟩ : F) : V)) h
    have hz' : b.val z = c.val z := congrArg (fun p => ((p.2.val ⟨z, hz⟩ : M) : V)) h
    rw [map_add, map_add, hy', hz']
  have hc := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (card_binary_involutions_finrank_three_le_22 hF))

/-- When a rotation fixes sixteen kernel elements and only two Frattini
elements, at most 4224 possible reflection actions invert it. -/
theorem card_order256_rank_five_sixteen_fixed_inverters_of_two_frattini_fixed_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 5)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 16)
    (hΦfixed : Nat.card {x : frattini N // a (x : N) = (x : N)} = 2) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} ≤ 4224 := by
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
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hF, hΦfixed, hfcpow] at hprod
  change 16 = 2 * 2 ^ d at hprod
  have hdpow : (2 : ℕ) ^ d = 8 := by omega
  have hd : d = 3 := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hdpow
  have hdim : Module.finrank (ZMod 2) V = 5 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr]
  have hm : Module.finrank (ZMod 2) (ternaryMoving α) = 2 := by
    have h := (ternaryFixed_finrank_add_moving α hα).trans hdim
    change d + Module.finrank (ZMod 2) (ternaryMoving α) = 5 at h
    omega
  obtain ⟨g, w, hg, hw⟩ := exists_binary_ternary_frattini_generators hp a ha e
    (Or.inl rfl : 1 = 1 ∨ 1 = 2) (show _ = 2 * 1 from hm)
  have hK := card_frattini_kernel_centralizer_le_of_orbit_generators a 3 g w hg hw
  rw [Nat.card_fin, Nat.card_fin, hΦ, hΦfixed] at hK
  change _ ≤ 2 ^ d * 8 ^ 1 at hK
  rw [hd] at hK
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
  let M := ternaryMoving α
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  have hI := (card_binary_inverters_fixed_three_le α hα hd).trans (Nat.mul_le_mul_left _
    (card_binary_inverters_le_three
      (ternaryMovingRotation_cube α hα) (ternaryMovingRotation_free α hα) hm))
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  exact hb.trans (Nat.mul_le_mul hI hK)

end Erdos1160

/-- info: 'Erdos1160.card_order256_rank_five_sixteen_fixed_inverters_of_two_frattini_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order256_rank_five_sixteen_fixed_inverters_of_two_frattini_fixed_le
