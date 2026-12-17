module

public import Erdos1160.OrderThirtyTwoFrattiniInverters
import Erdos1160.BinaryFourInvolutionTransport
import all Erdos1160.HigmanFixedSpaceStabilizer
import all Erdos1160.BinaryTernaryInverterSplit
import all Erdos1160.BinaryTernaryMovingDimensions

/-!
# Frattini reflection counts for a rotation fixing sixteen elements

In a binary kernel of order 256, sixteen rotation-fixed elements force
the rotation to move two or four dimensions of the Frattini quotient.
-/

@[expose] public section

namespace Erdos1160

private def fixedInvolutionCap (d : ℕ) : ℕ := if d = 4 then 1099 else Higman.glCard d

private theorem card_binary_inverters_le_fixed_mul_moving
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) :
    Nat.card (BinaryInverters a) ≤
      fixedInvolutionCap (Module.finrank (ZMod 2) (ternaryFixed a)) *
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
  apply hc.trans (Nat.mul_le_mul_right _ ?_)
  change Nat.card I ≤ if Module.finrank (ZMod 2) F = 4 then 1099
    else Higman.glCard (Module.finrank (ZMod 2) F)
  by_cases h : Module.finrank (ZMod 2) F = 4
  · rw [ite_eq_left h]
    exact card_binary_involutions_finrank_four_le h
  · rw [ite_eq_right h]
    have hi : Nat.card I ≤ Nat.card (F ≃ₗ[ZMod 2] F) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rwa [Higman.binaryLinearAut_card] at hi

private theorem ternary_moving_finrank_eq_two_or_four_of_moving_le
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (hne : a ≠ 1)
    (hmoving : Module.finrank (ZMod 2) (ternaryMoving a) ≤ 4) :
    Module.finrank (ZMod 2) (ternaryMoving a) = 2 ∨
      Module.finrank (ZMod 2) (ternaryMoving a) = 4 := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let W := ternaryMoving a
  let m := Module.finrank (ZMod 2) W
  have hmod := binary_card_mod_three_of_fixed_free (ternaryMovingRotation a ha)
    (ternaryMovingRotation_cube a ha) (ternaryMovingRotation_free a ha)
  have hpow : Nat.card W = 2 ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  change Nat.card W % 3 = 1 at hmod
  rw [hpow] at hmod
  have hm₀ : m ≠ 0 := by
    intro hm
    have hW : W = ⊥ := Submodule.finrank_eq_zero.mp hm
    have hF : ternaryFixed a = ⊤ := by
      simpa only [show ternaryMoving a = ⊥ from hW, sup_bot_eq] using
        (ternaryFixed_isCompl_moving a ha).sup_eq_top
    apply hne
    apply LinearEquiv.ext
    intro x
    exact (mem_ternaryFixed_iff a x).mp (hF.symm ▸ Submodule.mem_top)
  have harith : ∀ j : Fin 5, 2 ^ j.val % 3 = 1 → j.val = 0 ∨ j.val = 2 ∨ j.val = 4 := by
    decide +kernel
  change m ≤ 4 at hmoving
  exact (harith ⟨m, by omega⟩ hmod).resolve_left hm₀

/-- The number of possible reflection actions over a rotation fixing sixteen
elements of a kernel of order 256, stratified by the kernel's rank. -/
def order256SixteenFixedInverterCap (r : ℕ) : ℕ :=
  if r = 2 then 192 else if r = 3 then 768 else if r = 4 then 7680 else
    if r = 5 then 32256 else if r = 6 then 46080 else if r = 7 then 161280 else 32970

/-- Counting reflections by the fixed and moving parts of their Frattini action
gives a finite bound at each generator rank. -/
theorem card_order256_sixteen_fixed_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (a : MulAut N)
    (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 16) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} ≤ order256SixteenFixedInverterCap (Group.rank N) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) := Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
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
  have hdim : Module.finrank (ZMod 2) V = Group.rank N := by
    simp [V, Module.finrank_fintype_fun_eq_card]
  have hquot := card_frattini_quotient_two_pow_rank hp
  have hdiv := (frattini N).card_quotient_dvd_card
  rw [hquot, show Nat.card N = 2 ^ 8 from hN] at hdiv
  have hr := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  have hΦ : Nat.card (frattini N) = 2 ^ (8 - Group.rank N) := by
    have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
    rw [show Nat.card N = 2 ^ 8 from hN, hquot] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (Group.rank N))
    rw [← h, ← pow_add, Nat.add_sub_of_le hr]
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hfcl := (card_frattini_fixed_le hp a ha).trans_eq hF
  change Nat.card {x : Q // u x = x} ≤ 16 at hfcl
  have hfd : d ≤ 4 := by
    rw [hfcpow] at hfcl
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (show _ ≤ 2 ^ 4 from hfcl)
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hfcpow, hF] at hprod
  change 16 = s * 2 ^ d at hprod
  have hsle : s ≤ 2 ^ (8 - Group.rank N) :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hΦ
  have h4pow : 2 ^ 4 ≤ 2 ^ ((8 - Group.rank N) + d) := by
    rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide, hprod]
    exact Nat.mul_le_mul_right _ hsle
  have hlow : 4 ≤ 8 - Group.rank N + d :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h4pow
  have hsplit := ternaryFixed_finrank_add_moving α hα
  rw [hdim] at hsplit
  change d + Module.finrank (ZMod 2) (ternaryMoving α) = Group.rank N at hsplit
  have hmov := ternary_moving_finrank_eq_two_or_four_of_moving_le α hα hαne (by omega)
  have hLift {k : ℕ} (hk : k = 1 ∨ k = 2)
      (hm : Module.finrank (ZMod 2) (ternaryMoving α) = 2 * k) :
      Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤
        s ^ d * (2 ^ (8 - Group.rank N)) ^ k := by
    obtain ⟨g, w, hg, hgen⟩ := exists_binary_ternary_frattini_generators hp a ha e hk hm
    have hc := card_frattini_kernel_centralizer_le_of_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin, hΦ] at hc
    exact hc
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
  let M := ternaryMoving α
  let ρ := ternaryMovingRotation α hα
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  have hρ := ternaryMovingRotation_cube α hα
  have hρfree := ternaryMovingRotation_free α hα
  have hL := card_binary_inverters_le_fixed_mul_moving α hα
  change Nat.card (BinaryInverters α) ≤ fixedInvolutionCap d * Nat.card (BinaryInverters ρ) at hL
  have hs : s = 16 / 2 ^ d := by rw [hprod, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have harith (q k : ℕ) (hq : q ≤ 4) (hk : k = 1 ∨ k = 2) :
      (fixedInvolutionCap q * (if k = 1 then 3 else 30)) *
          ((16 / 2 ^ q) ^ q * (2 ^ (8 - (q + 2 * k))) ^ k) ≤
        order256SixteenFixedInverterCap (q + 2 * k) := by
    interval_cases q <;> rcases hk with rfl | rfl <;> decide +kernel
  rcases hmov with hm | hm
  · have hK := hLift (Or.inl rfl : 1 = 1 ∨ 1 = 2) hm
    have hB := hL.trans (Nat.mul_le_mul_left _ (card_binary_inverters_le_three hρ hρfree hm))
    have hR : Group.rank N = d + 2 * 1 := by omega
    refine (Nat.mul_le_mul hB hK).trans ?_
    rw [hs, hR]
    exact harith d 1 hfd (Or.inl rfl)
  · have hK := hLift (Or.inr rfl : 2 = 1 ∨ 2 = 2) hm
    have hB := hL.trans (Nat.mul_le_mul_left _
      (card_binary_inverters_le_thirty hρ hρfree hm
        (five_le_card_invariant_binary_planes ρ hρ hρfree hm)))
    have hR : Group.rank N = d + 2 * 2 := by omega
    refine (Nat.mul_le_mul hB hK).trans ?_
    rw [hs, hR]
    exact harith d 2 hfd (Or.inr rfl)

end Erdos1160

/-- info: 'Erdos1160.card_order256_sixteen_fixed_inverters_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order256_sixteen_fixed_inverters_le
