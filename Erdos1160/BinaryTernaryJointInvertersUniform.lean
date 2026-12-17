module

public import Erdos1160.BinaryInvolutionSum
public import Erdos1160.BinaryTernaryMovingUniform
public import Erdos1160.BinaryTernaryFrattiniLangGenerators
import Erdos1160.FrattiniCoordinates
import Erdos1160.FrattiniFixedPointLifts
import Erdos1160.FrattiniMixedLangOrbitCount
import Erdos1160.InverterKernelCount
import all Erdos1160.BinaryTernaryInverterSplit

/-!
# Uniform joint bounds for Frattini inverters

The quotient splits into fixed and moving spaces for an order-three
automorphism. The fixed dimension and half the moving dimension count
the two kinds of Frattini lift choices.
-/

@[expose] public section

namespace Erdos1160

private theorem card_binary_inverters_le_involutionSum_mul_moving
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) :
    Nat.card (BinaryInverters a) ≤
      binaryInvolutionSum (Module.finrank (ZMod 2) (ternaryFixed a)) *
        Nat.card (BinaryInverters (ternaryMovingRotation a ha)) := by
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
  let I := {e : F ≃ₗ[ZMod 2] F // Function.Involutive e}
  let fixed (b : BinaryInverters a) : I := ⟨binaryRestrict F b.val (hmap b), by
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
  have hI : Nat.card I ≤ binaryInvolutionSum (Module.finrank (ZMod 2) F) :=
    card_binary_involutive_linear_equiv_le_involutionSum
  exact hc.trans (Nat.mul_le_mul_right _ hI)

/-- The joint inverter and fixed-point count is bounded by the fixed
dimension `d`, half the moving dimension `k`, and the exponent `j` of
the fixed subgroup in the Frattini subgroup. -/
theorem card_binary_joint_inverters_le_profile_with_fixed_points {n : ℕ} {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 2 ^ n) (a : MulAut N) (ha : orderOf a = 3) :
    ∃ d j k : ℕ, d + 2 * k = Group.rank N ∧ j ≤ n - Group.rank N ∧ 0 < k ∧
      Nat.card {x : N ⧸ frattini N // frattiniQuotientMulAut N a x = x} = 2 ^ d ∧
      Nat.card {x : frattini N // a (x : N) = (x : N)} = 2 ^ j ∧
      Nat.card {x : N // a x = x} = 2 ^ j * 2 ^ d ∧
      Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
        b * a = a⁻¹ * b} * Nat.card {x : N // a x = x} ≤
          binaryInvolutionSum d * Higman.gaussProduct (2 * k) k *
            ((2 ^ j) ^ d * (2 ^ (n - Group.rank N) / 2 ^ j) ^ k) * (2 ^ j * 2 ^ d) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := n) hN
  have hune : u ≠ 1 := by
    intro hu
    let x : f.ker := ⟨a, hu⟩
    have hx : orderOf x = 3 := (Subgroup.orderOf_coe x).symm.trans ha
    have hxne : x ≠ 1 := by
      intro he
      simp [he] at hx
    have hd := (isPGroup_ker_frattiniQuotientMulAut N hp).dvd_orderOf hxne
    rw [hx] at hd
    exact (by decide : ¬ 2 ∣ 3) hd
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change (binaryMulAutLinearEquiv V (MulAut.congr e (f a))) ^ 3 = 1
    rw [← map_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, map_one]
  have hαne : α ≠ 1 := by
    intro h
    apply hune
    have hA : A = 1 := (binaryMulAutLinearEquiv V).injective
      (h.trans (map_one (binaryMulAutLinearEquiv V)).symm)
    exact (MulAut.congr e).injective (hA.trans (map_one (MulAut.congr e)).symm)
  have hdim : Module.finrank (ZMod 2) V = Group.rank N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hQ := card_frattini_quotient_two_pow_rank hp
  have hdiv := (frattini N).card_quotient_dvd_card
  rw [hQ, hN] at hdiv
  have hr := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  have hΦ : Nat.card (frattini N) = 2 ^ (n - Group.rank N) := by
    have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
    rw [hN, hQ] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (Group.rank N))
    rw [← h, ← pow_add, Nat.add_sub_of_le hr]
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let M := ternaryMoving α
  let m := Module.finrank (ZMod 2) M
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hfc : Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) := by
    apply Nat.card_congr ((e.toEquiv.trans Multiplicative.toAdd).subtypeEquiv ?_)
    intro x
    rw [mem_ternaryFixed_iff]
    change u x = x ↔ (e (u (e.symm (e x)))).toAdd = (e x).toAdd
    rw [e.symm_apply_apply, Multiplicative.toAdd.injective.eq_iff, e.injective.eq_iff]
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hfcpow] at hprod
  change Nat.card {x : N // a x = x} = s * 2 ^ d at hprod
  have hsplit := (ternaryFixed_finrank_add_moving α hα).trans hdim
  change d + m = Group.rank N at hsplit
  obtain ⟨k, hk, hm⟩ := moving_finrank_eq_two_mul α hα hαne
  change m = 2 * k at hm
  let J := (frattiniSubgroupAut N a).toMonoidHom.eqLocus (MonoidHom.id (frattini N))
  have hs' : Nat.card {x : frattini N // frattiniSubgroupAut N a x = x} = s := by
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    exact ⟨congrArg Subtype.val, fun he => Subtype.ext he⟩
  have hsdvd : s ∣ 2 ^ (n - Group.rank N) := by
    have h := Subgroup.card_subgroup_dvd_card J
    change Nat.card {x : frattini N // frattiniSubgroupAut N a x = x} ∣ Nat.card (frattini N) at h
    rwa [hs', hΦ] at h
  obtain ⟨j, hj, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hsdvd
  let q := Nat.card (Set.range (automorphismDisplacement (frattiniSubgroupAut N a)))
  have hq : q * s = 2 ^ (n - Group.rank N) := by
    have h := card_automorphismDisplacement_range_mul_fixed (frattiniSubgroupAut N a)
    rw [hs', hΦ] at h
    exact h
  have hq' : q = 2 ^ (n - Group.rank N) / 2 ^ j := by
    rw [← hq, hs, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hK : Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤ s ^ d * q ^ k := by
    obtain ⟨g, w, hg, hgen⟩ := exists_binary_ternary_frattini_lang_generators_of_moving_finrank hp a ha e hm
    have hc := card_frattini_kernel_centralizer_le_of_fixed_and_lang_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin] at hc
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
  have hM := card_binary_inverters_le_gaussProduct (ternaryMovingRotation_cube α hα)
    (ternaryMovingRotation_free α hα) hm
  have hB := (card_binary_inverters_le_involutionSum_mul_moving α hα).trans
    (Nat.mul_le_mul_left _ hM)
  have hdim' : d + 2 * k = Group.rank N := by omega
  refine ⟨d, j, k, hdim', hj, hk, hfcpow, hs, hprod.trans (by rw [hs]), ?_⟩
  have h := Nat.mul_le_mul_right (Nat.card {x : N // a x = x})
    (hb.trans (Nat.mul_le_mul hB hK))
  simpa only [hprod, hs, hq'] using h

/-- The joint inverter and fixed-point count in terms of the dimensions
of the fixed and moving parts of the Frattini action. -/
theorem card_binary_joint_inverters_le_profile {n : ℕ} {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 2 ^ n) (a : MulAut N) (ha : orderOf a = 3) :
    ∃ d j k : ℕ, d + 2 * k = Group.rank N ∧ j ≤ n - Group.rank N ∧ 0 < k ∧
      Nat.card {x : N // a x = x} = 2 ^ j * 2 ^ d ∧
      Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
        b * a = a⁻¹ * b} * Nat.card {x : N // a x = x} ≤
          binaryInvolutionSum d * Higman.gaussProduct (2 * k) k *
            ((2 ^ j) ^ d * (2 ^ (n - Group.rank N) / 2 ^ j) ^ k) * (2 ^ j * 2 ^ d) := by
  obtain ⟨d, j, k, hd, hj, hk, _, _, hfixed, hcount⟩ :=
    card_binary_joint_inverters_le_profile_with_fixed_points hN a ha
  exact ⟨d, j, k, hd, hj, hk, hfixed, hcount⟩

end Erdos1160

/-- info: 'Erdos1160.card_binary_joint_inverters_le_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_joint_inverters_le_profile
