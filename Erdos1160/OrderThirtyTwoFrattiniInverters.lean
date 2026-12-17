module

public import Erdos1160.BinaryTernaryFrattiniGenerators
public import Erdos1160.FrattiniOrbitCentralizer
public import Erdos1160.BinaryTernaryMovingDimensions
public import Erdos1160.FrattiniFixedPointLifts
public import Erdos1160.FrattiniOrderTwoCentralizer
public import Erdos1160.InverterKernelCount
public import Erdos1160.FrattiniCoordinates

/-!
# Involutive Frattini reflections on kernels of order 32

A rotation with two fixed elements has fixed Frattini dimension at most
one. In ranks four and five the kernel of the Frattini action contributes
at most one lift of each linear inverter.
-/

@[expose] public section

namespace Erdos1160

/-- An order-three automorphism of a finite two-group stays nontrivial
on its Frattini quotient. -/
theorem frattini_order_three_ne_one {N : Type*} [Group N] [Finite N]
    (hN : IsPGroup 2 N) (a : MulAut N) (ha : orderOf a = 3) :
    frattiniQuotientMulAut N a ≠ 1 := by
  intro h
  let f := frattiniQuotientMulAut N
  obtain ⟨j, hj⟩ := (isPGroup_ker_frattiniQuotientMulAut N hN).exists_card_eq
  let x : f.ker := ⟨a, h⟩
  have hx : orderOf x = 3 := (Subgroup.orderOf_coe x).symm.trans ha
  have hd := orderOf_dvd_natCard x
  change Nat.card f.ker = 2 ^ j at hj
  rw [hx, hj] at hd
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

/-- Relate fixed vectors in binary coordinates to the fixed cosets. -/
theorem card_binary_frattini_fixed_eq {N V : Type*} [Group N] [AddCommGroup V] [Module (ZMod 2) V]
    (a : MulAut N) (e : (N ⧸ frattini N) ≃* Multiplicative V) :
    Nat.card {x : N ⧸ frattini N // frattiniQuotientMulAut N a x = x} =
      Nat.card (ternaryFixed (binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut N a)))) := by
  apply Nat.card_congr ((e.toEquiv.trans Multiplicative.toAdd).subtypeEquiv ?_)
  intro x
  rw [mem_ternaryFixed_iff]
  change frattiniQuotientMulAut N a x = x ↔
    (e (frattiniQuotientMulAut N a (e.symm (e x)))).toAdd = (e x).toAdd
  rw [e.symm_apply_apply, Multiplicative.toAdd.injective.eq_iff, e.injective.eq_iff]

/-- The Frattini subgroup order determined by its quotient dimension. -/
theorem card_frattini_of_order_thirty_two {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 32) : Group.rank N ≤ 5 ∧
      Nat.card (frattini N) = 2 ^ (5 - Group.rank N) := by
  have hp := IsPGroup.of_card (p := 2) (n := 5) hN
  have hQ := card_frattini_quotient_two_pow_rank hp
  have hdiv := (frattini N).card_quotient_dvd_card
  rw [hQ, show Nat.card N = 2 ^ 5 from hN] at hdiv
  have hd := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  refine ⟨hd, ?_⟩
  have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
  rw [show Nat.card N = 2 ^ 5 from hN, hQ] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (Group.rank N))
  rw [← h, ← pow_add, Nat.add_sub_of_le hd]

/-- Bounds for the inverters used for the dihedral-quotient family
at order 192. -/
theorem card_order_thirty_two_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 32) (a : MulAut N)
    (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 2) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ 30 ∧
      (Group.rank N ≤ 3 →
        Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ 24) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) := Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 5) hN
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
  obtain ⟨hd, hΦ⟩ := card_frattini_of_order_thirty_two hN
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ Module.finrank (ZMod 2) (ternaryFixed α) := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hfcl := (card_frattini_fixed_le hp a ha).trans hF.le
  change Nat.card {x : Q // u x = x} ≤ 2 at hfcl
  have hfd : Module.finrank (ZMod 2) (ternaryFixed α) ≤ 1 := by
    rw [hfcpow] at hfcl
    by_contra! h
    have htwo := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2 ≤ Module.finrank (ZMod 2) (ternaryFixed α) by omega)
    omega
  have hsplit := ternaryFixed_finrank_add_moving α hα
  rw [hdim] at hsplit
  have hmov := ternary_moving_finrank_eq_two_or_four α hα hαne (hdim.symm ▸ hd)
  have hsmall (h : Group.rank N ≤ 3) :
      Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤ 8 := by
    have hm2 : Module.finrank (ZMod 2) (ternaryMoving α) = 2 * 1 := by omega
    obtain ⟨g, w, hg, hgen⟩ :=
      exists_binary_ternary_frattini_generators hp a ha e (Or.inl rfl : 1 = 1 ∨ 1 = 2) hm2
    have hc := card_frattini_kernel_centralizer_le_of_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin, pow_one, hΦ] at hc
    have hprod := card_frattini_fixed_eq_mul hp a ha
    rw [hF, hfcpow] at hprod
    have hcases : Module.finrank (ZMod 2) (ternaryFixed α) = 0 ∨
        Module.finrank (ZMod 2) (ternaryFixed α) = 1 := by omega
    rcases hcases with hf | hf
    · have hr : Group.rank N = 2 := by omega
      rw [hf, pow_zero, one_mul, hr] at hc
      exact hc
    · have hr : Group.rank N = 3 := by omega
      rw [hf, pow_one] at hprod
      have he : Nat.card {y : frattini N // a (y : N) = y} = 1 := by omega
      rw [hf, pow_one, he, one_mul, hr] at hc
      exact hc.trans (by decide)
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
  have hlow (h : Group.rank N ≤ 3) :
      Nat.card {b : MulAut N // f b ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ 24 :=
    hb.trans (Nat.mul_le_mul
      (card_binary_inverters_le_three_of_moving_finrank α hα hfd (by omega)) (hsmall h))
  refine ⟨?_, hlow⟩
  by_cases hl : Group.rank N ≤ 3
  · exact (hlow hl).trans (by decide)
  have hhigh :
      Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤ 1 := by
    rcases (show Group.rank N = 4 ∨ Group.rank N = 5 by omega) with h | h
    · have hf0 : Module.finrank (ZMod 2) (ternaryFixed α) = 0 := by omega
      have hc1 : Nat.card {x : Q // u x = x} = 1 := by rw [hfcpow, hf0, pow_zero]
      let : Subsingleton {x : Q // u x = x} := Finite.card_le_one_iff_subsingleton.mp hc1.le
      apply card_frattini_kernel_centralizer_le_one_of_fixed_free a
        (by rw [hΦ, h]; decide)
      intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : {x : Q // u x = x})
        ⟨1, map_one u⟩)
    · have hc := card_ker_frattiniQuotientMulAut_dvd N
      rw [hΦ, h, show 5 - 5 = 0 by decide, pow_zero, one_pow] at hc
      exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
        (Nat.le_of_dvd (by decide) hc)
  exact hb.trans (Nat.mul_le_mul
    (card_binary_inverters_le_thirty_of_moving_finrank α hα hfd (by omega)) hhigh)

/--
info: 'Erdos1160.card_order_thirty_two_inverters_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_order_thirty_two_inverters_le

end Erdos1160
