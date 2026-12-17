module

public import Erdos1160.OrderFourHundredThirtyTwoNormalTwentySeven
public import Erdos1160.NormalPrime
import all Erdos1160.OrderTwentySevenStructure
import Erdos1160.AbelianOrderTwentySeven
import Erdos1160.SylowCore
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# An invariant subgroup of order three in a normal Sylow subgroup of order 27
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

namespace Erdos1160

private theorem card_cubes_range_eq_of_finset
    {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A] (k : ℕ) :
    Nat.card (powMonoidHom (α := A) k).range = (Finset.univ.image fun a : A => a ^ k).card := by
  let s := Finset.univ.image fun a : A => a ^ k
  have he : ((powMonoidHom (α := A) k).range : Set A) = ↑s := by
    ext a
    simp [s]
  change Nat.card ↥((powMonoidHom (α := A) k).range : Set A) = s.card
  rw [Nat.card_coe_set_eq, he, Set.ncard_coe_finset]

private theorem card_power_range_congr {A B : Type*} [CommGroup A] [CommGroup B]
    (e : A ≃* B) (k : ℕ) :
    Nat.card (powMonoidHom (α := A) k).range = Nat.card (powMonoidHom (α := B) k).range :=
  (Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective).symm.trans
    (congrArg (fun K : Subgroup B => Nat.card K) (e.map_range_powMonoidHom k))

private theorem power_range_characteristic {A : Type*} [CommGroup A] (k : ℕ) :
    (powMonoidHom (α := A) k).range.Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun e => e.map_range_powMonoidHom k

private theorem has_normal_three_of_characteristic (G : FiniteGrp.{0}) (N : Subgroup G)
    [N.Normal] (K : Subgroup N) [K.Characteristic] (h : Nat.card K = 3) :
    HasNormalThree G :=
  ⟨K.map N.subtype, inferInstance, (Subgroup.card_map_of_injective N.subtype_injective).trans h⟩

private theorem card_order_three_subgroups_of_elementary_twenty_seven
    {A : Type*} [CommGroup A] [Finite A] (hA : Nat.card A = 27) (hcube : ∀ x : A, x ^ 3 = 1) :
    Nat.card {K : Subgroup A // Nat.card K = 3} = 13 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let V := Additive A
  let : Module (ZMod 3) V := AddCommGroup.zmodModule fun x =>
    Additive.toMul.injective (hcube x.toMul)
  let : Module.Finite (ZMod 3) V := Module.Finite.of_finite
  let e : Subgroup A ≃o Submodule (ZMod 3) V :=
    Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule 3)
  have he (K : Subgroup A) : Nat.card K = 3 ↔ Module.finrank (ZMod 3) (e K) = 1 := by
    have hc : Nat.card K = 3 ^ Module.finrank (ZMod 3) (e K) := by
      change Nat.card (e K) = _
      rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod]
    rw [hc]
    change 3 ^ Module.finrank (ZMod 3) (e K) = 3 ^ 1 ↔ _
    exact (Nat.pow_right_injective Nat.prime_three.one_lt).eq_iff
  calc
    _ = Nat.card {W : Submodule (ZMod 3) V // Module.finrank (ZMod 3) W = 1} :=
      Nat.card_congr (e.toEquiv.subtypeEquiv he)
    _ = Nat.card (Projectivization (ZMod 3) V) :=
      Nat.card_congr (Projectivization.equivSubmodule (ZMod 3) V).symm
    _ = 13 := by
      rw [Projectivization.card'', Nat.card_zmod, show Nat.card V = 27 from hA]

private theorem has_normal_three_of_elementary_twenty_seven
    (G : FiniteGrp.{0}) {b : ℕ} (hG : Nat.card G = 2 ^ b * 27) (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 27) (hcomm : IsMulCommutative N) (hcube : ∀ x : N, x ^ 3 = 1) : HasNormalThree G := by
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := hcomm.is_comm.comm }
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hP : Nat.card P = 2 ^ b :=
    (sylow_card_index_of_card_eq_prime_pow_mul P hG (by decide)).1
  let a := (MulAut.conjNormal (H := N)).comp P.toSubgroup.subtype
  let : MulDistribMulAction P N := MulDistribMulAction.compHom N a
  let L := {K : Subgroup N // Nat.card K = 3}
  let : MulAction P L := {
    smul := fun p K => ⟨p • K.val,
      (Subgroup.card_map_of_injective (MulAction.injective p)).trans K.property⟩
    one_smul := fun K => Subtype.ext (one_smul P K.val)
    mul_smul := fun p q K => Subtype.ext (mul_smul p q K.val) }
  have hL : Nat.card L = 13 := card_order_three_subgroups_of_elementary_twenty_seven hN hcube
  obtain ⟨K, hK⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card L (by rw [hL]; decide)
  let A := K.val.map N.subtype
  have hPin : (P : Subgroup G) ≤ Subgroup.normalizer (A : Set G) := by
    intro p hp
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    have hstable : (⟨p, hp⟩ : P) • K.val = K.val :=
      congrArg Subtype.val (MulAction.mem_fixedPoints.mp hK ⟨p, hp⟩)
    change K.val.map (a ⟨p, hp⟩).toMonoidHom = K.val at hstable
    change (K.val.map N.subtype).map (MulAut.conj p).toMonoidHom = K.val.map N.subtype
    calc
      _ = (K.val.map (a ⟨p, hp⟩).toMonoidHom).map N.subtype := by
        rw [Subgroup.map_map, Subgroup.map_map]
        rfl
      _ = _ := by rw [hstable]
  have hNin : N ≤ Subgroup.normalizer (A : Set G) := by
    apply le_trans _ (Subgroup.centralizer_le_normalizer _)
    intro n hn
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨x, _, rfl⟩
    exact congrArg Subtype.val (mul_comm x (⟨n, hn⟩ : N))
  have hnorm : A.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply Subgroup.eq_top_of_le_card
    rw [hG]
    have hcop : (2 ^ b).Coprime 27 := (by decide : Nat.Coprime 2 27).pow_left b
    rw [← hcop.lcm_eq_mul]
    exact Nat.le_of_dvd Nat.card_pos (Nat.lcm_dvd
      (hP ▸ Subgroup.card_dvd_of_le hPin) (hN ▸ Subgroup.card_dvd_of_le hNin))
  exact ⟨A, hnorm, (Subgroup.card_map_of_injective N.subtype_injective).trans K.property⟩

/-- A normal subgroup of order 27 and power-of-two index contains an ambient normal subgroup of order three. -/
theorem normal_three_of_normal_twenty_seven_of_card_two_pow_mul (G : FiniteGrp.{0}) {a : ℕ}
    (hG : Nat.card G = 2 ^ a * 27)
    (h : HasNormalOrderTwentySeven G) : HasNormalThree G := by
  obtain ⟨N, hnorm, hN⟩ := h
  let : N.Normal := hnorm
  by_cases hc : IsMulCommutative N
  · let : CommGroup N := { (inferInstance : Group N) with mul_comm := hc.is_comm.comm }
    rcases abelian_order_twenty_seven_models (FiniteGrp.of N) hN hc.is_comm.comm with hcyclic | hmixed | helem
    · obtain ⟨e⟩ := hcyclic
      let e' : N ≃* Multiplicative (ZMod 27) := e
      let K := (powMonoidHom (α := N) 9).range
      let : K.Characteristic := power_range_characteristic 9
      apply has_normal_three_of_characteristic G N K
      change Nat.card (powMonoidHom (α := N) 9).range = 3
      refine (card_power_range_congr e' 9).trans ?_
      rw [card_cubes_range_eq_of_finset]
      decide +kernel
    · obtain ⟨e⟩ := hmixed
      let e' : N ≃* Multiplicative (ZMod 9) × Multiplicative (ZMod 3) := e
      let K := (powMonoidHom (α := N) 3).range
      let : K.Characteristic := power_range_characteristic 3
      apply has_normal_three_of_characteristic G N K
      change Nat.card (powMonoidHom (α := N) 3).range = 3
      refine (card_power_range_congr e' 3).trans ?_
      rw [card_cubes_range_eq_of_finset]
      decide +kernel
    · obtain ⟨e⟩ := helem
      let e' : N ≃* (Fin 3 → Multiplicative (ZMod 3)) := e
      apply has_normal_three_of_elementary_twenty_seven G hG N hN hc
      intro x
      apply e'.injective
      rw [map_pow, map_one]
      funext i
      have hi := pow_card_eq_one' (x := e' x i)
      rw [show Nat.card (Multiplicative (ZMod 3)) = 3 from Nat.card_zmod 3] at hi
      exact hi
  · let C := Subgroup.center N
    exact ⟨C.map N.subtype, inferInstance,
      (Subgroup.card_map_of_injective N.subtype_injective).trans (center_card_of_noncommutative hN hc)⟩

/-- A normal subgroup of order 27 in an order-432 group contains a normal subgroup of order three. -/
theorem normal_three_of_normal_twenty_seven_order432 (G : FiniteGrp.{0}) (hG : Nat.card G = 432)
    (h : HasNormalOrderTwentySeven G) : HasNormalThree G :=
  normal_three_of_normal_twenty_seven_of_card_two_pow_mul G (a := 4) hG h

end Erdos1160

/--
info: 'Erdos1160.normal_three_of_normal_twenty_seven_order432' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_of_normal_twenty_seven_order432

/--
info: 'Erdos1160.normal_three_of_normal_twenty_seven_of_card_two_pow_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_of_normal_twenty_seven_of_card_two_pow_mul
