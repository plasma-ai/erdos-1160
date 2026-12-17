module

public import Erdos1160.FrattiniAutomorphism
import all Erdos1160.FrattiniAutomorphism
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# Lifting fixed points of a Frattini action

An order-three automorphism acts on each fixed Frattini fiber. Such a
fiber has power-of-two size, so it contains a fixed lift.
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- Each fixed point of the Frattini action of an order-three automorphism
of a finite two-group has a fixed lift. -/
theorem exists_frattini_fixed_lift {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (a : MulAut P) (ha : orderOf a = 3)
    (x : P ⧸ frattini P) (hx : frattiniQuotientMulAut P a x = x) :
    ∃ y : P, QuotientGroup.mk' (frattini P) y = x ∧ a y = y := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := Subgroup.zpowers a
  let Q := P ⧸ frattini P
  let q := QuotientGroup.mk' (frattini P)
  let X := {y : P // q y = x}
  have hA : IsPGroup 3 A := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, ha, pow_one])
  have hAx (b : A) : frattiniQuotientMulAut P (b : MulAut P) x = x := by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp b.property
    rw [← hi, map_zpow]
    exact mem_fixedBy_zpow (show x ∈ fixedBy Q (frattiniQuotientMulAut P a) from hx) i
  let : MulAction A X :=
    { smul := fun b y => ⟨(b : MulAut P) y, by
        rw [show q ((b : MulAut P) y) = frattiniQuotientMulAut P b (q y) from rfl, y.property]
        exact hAx b⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective (frattini P) x
  have hX : Nat.card X = Nat.card (frattini P) := by
    let e : X ≃ {y : P // (y : P ⧸ frattini P) = z} :=
      Equiv.subtypeEquivRight fun y => by change q y = x ↔ q y = q z; rw [hz]
    exact Nat.card_congr (e.trans (quotientFiberEquiv (frattini P) z))
  obtain ⟨b, hb⟩ := (hP.to_subgroup (frattini P)).exists_card_eq
  have hnot : ¬ 3 ∣ Nat.card X := by
    rw [hX, hb]
    exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hmod := hA.card_modEq_card_fixedPoints X
  change Nat.card X % 3 = Nat.card (fixedPoints A X) % 3 at hmod
  have hpos : 0 < Nat.card (fixedPoints A X) := Nat.pos_of_ne_zero (by
    intro h
    apply hnot
    exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa only [h, Nat.zero_mod] using hmod))
  obtain ⟨y⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨y.val, y.val.property,
    congrArg Subtype.val (y.property ⟨a, Subgroup.mem_zpowers a⟩)⟩

/-- The fixed points on the Frattini quotient have cardinality at most the
number of fixed points on the group. -/
theorem card_frattini_fixed_le {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (a : MulAut P) (ha : orderOf a = 3) :
    Nat.card {x : P ⧸ frattini P // frattiniQuotientMulAut P a x = x} ≤
      Nat.card {y : P // a y = y} := by
  let q := QuotientGroup.mk' (frattini P)
  let f (y : {y : P // a y = y}) : {x : P ⧸ frattini P // frattiniQuotientMulAut P a x = x} :=
    ⟨q y, congrArg q y.property⟩
  apply Nat.card_le_card_of_surjective f
  intro x
  obtain ⟨y, hy, hyf⟩ := exists_frattini_fixed_lift hP a ha x x.property
  exact ⟨⟨y, hyf⟩, Subtype.ext hy⟩

/-- Fixed points in the Frattini subgroup and quotient multiply to the
number of fixed points in the group. -/
theorem card_frattini_fixed_eq_mul {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (a : MulAut P) (ha : orderOf a = 3) :
    Nat.card {y : P // a y = y} =
      Nat.card {y : frattini P // a (y : P) = y} *
        Nat.card {x : P ⧸ frattini P // frattiniQuotientMulAut P a x = x} := by
  let Q := P ⧸ frattini P
  let q := QuotientGroup.mk' (frattini P)
  let F := a.toMonoidHom.eqLocus (MonoidHom.id P)
  let FQ := (frattiniQuotientMulAut P a).toMonoidHom.eqLocus (MonoidHom.id Q)
  let p : F →* FQ := (q.comp F.subtype).codRestrict FQ (fun y => congrArg q y.property)
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, hy, hyf⟩ := exists_frattini_fixed_lift hP a ha x x.property
    exact ⟨⟨y, hyf⟩, Subtype.ext hy⟩
  let e : p.ker ≃ {y : frattini P // a (y : P) = y} :=
    { toFun := fun x => ⟨⟨x.val, (QuotientGroup.eq_one_iff _).mp
          (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))⟩, x.val.property⟩
      invFun := fun y => ⟨⟨y.val, y.property⟩, MonoidHom.mem_ker.mpr
        (Subtype.ext ((QuotientGroup.eq_one_iff _).mpr y.val.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Subgroup.card_ker_mul_card_range p
  rw [MonoidHom.range_eq_top.mpr hp, Subgroup.card_top, Nat.card_congr e] at hc
  exact hc.symm

/--
info: 'Erdos1160.card_frattini_fixed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_frattini_fixed_le

/--
info: 'Erdos1160.card_frattini_fixed_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_frattini_fixed_eq_mul

end Erdos1160
