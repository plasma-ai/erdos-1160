module

public import Erdos1160.Order1512Sylow
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Option

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Coordinates for the faithful Sylow seven action at order 1512
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- A marked point and five copies of the regular seven-point action. -/
abbrev Order1512Points := Option (Fin 5 × ZMod 7)

/-- Simultaneous translation on the five seven-point cycles. -/
def order1512SevenShift : Perm Order1512Points :=
  (Equiv.prodCongr (Equiv.refl (Fin 5)) (Equiv.addRight (1 : ZMod 7))).optionCongr

@[simp]
theorem order1512SevenShift_none : order1512SevenShift none = none := rfl

@[simp]
theorem order1512SevenShift_some (i : Fin 5) (x : ZMod 7) :
    order1512SevenShift (some (i, x)) = some (i, x + 1) := rfl

/-- The simultaneous translation has order seven. -/
theorem order1512SevenShift_order : orderOf order1512SevenShift = 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

/-- The marked point is the unique fixed point of the simultaneous translation. -/
theorem order1512SevenShift_fixed (x : Order1512Points) :
    order1512SevenShift x = x ↔ x = none := by
  have h : ∀ y : Order1512Points, order1512SevenShift y = y ↔ y = none := by decide +kernel
  exact h x

private theorem card_order1512Points : Nat.card Order1512Points = 36 := by
  change Nat.card (Option (Fin 5 × ZMod 7)) = 36
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card]

private theorem cycleType_order_seven_unique_fixed (z : Perm Order1512Points)
    (hz : orderOf z = 7) (a : Order1512Points) (hfix : ∀ x, z x = x ↔ x = a) :
    z.cycleType = Multiset.replicate 5 7 := by
  have hpart (n : ℕ) (hn : n ∈ z.cycleType) : n = 7 := by
    have hd : n ∣ 7 := hz ▸ Perm.dvd_of_mem_cycleType hn
    exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd).resolve_left
      (Perm.one_lt_of_mem_cycleType hn).ne'
  have hrep := Multiset.eq_replicate_card.mpr hpart
  have hc : Nat.card (Function.fixedPoints z) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨a, (hfix a).mpr rfl⟩, fun x => Subtype.ext ?_⟩
    exact (hfix x.val).mp x.property
  have hsum : z.cycleType.sum = z.cycleType.card * 7 := by
    calc
      _ = (Multiset.replicate z.cycleType.card 7).sum := congrArg Multiset.sum hrep
      _ = _ := by simp [Multiset.sum_replicate]
  have hpoints : Fintype.card Order1512Points = 36 :=
    Fintype.card_eq_nat_card.trans card_order1512Points
  have h := Perm.card_fixedPoints z
  rw [← Nat.card_eq_fintype_card, hc, hpoints, hsum] at h
  have ht : z.cycleType.card = 5 := by omega
  simpa only [ht] using hrep

/-- A generator of the marked Sylow subgroup acts as the simultaneous translation. -/
theorem exists_order1512_seven_coordinates (G : FiniteGrp.{0}) [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 1512) (hcount : Nat.card (Sylow 7 G) = 36)
    (hinj : Function.Injective (MulAction.toPermHom G (Sylow 7 G))) (P : Sylow 7 G) :
    ∃ z : G, z ∈ (P : Subgroup G) ∧ orderOf z = 7 ∧
      ∃ e : Sylow 7 G ≃ Order1512Points, e P = none ∧
        ∀ Q, e (z • Q) = order1512SevenShift (e Q) := by
  classical
  have hP := order1512_sylow_seven_card hG P
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  have hz' : orderOf (z : G) = 7 := (Subgroup.orderOf_coe z).trans hz
  have hgen : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP]
  have hzfix (Q : Sylow 7 G) : (z : G) • Q = Q ↔ Q = P := by
    constructor
    · intro h
      apply order1512_fixed_sylow_seven_eq hG P Q
      intro p
      have hp : (p : G) ∈ zpowers (z : G) := by
        rw [hgen]
        exact p.property
      exact smul_eq_self_of_mem_zpowers hp h
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer z.property)
  let u := MulAction.toPermHom G (Sylow 7 G)
  let e : Sylow 7 G ≃ Order1512Points :=
    ((Finite.equivFin (Sylow 7 G)).trans (finCongr (hcount.trans card_order1512Points.symm))).trans
      (Finite.equivFin Order1512Points).symm
  let v := e.permCongrHom.toMonoidHom.comp u
  have hv : Function.Injective v := e.permCongrHom.injective.comp hinj
  have hvord : orderOf (v z) = 7 := (orderOf_injective v hv (z : G)).trans hz'
  have hvfix (a : Order1512Points) : (v z) a = a ↔ a = e P := by
    obtain ⟨Q, rfl⟩ := e.surjective a
    have hact : v z (e Q) = e ((z : G) • Q) := by
      change (e.permCongr (u z)) (e Q) = _
      simp [u]
    rw [hact]
    simp only [e.injective.eq_iff, hzfix]
  have htype : (v z).cycleType = order1512SevenShift.cycleType := by
    rw [cycleType_order_seven_unique_fixed _ hvord (e P) hvfix,
      cycleType_order_seven_unique_fixed _ order1512SevenShift_order none order1512SevenShift_fixed]
  obtain ⟨c, hc⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr htype)
  let e' := e.trans c
  let f := e'.permCongrHom.toMonoidHom.comp u
  have hfz : f z = order1512SevenShift := hc
  have haction (x : G) (Q : Sylow 7 G) : f x (e' Q) = e' (x • Q) := by
    change (e'.permCongr (u x)) (e' Q) = _
    simp [u]
  refine ⟨z, z.property, hz', e', ?_, ?_⟩
  · apply (order1512SevenShift_fixed _).mp
    rw [← hfz, haction, (hzfix P).mpr rfl]
  · intro Q
    rw [← hfz, haction]

end Erdos1160
