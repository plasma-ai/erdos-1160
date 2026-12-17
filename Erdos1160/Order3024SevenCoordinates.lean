module

public import Erdos1160.Order3024Sylow
public import Erdos1160.Order1512SevenCoordinates
import all Erdos1160.Order1512SevenCoordinates

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- A generator of the marked Sylow subgroup acts as the simultaneous translation. -/
theorem exists_order3024_seven_coordinates (G : FiniteGrp.{0}) [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 3024) (hcount : Nat.card (Sylow 7 G) = 36)
    (hinj : Function.Injective (MulAction.toPermHom G (Sylow 7 G))) (P : Sylow 7 G) :
    ∃ z : G, z ∈ (P : Subgroup G) ∧ orderOf z = 7 ∧
      ∃ e : Sylow 7 G ≃ Order1512Points, e P = none ∧
        ∀ Q, e (z • Q) = order1512SevenShift (e Q) := by
  classical
  have hP := order3024_sylow_seven_card hG P
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  have hz' : orderOf (z : G) = 7 := (Subgroup.orderOf_coe z).trans hz
  have hgen : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP]
  have hzfix (Q : Sylow 7 G) : (z : G) • Q = Q ↔ Q = P := by
    constructor
    · intro h
      apply order3024_fixed_sylow_seven_eq hG P Q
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
