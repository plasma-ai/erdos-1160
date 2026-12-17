module

public import Erdos1160.Definitions
public import Erdos1160.Order1404Cycle
public import Mathlib.GroupTheory.Sylow

import Erdos1160.SylowCore

/-!
# Marking the faithful Sylow action at order 1404
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

/-- In the degree-twenty-seven case, a Sylow thirteen subgroup has normalizer of order 52. -/
theorem card_order1404SylowNormalizer (G : FiniteGrp.{0}) (hG : Nat.card G = 1404)
    (hcount : Nat.card (Sylow 13 G) = 27) (P : Sylow 13 G) :
    Nat.card (normalizer (P : Set G)) = 52 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hcount, hG] at h
  omega

/-- A faithful Sylow action can be marked with the chosen pair of thirteen-cycles. -/
theorem exists_order1404_marked_action (G : FiniteGrp.{0}) (hG : Nat.card G = 1404)
    (hcount : Nat.card (Sylow 13 G) = 27)
    (hinj : Function.Injective (MulAction.toPermHom G (Sylow 13 G))) (P : Sylow 13 G) :
    ∃ f : G →* Order1404Ambient, Function.Injective f ∧
      (P : Subgroup G).map f = order1404CycleSubgroup ∧
      (∀ a b : Fin 27, ∃ g : G, f g a = b) ∧
      (∀ g : G, f g 26 = 26 ↔ g ∈ normalizer (P : Set G)) := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hP : Nat.card P = 13 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 108) hG (by decide)).1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 13 (by rw [hP])
  have hz' : orderOf (z : G) = 13 := (Subgroup.orderOf_coe z).trans hz
  have hgen : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP]
  have hzfix (Q : Sylow 13 G) : (z : G) • Q = Q ↔ Q = P := by
    constructor
    · intro h
      have hPnorm : (P : Subgroup G) ≤ normalizer (Q : Set G) := by
        rw [← hgen]
        exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp h)
      have hPQ := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_eq_left.mpr hPnorm, eq_comm, inf_eq_left] at hPQ
      exact Sylow.ext (P.is_maximal' Q.isPGroup' hPQ)
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer z.property)
  let u := MulAction.toPermHom G (Sylow 13 G)
  let e : Sylow 13 G ≃ Fin 27 := (Finite.equivFin (Sylow 13 G)).trans (finCongr hcount)
  let v := e.permCongrHom.toMonoidHom.comp u
  have hv : Function.Injective v := e.permCongrHom.injective.comp hinj
  have hvord : orderOf (v z) = 13 := (orderOf_injective v hv (z : G)).trans hz'
  have hvfix (a : Fin 27) : (v z) a = a ↔ a = e P := by
    obtain ⟨Q, rfl⟩ := e.surjective a
    have hact : v z (e Q) = e ((z : G) • Q) := by
      change (e.permCongr (u z)) (e Q) = _
      simp [u]
    rw [hact]
    simp only [e.injective.eq_iff, hzfix]
  have htype : (v z).cycleType = order1404Cycle.cycleType :=
    (cycleType_order_thirteen_unique_fixed _ hvord (e P) hvfix).trans order1404Cycle_cycleType.symm
  obtain ⟨c, hc⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr htype)
  let e' := e.trans c
  let f := e'.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e'.permCongrHom.injective.comp hinj
  have hfz : f z = order1404Cycle := hc
  have haction (x : G) (Q : Sylow 13 G) : f x (e' Q) = e' (x • Q) := by
    change (e'.permCongr (u x)) (e' Q) = _
    simp [u]
  have hfix : e' P = 26 := by
    apply (order1404Cycle_fixed _).mp
    rw [← hfz, haction, (hzfix P).mpr rfl]
  have hfP : (P : Subgroup G).map f = order1404CycleSubgroup := by
    rw [← hgen, MonoidHom.map_zpowers, hfz]
    rfl
  refine ⟨f, hf, hfP, ?_, ?_⟩
  · intro a b
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e'.symm a) (e'.symm b)
    refine ⟨g, ?_⟩
    rw [← e'.apply_symm_apply a, haction, hg, e'.apply_symm_apply]
  · intro g
    rw [← hfix, haction, e'.injective.eq_iff]
    exact Sylow.smul_eq_iff_mem_normalizer

end Erdos1160
