module

public import Erdos1160.Order3420MarkedStabilizer
public import Erdos1160.MarkedMoverDegreeCount

import Erdos1160.Order792Sylow
import Erdos1160.SylowCore

/-!
# The faithful marked image at order 3420

Conjugating a Sylow nineteen generator to the chosen nineteen-cycle fixes
the point stabilizer. A permutation moving the marked point then
generates the full image together with this stabilizer.
-/

@[expose] public section

open CategoryTheory Equiv Subgroup MulAction

namespace Erdos1160

/-- The action on the twenty Sylow nineteen subgroups is faithful. -/
def HasFaithfulOrder3420SylowAction (G : FiniteGrp.{0}) : Prop :=
  Nat.card (Sylow 19 G) = 20 ∧ Function.Injective (MulAction.toPermHom G (Sylow 19 G))

/-- The faithful action has the fixed marked point stabilizer. -/
theorem exists_order3420_marked_image (G : FiniteGrp.{0}) (hG : Nat.card G = 3420)
    (h : HasFaithfulOrder3420SylowAction G) :
    ∃ I : Subgroup (Perm (Fin 20)), Nonempty (G ≃* I) ∧
      order3420PrimeSubgroup ≤ order3420MarkedStabilizer ∧
      order3420MarkedStabilizer ≤ normalizer (order3420PrimeSubgroup : Set (Perm (Fin 20))) ∧
      Nat.card order3420MarkedStabilizer = 171 ∧
      order3420MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 20)) order3420MarkedPoint ∧
      ∀ i : Fin 20, ∃ y ∈ I, y order3420MarkedPoint = i := by
  classical
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let P : Sylow 19 G := default
  have hP : Nat.card P = 19 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 180) hG (by decide)).1
  obtain ⟨hcount, hu⟩ := h
  let u := MulAction.toPermHom G (Sylow 19 G)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 19 (by rw [hP])
  have hz' : orderOf (z : G) = 19 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP]
  let e : Sylow 19 G ≃ Fin 20 := (Finite.equivFin (Sylow 19 G)).trans (finCongr hcount)
  let v := e.permCongrHom.toMonoidHom.comp u
  have hv : Function.Injective v := e.permCongrHom.injective.comp hu
  have hvord : orderOf (v z) = 19 := (orderOf_injective v hv (z : G)).trans hz'
  have hvcycle : (v z).IsCycle := Perm.isCycle_of_prime_order'
    (by rw [hvord]; decide) (by rw [hvord, Fintype.card_fin]; decide)
  have htype : (v z).cycleType = order3420Cycle.cycleType := by
    rw [hvcycle.cycleType, ← hvcycle.orderOf, hvord, cycleType_order3420Cycle]
  obtain ⟨c, hc⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr htype)
  let e' := e.trans c
  let f := e'.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e'.permCongrHom.injective.comp hu
  have hfz : f z = order3420Cycle := hc
  have haction (x : G) (Q : Sylow 19 G) : f x (e' Q) = e' (x • Q) := by
    change (e'.permCongr (u x)) (e' Q) = _
    simp [u]
  have hfix : e' P = order3420MarkedPoint := by
    apply (order3420Cycle_fixed_iff _).mp
    rw [← hfz, haction, Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer z.property)]
  have hfP : (P : Subgroup G).map f = order3420PrimeSubgroup := by
    rw [← hzP, MonoidHom.map_zpowers, hfz]
    rfl
  let H := normalizer (P : Set G)
  let S := H.map f
  have hC : order3420PrimeSubgroup ≤ S := hfP ▸ map_mono le_normalizer
  have hSN : S ≤ normalizer (order3420PrimeSubgroup : Set (Perm (Fin 20))) :=
    hfP ▸ le_normalizer_map f
  have hH : Nat.card H = 171 := by
    have hh := H.card_mul_index
    change Nat.card H * (normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    omega
  have hScard : Nat.card S = 171 := (Subgroup.card_map_of_injective hf).trans hH
  have hmark : order3420MarkedStabilizer = S := order3420_marked_stabilizer_eq hC hSN hScard
  have hS : S = f.range ⊓ stabilizer (Perm (Fin 20)) order3420MarkedPoint := by
    ext y
    change (∃ x ∈ H, f x = y) ↔
      (∃ x, f x = y) ∧ y order3420MarkedPoint = order3420MarkedPoint
    have hiff (x : G) : x ∈ H ↔ f x order3420MarkedPoint = order3420MarkedPoint := by
      change x ∈ normalizer (P : Set G) ↔ _
      rw [← hfix, ← Sylow.smul_eq_iff_mem_normalizer, haction]
      exact e'.injective.eq_iff.symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (hiff x).mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hiff x).mpr hx, rfl⟩
  refine ⟨f.range, ⟨MonoidHom.ofInjective hf⟩, hmark.symm ▸ hC, hmark.symm ▸ hSN,
    hmark.symm ▸ hScard, hmark.trans hS, ?_⟩
  intro i
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G P (e'.symm i)
  refine ⟨f x, ⟨x, rfl⟩, ?_⟩
  rw [← hfix, haction, hx, e'.apply_symm_apply]

/-- The marked point stabilizer and a permutation moving the marked point
to zero generate the full image. -/
theorem order3420_image_eq_sup_stabilizer {I : Subgroup (Perm (Fin 20))}
    {y : Perm (Fin 20)} (hS : order3420MarkedStabilizer =
      I ⊓ stabilizer (Perm (Fin 20)) order3420MarkedPoint)
    (hP : order3420PrimeSubgroup ≤ order3420MarkedStabilizer)
    (hy : y ∈ I) (hy0 : y order3420MarkedPoint = 0) :
    I = order3420MarkedStabilizer ⊔ zpowers y := by
  let S := order3420MarkedStabilizer
  change S = _ at hS
  have hSI : S ≤ I := hS.symm ▸ inf_le_left
  have hleft : S ≤ S ⊔ zpowers y := le_sup_left
  have hright : zpowers y ≤ S ⊔ zpowers y := le_sup_right
  apply le_antisymm ?_ (sup_le hSI (zpowers_le.mpr hy))
  intro g hg
  by_cases hfix : g order3420MarkedPoint = order3420MarkedPoint
  · exact hleft (hS.symm ▸ show g ∈ I ⊓ stabilizer (Perm (Fin 20)) order3420MarkedPoint
      from ⟨hg, hfix⟩)
  obtain ⟨k, hk⟩ := isCycle_order3420Cycle.exists_pow_eq
    (mt (order3420Cycle_fixed_iff 0).mp (by decide))
    (mt (order3420Cycle_fixed_iff (g order3420MarkedPoint)).mp hfix)
  let w := order3420Cycle ^ k * y
  have hw0 : w order3420MarkedPoint = g order3420MarkedPoint := by
    change (order3420Cycle ^ k) (y order3420MarkedPoint) = _
    rw [hy0, hk]
  have hwS : w ∈ S ⊔ zpowers y :=
    (S ⊔ zpowers y).mul_mem
      (hleft (S.pow_mem (hP (mem_zpowers order3420Cycle)) k))
      (hright (mem_zpowers y))
  have hwI := (sup_le hSI (zpowers_le.mpr hy)) hwS
  have hwg : w⁻¹ * g ∈ S := by
    rw [hS]
    refine ⟨I.mul_mem (I.inv_mem hwI) hg, ?_⟩
    change (w⁻¹ * g) order3420MarkedPoint = order3420MarkedPoint
    rw [Perm.mul_apply, ← hw0]
    exact w.symm_apply_apply _
  have h := (S ⊔ zpowers y).mul_mem hwS (hleft hwg)
  rwa [mul_inv_cancel_left] at h

/-- There are at most nineteen factorial divided by 171 faithful images. -/
theorem faithful_order3420_classes_le : gWith HasFaithfulOrder3420SylowAction 3420 ≤ 711374856192000 := by
  classical
  by_cases hex : ∃ G : FiniteGrp.{0}, Nat.card G = 3420 ∧ HasFaithfulOrder3420SylowAction G
  · obtain ⟨G, hG, h⟩ := hex
    obtain ⟨I, _, _, _, hc, hS, _⟩ := exists_order3420_marked_image G hG h
    refine gWith_le_of_marked_mover_models_of_degree (d := 19) _ order3420MarkedStabilizer
      order3420MarkedPoint 0 (hS.symm ▸ inf_le_right) hc (by decide) ?_
    intro Q hQ h
    obtain ⟨J, ⟨e⟩, hP, _, _, hJ, ht⟩ := exists_order3420_marked_image Q hQ h
    obtain ⟨y, hy, hy0⟩ := ht 0
    refine ⟨y, hy0, ⟨e.trans (MulEquiv.subgroupCongr ?_)⟩⟩
    rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure]
    exact order3420_image_eq_sup_stabilizer hJ hP hy hy0
  · have he : classesWith HasFaithfulOrder3420SylowAction 3420 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨G, ⟨hG, h⟩, _⟩
      exact hex ⟨G, hG, h⟩
    simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.faithful_order3420_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.faithful_order3420_classes_le
