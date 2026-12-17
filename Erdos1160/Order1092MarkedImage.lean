module

public import Erdos1160.Order1092MarkedStabilizer
public import Erdos1160.Order1092Sylow

import Erdos1160.SylowCore

/-!
# The faithful marked image at order 1092

Conjugating a Sylow thirteen generator to the chosen thirteen-cycle fixes
the point stabilizer. A permutation swapping the two marked points
then generates the full image together with this stabilizer.
-/

@[expose] public section

open CategoryTheory Equiv Subgroup MulAction

namespace Erdos1160

/-- The faithful action has the fixed marked point stabilizer. -/
theorem exists_order1092_marked_image (G : FiniteGrp.{0}) (hG : Nat.card G = 1092)
    (hn : ¬ HasNormalPrime 13 G) :
    ∃ I : Subgroup (Perm (Fin 14)), Nonempty (G ≃* I) ∧
      order1092PrimeSubgroup ≤ order1092MarkedStabilizer ∧
      order1092MarkedStabilizer ≤ normalizer (order1092PrimeSubgroup : Set (Perm (Fin 14))) ∧
      Nat.card order1092MarkedStabilizer = 78 ∧
      order1092MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 14)) order1092MarkedPoint ∧
      ∀ i : Fin 14, ∃ y ∈ I, y order1092MarkedPoint = i := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  have hP : Nat.card P = 13 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 84) hG (by decide)).1
  obtain ⟨hcount, hu⟩ := order1092_sylow_thirteen_faithful G hG hn
  let u := MulAction.toPermHom G (Sylow 13 G)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 13 (by rw [hP])
  have hz' : orderOf (z : G) = 13 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP]
  let e : Sylow 13 G ≃ Fin 14 := (Finite.equivFin (Sylow 13 G)).trans (finCongr hcount)
  let v := e.permCongrHom.toMonoidHom.comp u
  have hv : Function.Injective v := e.permCongrHom.injective.comp hu
  have hvord : orderOf (v z) = 13 := (orderOf_injective v hv (z : G)).trans hz'
  have hvcycle : (v z).IsCycle := Perm.isCycle_of_prime_order'
    (by rw [hvord]; decide) (by rw [hvord, Fintype.card_fin]; decide)
  have htype : (v z).cycleType = order1092Cycle.cycleType := by
    rw [hvcycle.cycleType, ← hvcycle.orderOf, hvord, cycleType_order1092Cycle]
  obtain ⟨c, hc⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr htype)
  let e' := e.trans c
  let f := e'.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e'.permCongrHom.injective.comp hu
  have hfz : f z = order1092Cycle := hc
  have haction (x : G) (Q : Sylow 13 G) : f x (e' Q) = e' (x • Q) := by
    change (e'.permCongr (u x)) (e' Q) = _
    simp [u]
  have hfix : e' P = order1092MarkedPoint := by
    apply (order1092Cycle_fixed_iff _).mp
    rw [← hfz, haction, Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer z.property)]
  have hfP : (P : Subgroup G).map f = order1092PrimeSubgroup := by
    rw [← hzP, MonoidHom.map_zpowers, hfz]
    rfl
  let H := normalizer (P : Set G)
  let S := H.map f
  have hC : order1092PrimeSubgroup ≤ S := hfP ▸ map_mono le_normalizer
  have hSN : S ≤ normalizer (order1092PrimeSubgroup : Set (Perm (Fin 14))) :=
    hfP ▸ le_normalizer_map f
  have hH : Nat.card H = 78 := by
    have hh := H.card_mul_index
    change Nat.card H * (normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    omega
  have hScard : Nat.card S = 78 := (Subgroup.card_map_of_injective hf).trans hH
  have hmark : order1092MarkedStabilizer = S := order1092_marked_stabilizer_eq hC hSN hScard
  have hS : S = f.range ⊓ stabilizer (Perm (Fin 14)) order1092MarkedPoint := by
    ext y
    change (∃ x ∈ H, f x = y) ↔
      (∃ x, f x = y) ∧ y order1092MarkedPoint = order1092MarkedPoint
    have hiff (x : G) : x ∈ H ↔ f x order1092MarkedPoint = order1092MarkedPoint := by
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
theorem order1092_image_eq_sup_stabilizer {I : Subgroup (Perm (Fin 14))}
    {y : Perm (Fin 14)} (hS : order1092MarkedStabilizer =
      I ⊓ stabilizer (Perm (Fin 14)) order1092MarkedPoint)
    (hP : order1092PrimeSubgroup ≤ order1092MarkedStabilizer)
    (hy : y ∈ I) (hy0 : y order1092MarkedPoint = 0) :
    I = order1092MarkedStabilizer ⊔ zpowers y := by
  let S := order1092MarkedStabilizer
  change S = _ at hS
  have hSI : S ≤ I := hS.symm ▸ inf_le_left
  have hleft : S ≤ S ⊔ zpowers y := le_sup_left
  have hright : zpowers y ≤ S ⊔ zpowers y := le_sup_right
  apply le_antisymm ?_ (sup_le hSI (zpowers_le.mpr hy))
  intro g hg
  by_cases hfix : g order1092MarkedPoint = order1092MarkedPoint
  · exact hleft (hS.symm ▸ show g ∈ I ⊓ stabilizer (Perm (Fin 14)) order1092MarkedPoint
      from ⟨hg, hfix⟩)
  obtain ⟨k, hk⟩ := isCycle_order1092Cycle.exists_pow_eq
    (mt (order1092Cycle_fixed_iff 0).mp (by decide))
    (mt (order1092Cycle_fixed_iff (g order1092MarkedPoint)).mp hfix)
  let w := order1092Cycle ^ k * y
  have hw0 : w order1092MarkedPoint = g order1092MarkedPoint := by
    change (order1092Cycle ^ k) (y order1092MarkedPoint) = _
    rw [hy0, hk]
  have hwS : w ∈ S ⊔ zpowers y :=
    (S ⊔ zpowers y).mul_mem
      (hleft (S.pow_mem (hP (mem_zpowers order1092Cycle)) k))
      (hright (mem_zpowers y))
  have hwI := (sup_le hSI (zpowers_le.mpr hy)) hwS
  have hwg : w⁻¹ * g ∈ S := by
    rw [hS]
    refine ⟨I.mul_mem (I.inv_mem hwI) hg, ?_⟩
    change (w⁻¹ * g) order1092MarkedPoint = order1092MarkedPoint
    rw [Perm.mul_apply, ← hw0]
    exact w.symm_apply_apply _
  have h := (S ⊔ zpowers y).mul_mem hwS (hleft hwg)
  rwa [mul_inv_cancel_left] at h

/-- In the faithful marked image, a choice of mover can swap the two points. -/
theorem exists_order1092_swap_mover {I : Subgroup (Perm (Fin 14))}
    (hS : order1092MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 14)) order1092MarkedPoint)
    (hP : order1092PrimeSubgroup ≤ order1092MarkedStabilizer)
    (htrans : ∀ i : Fin 14, ∃ y ∈ I, y order1092MarkedPoint = i) :
    ∃ y ∈ I, y order1092MarkedPoint = 0 ∧ y 0 = order1092MarkedPoint := by
  obtain ⟨t, ht, ht0⟩ := htrans 0
  have hpre : t⁻¹ order1092MarkedPoint ≠ order1092MarkedPoint := by
    intro h
    have htfix := congrArg t h
    rw [show t (t⁻¹ order1092MarkedPoint) = order1092MarkedPoint from t.apply_symm_apply _,
      ht0] at htfix
    exact (by decide : order1092MarkedPoint ≠ 0) htfix
  obtain ⟨k, hk⟩ := isCycle_order1092Cycle.exists_pow_eq
    (mt (order1092Cycle_fixed_iff 0).mp (by decide))
    (mt (order1092Cycle_fixed_iff (t⁻¹ order1092MarkedPoint)).mp hpre)
  let w := order1092Cycle ^ k
  have hw : w ∈ order1092MarkedStabilizer :=
    order1092MarkedStabilizer.pow_mem (hP (mem_zpowers order1092Cycle)) k
  have hwI : w ∈ I := (hS ▸ hw).1
  have hwfix : w order1092MarkedPoint = order1092MarkedPoint := (hS ▸ hw).2
  refine ⟨t * w, I.mul_mem ht hwI, ?_, ?_⟩
  · rw [Perm.mul_apply, hwfix, ht0]
  · change t (w 0) = order1092MarkedPoint
    rw [show w 0 = t⁻¹ order1092MarkedPoint from hk]
    exact t.apply_symm_apply _

end Erdos1160

/-- info: 'Erdos1160.exists_order1092_marked_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order1092_marked_image

/-- info: 'Erdos1160.order1092_image_eq_sup_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1092_image_eq_sup_stabilizer

/-- info: 'Erdos1160.exists_order1092_swap_mover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order1092_swap_mover
