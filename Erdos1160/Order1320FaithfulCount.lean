module

public import Erdos1160.Order1320Sylow

import Erdos1160.Order660MarkedStabilizer
import Erdos1160.Order792Sylow
import Erdos1160.SylowCore

/-!
# Faithful Sylow eleven actions at order 1320

After fixing the marked eleven-cycle, the point stabilizer is its full
normalizer. One more permutation generates the image with that stabilizer.
-/

@[expose] public section

open CategoryTheory Equiv Subgroup MulAction

namespace Erdos1160

private theorem order1320_image_eq_sup_stabilizer {I S : Subgroup (Perm (Fin 12))}
    {y : Perm (Fin 12)} (hS : S = I ⊓ stabilizer (Perm (Fin 12)) order660MarkedPoint)
    (hP : order660PrimeSubgroup ≤ S) (hy : y ∈ I) (hy0 : y order660MarkedPoint = 0) :
    I = S ⊔ zpowers y := by
  have hSI : S ≤ I := hS.symm ▸ inf_le_left
  have hleft : S ≤ S ⊔ zpowers y := le_sup_left
  have hright : zpowers y ≤ S ⊔ zpowers y := le_sup_right
  apply le_antisymm ?_ (sup_le hSI (zpowers_le.mpr hy))
  intro g hg
  by_cases hfix : g order660MarkedPoint = order660MarkedPoint
  · exact hleft (hS.symm ▸ show g ∈ I ⊓ stabilizer (Perm (Fin 12)) order660MarkedPoint
      from ⟨hg, hfix⟩)
  obtain ⟨k, hk⟩ := isCycle_order660Cycle.exists_pow_eq
    (mt (order660Cycle_fixed_iff 0).mp (by decide))
    (mt (order660Cycle_fixed_iff (g order660MarkedPoint)).mp hfix)
  let w := order660Cycle ^ k * y
  have hw0 : w order660MarkedPoint = g order660MarkedPoint := by
    change (order660Cycle ^ k) (y order660MarkedPoint) = _
    rw [hy0, hk]
  have hwS : w ∈ S ⊔ zpowers y :=
    (S ⊔ zpowers y).mul_mem
      (hleft (S.pow_mem (hP (mem_zpowers order660Cycle)) k))
      (hright (mem_zpowers y))
  have hwI := (sup_le hSI (zpowers_le.mpr hy)) hwS
  have hwg : w⁻¹ * g ∈ S := by
    rw [hS]
    refine ⟨I.mul_mem (I.inv_mem hwI) hg, ?_⟩
    change (w⁻¹ * g) order660MarkedPoint = order660MarkedPoint
    rw [Perm.mul_apply, ← hw0]
    exact w.symm_apply_apply _
  have h := (S ⊔ zpowers y).mul_mem hwS (hleft hwg)
  rwa [mul_inv_cancel_left] at h

private theorem order1320_faithful_model (G : FiniteGrp.{0}) (hG : Nat.card G = 1320)
    (hfaithful : Order1320FaithfulSylowEleven G) :
    ∃ y : Perm (Fin 12), Nonempty (G ≃*
      ↥(normalizer (order660PrimeSubgroup : Set (Perm (Fin 12))) ⊔ zpowers y)) := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hP : Nat.card P = 11 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 120) hG (by decide)).1
  obtain ⟨hcount, hu⟩ := hfaithful
  let u := MulAction.toPermHom G (Sylow 11 G)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 11 (by rw [hP])
  have hz' : orderOf (z : G) = 11 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP]
  let e : Sylow 11 G ≃ Fin 12 := (Finite.equivFin (Sylow 11 G)).trans (finCongr hcount)
  let v := e.permCongrHom.toMonoidHom.comp u
  have hv : Function.Injective v := e.permCongrHom.injective.comp hu
  have hvord : orderOf (v z) = 11 := (orderOf_injective v hv (z : G)).trans hz'
  have hvcycle : (v z).IsCycle := Perm.isCycle_of_prime_order'
    (by rw [hvord]; decide) (by rw [hvord, Fintype.card_fin]; decide)
  have htype : (v z).cycleType = order660Cycle.cycleType := by
    rw [hvcycle.cycleType, ← hvcycle.orderOf, hvord, cycleType_order660Cycle]
  obtain ⟨c, hc⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr htype)
  let e' := e.trans c
  let f := e'.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e'.permCongrHom.injective.comp hu
  have hfz : f z = order660Cycle := hc
  have haction (x : G) (Q : Sylow 11 G) : f x (e' Q) = e' (x • Q) := by
    change (e'.permCongr (u x)) (e' Q) = _
    simp [u]
  have hfix : e' P = order660MarkedPoint := by
    apply (order660Cycle_fixed_iff _).mp
    rw [← hfz, haction, Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer z.property)]
  have hfP : (P : Subgroup G).map f = order660PrimeSubgroup := by
    rw [← hzP, MonoidHom.map_zpowers, hfz]
    rfl
  let H := normalizer (P : Set G)
  let S := H.map f
  have hSN : S ≤ normalizer (order660PrimeSubgroup : Set (Perm (Fin 12))) :=
    hfP ▸ le_normalizer_map f
  have hH : Nat.card H = 110 := by
    have hh := H.card_mul_index
    change Nat.card H * (normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    omega
  have hScard : Nat.card S = 110 := (Subgroup.card_map_of_injective hf).trans hH
  have hNcard : Nat.card (normalizer (order660PrimeSubgroup : Set (Perm (Fin 12)))) ∣ 110 :=
    card_normalizer_prime_perm_succ_dvd (p := 11) (by decide) (by decide) order660PrimeSubgroup
      card_order660PrimeSubgroup
  have hmark : normalizer (order660PrimeSubgroup : Set (Perm (Fin 12))) = S := by
    symm
    apply eq_of_le_of_card_ge hSN
    rw [hScard]
    exact Nat.le_of_dvd (by decide) hNcard
  have hS : S = f.range ⊓ stabilizer (Perm (Fin 12)) order660MarkedPoint := by
    ext y
    change (∃ x ∈ H, f x = y) ↔
      (∃ x, f x = y) ∧ y order660MarkedPoint = order660MarkedPoint
    have hiff (x : G) : x ∈ H ↔ f x order660MarkedPoint = order660MarkedPoint := by
      change x ∈ normalizer (P : Set G) ↔ _
      rw [← hfix, ← Sylow.smul_eq_iff_mem_normalizer, haction]
      exact e'.injective.eq_iff.symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (hiff x).mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hiff x).mpr hx, rfl⟩
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G P (e'.symm (0 : Fin 12))
  have hx0 : f x order660MarkedPoint = 0 := by
    rw [← hfix, haction, hx, e'.apply_symm_apply]
  have hmodel := order1320_image_eq_sup_stabilizer (hmark.trans hS) le_normalizer
    (show f x ∈ f.range from ⟨x, rfl⟩) hx0
  exact ⟨f x, ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hmodel)⟩⟩

/-- At most `12!` isomorphism classes at order 1320 have faithful Sylow eleven action. -/
theorem order1320_faithful_classes_le : gWith Order1320FaithfulSylowEleven 1320 ≤ 479001600 := by
  classical
  let S := normalizer (order660PrimeSubgroup : Set (Perm (Fin 12)))
  let model (y : Perm (Fin 12)) := cls (FiniteGrp.of (↥(S ⊔ zpowers y)))
  have hcover : classesWith Order1320FaithfulSylowEleven 1320 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hfaithful⟩, rfl⟩
    obtain ⟨y, e⟩ := order1320_faithful_model G hG hfaithful
    exact ⟨y, ((cls_eq_iff G _).mpr e).symm⟩
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Perm (Fin 12)) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 479001600 := by rw [Nat.card_perm, Nat.card_fin]; decide

end Erdos1160

/-- info: 'Erdos1160.order1320_faithful_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1320_faithful_classes_le
