module

public import Erdos1160.Order2448SylowCover
public import Erdos1160.OrderOneThousandTwoHundredTwentyFourStabilizer
import all Erdos1160.OrderOneThousandTwoHundredTwentyFourStabilizer
import Erdos1160.SylowCore

/-!
# Faithful degree-eighteen images of groups of order 2448
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

/-- The selected subgroup of order 136 containing the marked Sylow subgroup
inside its normalizer, when such a subgroup exists. -/
noncomputable def order2448MarkedStabilizer : Subgroup (Perm (Fin 18)) := by
  classical
  exact if h : ∃ S : Subgroup (Perm (Fin 18)), order1224PrimeSubgroup ≤ S ∧
    S ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) ∧ Nat.card S = 136 then
      h.choose
    else ⊥

/-- Every subgroup of order 136 with the required Sylow subgroup is the
selected stabilizer. -/
theorem order2448_marked_stabilizer_eq {S : Subgroup (Perm (Fin 18))}
    (hP : order1224PrimeSubgroup ≤ S)
    (hN : S ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))))
    (hcard : Nat.card S = 136) : order2448MarkedStabilizer = S := by
  classical
  have hex : ∃ S : Subgroup (Perm (Fin 18)), order1224PrimeSubgroup ≤ S ∧
      S ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) ∧ Nat.card S = 136 :=
    ⟨S, hP, hN, hcard⟩
  rw [order2448MarkedStabilizer, dite_eq_left hex]
  exact order1224_stabilizer_eq_of_card_eq hex.choose_spec.1 hP hex.choose_spec.2.1 hN
    (hex.choose_spec.2.2.trans hcard.symm)

/-- The faithful action has the fixed marked point stabilizer. -/
theorem exists_order2448_marked_image (G : FiniteGrp.{0}) (hG : Nat.card G = 2448)
    (hfaithful : HasFaithfulOrder2448SylowAction G) :
    ∃ I : Subgroup (Perm (Fin 18)), Nonempty (G ≃* I) ∧
      order1224PrimeSubgroup ≤ order2448MarkedStabilizer ∧
      order2448MarkedStabilizer ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) ∧
      Nat.card order2448MarkedStabilizer = 136 ∧
      order2448MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint ∧
      ∀ i : Fin 18, ∃ y ∈ I, y order1224MarkedPoint = i := by
  classical
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P : Sylow 17 G := default
  have hP : Nat.card P = 17 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)).1
  obtain ⟨hcount, hu⟩ := hfaithful
  let u := MulAction.toPermHom G (Sylow 17 G)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 17 (by rw [hP])
  have hz' : orderOf (z : G) = 17 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP]
  let e : Sylow 17 G ≃ Fin 18 := (Finite.equivFin (Sylow 17 G)).trans (finCongr hcount)
  let v := e.permCongrHom.toMonoidHom.comp u
  have hv : Function.Injective v := e.permCongrHom.injective.comp hu
  have hvord : orderOf (v z) = 17 := (orderOf_injective v hv (z : G)).trans hz'
  have hvcycle : (v z).IsCycle := Perm.isCycle_of_prime_order'
    (by rw [hvord]; decide) (by rw [hvord, Fintype.card_fin]; decide)
  have htype : (v z).cycleType = order1224Cycle.cycleType := by
    rw [hvcycle.cycleType, ← hvcycle.orderOf, hvord, cycleType_order1224Cycle]
  obtain ⟨c, hc⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr htype)
  let e' := e.trans c
  let f := e'.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e'.permCongrHom.injective.comp hu
  have hfz : f z = order1224Cycle := hc
  have haction (x : G) (Q : Sylow 17 G) : f x (e' Q) = e' (x • Q) := by
    change (e'.permCongr (u x)) (e' Q) = _
    simp [u]
  have hfix : e' P = order1224MarkedPoint := by
    apply (order1224Cycle_fixed_iff _).mp
    rw [← hfz, haction, Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer z.property)]
  have hfP : (P : Subgroup G).map f = order1224PrimeSubgroup := by
    rw [← hzP, MonoidHom.map_zpowers, hfz]
    rfl
  let H := normalizer (P : Set G)
  let S := H.map f
  have hC : order1224PrimeSubgroup ≤ S := hfP ▸ map_mono le_normalizer
  have hSN : S ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) :=
    hfP ▸ le_normalizer_map f
  have hH : Nat.card H = 136 := by
    have hh := H.card_mul_index
    change Nat.card H * (normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    omega
  have hScard : Nat.card S = 136 := (Subgroup.card_map_of_injective hf).trans hH
  have hmark : order2448MarkedStabilizer = S := order2448_marked_stabilizer_eq hC hSN hScard
  have hS : S = f.range ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint := by
    ext y
    change (∃ x ∈ H, f x = y) ↔
      (∃ x, f x = y) ∧ y order1224MarkedPoint = order1224MarkedPoint
    have hiff (x : G) : x ∈ H ↔ f x order1224MarkedPoint = order1224MarkedPoint := by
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
theorem order2448_image_eq_sup_stabilizer {I : Subgroup (Perm (Fin 18))}
    {y : Perm (Fin 18)} (hS : order2448MarkedStabilizer =
      I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint)
    (hP : order1224PrimeSubgroup ≤ order2448MarkedStabilizer)
    (hy : y ∈ I) (hy0 : y order1224MarkedPoint = 0) :
    I = order2448MarkedStabilizer ⊔ zpowers y := by
  let S := order2448MarkedStabilizer
  change S = _ at hS
  have hSI : S ≤ I := hS.symm ▸ inf_le_left
  have hleft : S ≤ S ⊔ zpowers y := le_sup_left
  have hright : zpowers y ≤ S ⊔ zpowers y := le_sup_right
  apply le_antisymm ?_ (sup_le hSI (zpowers_le.mpr hy))
  intro g hg
  by_cases hfix : g order1224MarkedPoint = order1224MarkedPoint
  · exact hleft (hS.symm ▸ show g ∈ I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint
      from ⟨hg, hfix⟩)
  obtain ⟨k, hk⟩ := isCycle_order1224Cycle.exists_pow_eq
    (mt (order1224Cycle_fixed_iff 0).mp (by decide))
    (mt (order1224Cycle_fixed_iff (g order1224MarkedPoint)).mp hfix)
  let w := order1224Cycle ^ k * y
  have hw0 : w order1224MarkedPoint = g order1224MarkedPoint := by
    change (order1224Cycle ^ k) (y order1224MarkedPoint) = _
    rw [hy0, hk]
  have hwS : w ∈ S ⊔ zpowers y :=
    (S ⊔ zpowers y).mul_mem
      (hleft (S.pow_mem (hP (mem_zpowers order1224Cycle)) k))
      (hright (mem_zpowers y))
  have hwI := (sup_le hSI (zpowers_le.mpr hy)) hwS
  have hwg : w⁻¹ * g ∈ S := by
    rw [hS]
    refine ⟨I.mul_mem (I.inv_mem hwI) hg, ?_⟩
    change (w⁻¹ * g) order1224MarkedPoint = order1224MarkedPoint
    rw [Perm.mul_apply, ← hw0]
    exact w.symm_apply_apply _
  have h := (S ⊔ zpowers y).mul_mem hwS (hleft hwg)
  rwa [mul_inv_cancel_left] at h

/-- In the faithful marked image, a choice of mover can swap the two points. -/
theorem exists_order2448_swap_mover {I : Subgroup (Perm (Fin 18))}
    (hS : order2448MarkedStabilizer = I ⊓ stabilizer (Perm (Fin 18)) order1224MarkedPoint)
    (hP : order1224PrimeSubgroup ≤ order2448MarkedStabilizer)
    (htrans : ∀ i : Fin 18, ∃ y ∈ I, y order1224MarkedPoint = i) :
    ∃ y ∈ I, y order1224MarkedPoint = 0 ∧ y 0 = order1224MarkedPoint := by
  obtain ⟨t, ht, ht0⟩ := htrans 0
  have hpre : t⁻¹ order1224MarkedPoint ≠ order1224MarkedPoint := by
    intro h
    have htfix := congrArg t h
    rw [show t (t⁻¹ order1224MarkedPoint) = order1224MarkedPoint from t.apply_symm_apply _,
      ht0] at htfix
    exact (by decide : order1224MarkedPoint ≠ 0) htfix
  obtain ⟨k, hk⟩ := isCycle_order1224Cycle.exists_pow_eq
    (mt (order1224Cycle_fixed_iff 0).mp (by decide))
    (mt (order1224Cycle_fixed_iff (t⁻¹ order1224MarkedPoint)).mp hpre)
  let w := order1224Cycle ^ k
  have hw : w ∈ order2448MarkedStabilizer :=
    order2448MarkedStabilizer.pow_mem (hP (mem_zpowers order1224Cycle)) k
  have hwI : w ∈ I := (hS ▸ hw).1
  have hwfix : w order1224MarkedPoint = order1224MarkedPoint := (hS ▸ hw).2
  refine ⟨t * w, I.mul_mem ht hwI, ?_, ?_⟩
  · rw [Perm.mul_apply, hwfix, ht0]
  · change t (w 0) = order1224MarkedPoint
    rw [show w 0 = t⁻¹ order1224MarkedPoint from hk]
    exact t.apply_symm_apply _

end Erdos1160
