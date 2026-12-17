module

public import Erdos1160.Order972AlternatingKernel

import all Erdos1160.OrderSeventyTwoLift
import Erdos1160.OrderThreeHundredTwentyFourKlein

/-!
# The split quotient of order 324 for the order-972 count
-/

@[expose] public section

namespace Erdos1160

private theorem order972_normal_klein_lifts_of_central_three
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 972)
    (D : Subgroup G) [D.Normal] (hD : Nat.card D = 3) (hDc : D ≤ Subgroup.center G)
    (hGD : Nat.card (G ⧸ D) = 324)
    (Q : Subgroup (G ⧸ D)) [Q.Normal] (hQ : Nat.card Q = 4)
    (eQ : Q ≃* Multiplicative (ZMod 2 × ZMod 2)) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 4 ∧
      Nonempty (R ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let q := QuotientGroup.mk' D
  let H := Q.comap q
  let : H.Normal := inferInstance
  have hDH : D ≤ H := by
    rw [← QuotientGroup.ker_mk' D]
    exact MonoidHom.ker_le_comap q Q
  have hQi := Q.card_mul_index
  rw [hQ, hGD] at hQi
  have hH := H.card_mul_index
  rw [Q.index_comap_of_surjective (QuotientGroup.mk'_surjective D), show Q.index = 81 by omega, hG]
    at hH
  obtain ⟨R, hRn, hR, hRH⟩ := normal_two_subgroup_of_central_three H D hDH hD
    (a := 2) (by omega) (fun d hd g _ => mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp (hDc hd) g))
  have hdis : Disjoint q.ker R := by
    rw [QuotientGroup.ker_mk' D]
    exact Subgroup.disjoint_of_coprime_natCard (by rw [hD, hR]; decide)
  have hInjective : Function.Injective (q.domRestrict R) := by
    rw [← MonoidHom.ker_eq_bot_iff _, MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
    exact hdis
  let e := MonoidHom.ofInjective hInjective
  have hRange : (q.domRestrict R).range = Q := by
    rw [MonoidHom.domRestrict_range]
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.map_le_iff_le_comap.mpr hRH)
    rw [← MonoidHom.domRestrict_range, ← Nat.card_congr e.toEquiv, hQ, hR]
    decide
  exact ⟨R, hRn, hR, ⟨e.trans ((MulEquiv.subgroupCongr hRange).trans eQ)⟩⟩

/-- The non-elementary kernel case reduces to a central extension of a
split order-324 quotient or yields a normal Klein four subgroup. -/
theorem order972_alternating_quotient_cases
    {G : Type} [Group G] [Finite G] (hG : Nat.card G = 972)
    (f : G →* alternatingGroup (Fin 4)) (hf : Function.Surjective f) (hK : Nat.card f.ker = 81) :
    (∃ Q : Subgroup G, Q.Normal ∧ Nat.card Q = 4 ∧
      Nonempty (Q ≃* Multiplicative (ZMod 2 × ZMod 2))) ∨
    Nonempty (f.ker ≃* Multiplicative (Fin 4 → ZMod 3)) ∨
    (∃ (D : Subgroup G) (_ : D.Normal), Nat.card D = 3 ∧ D ≤ Subgroup.center G ∧
      Nat.card (G ⧸ D) = 324 ∧
      ∃ φ : alternatingGroup (Fin 4) →* MulAut (Multiplicative (Fin 3 → ZMod 3)),
        Nonempty ((G ⧸ D) ≃* Multiplicative (Fin 3 → ZMod 3) ⋊[φ] alternatingGroup (Fin 4))) := by
  rcases order972_alternating_kernel_cases hG f hf hK with h | h | ⟨D, hDn, hD, hDc, hGD, π, hπ, hπK⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  let : D.Normal := hDn
  rcases order_three_hundred_twenty_four_klein_or_elementary_split hGD π hπ hπK with
    ⟨Q, hQn, hQ, ⟨eQ⟩⟩ | h
  · let : Q.Normal := hQn
    exact Or.inl (order972_normal_klein_lifts_of_central_three hG D hD hDc hGD Q hQ eQ)
  · exact Or.inr (Or.inr ⟨D, hDn, hD, hDc, hGD, h⟩)

end Erdos1160

/-- info: 'Erdos1160.order972_alternating_quotient_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order972_alternating_quotient_cases
