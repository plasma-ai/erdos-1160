module

public import Erdos1160.OrderOneHundredEightSharp
public import Mathlib.GroupTheory.GroupAction.Quotient

import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.PrimeCubeQuotientCover

/-!
# Transitive point stabilizers in the order-1080 count

An order-108 subgroup transitive on nine points is determined up to permutation
conjugacy by its abstract group and one subgroup of order twelve.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

private noncomputable def order1080CosetPerm {A : Type} [Group A] {K : Subgroup A}
    (v : A ⧸ K ≃ Fin 9) : A →* Perm (Fin 9) :=
  v.permCongrHom.toMonoidHom.comp (toPermHom A (A ⧸ K))

private theorem order1080_coset_range_conjugate {A : Type} [Group A]
    (f : A →* Perm (Fin 9)) (htrans : ∀ y, ∃ a : A, f a 0 = y)
    (K : Subgroup A) (hK : ∀ a, a ∈ K ↔ f a 0 = 0)
    (v : A ⧸ K ≃ Fin 9) :
    ∃ z : Perm (Fin 9), f.range.map (MulAut.conj z).toMonoidHom =
      (order1080CosetPerm v).range := by
  let : MulAction A (Fin 9) := MulAction.compHom _ f
  have hS : K = stabilizer A (0 : Fin 9) := by
    ext a
    exact hK a
  subst K
  let w : A ⧸ stabilizer A (0 : Fin 9) ≃ Fin 9 :=
    Equiv.ofBijective (ofQuotientStabilizer A 0)
      ⟨injective_ofQuotientStabilizer A 0, fun y => by
        obtain ⟨a, ha⟩ := htrans y
        exact ⟨QuotientGroup.mk a, ha⟩⟩
  let z : Perm (Fin 9) := w.symm.trans v
  have hz (q : A ⧸ stabilizer A (0 : Fin 9)) : z (w q) = v q := by
    change v (w.symm (w q)) = v q
    rw [w.symm_apply_apply]
  have hw (a : A) (q : A ⧸ stabilizer A (0 : Fin 9)) : w (a • q) = f a (w q) :=
    ofQuotientStabilizer_smul A 0 a q
  have he : (MulAut.conj z).toMonoidHom.comp f = order1080CosetPerm v := by
    apply MonoidHom.ext
    intro a
    apply Equiv.ext
    intro x
    obtain ⟨q, rfl⟩ := v.surjective x
    change z (f a (z.symm (v q))) = v (a • v.symm (v q))
    have hz' : z.symm (v q) = w q := by
      apply z.injective
      rw [z.apply_symm_apply, hz]
    rw [hz', v.symm_apply_apply, ← hw, hz]
  exact ⟨z, by rw [← MonoidHom.range_comp, he]⟩

/-- The transitive order-108 subgroups on nine points have a finite cover up to
conjugacy. Three generators record the point stabilizer in a group of order 108. -/
theorem exists_order1080_transitive_stabilizer_models :
    ∃ (I : Type 1) (_ : Finite I) (J : I → Subgroup (Perm (Fin 9))),
      Nat.card I ≤ 99 * 108 ^ 3 ∧
      (∀ H : Subgroup (Perm (Fin 9)), Nat.card H = 108 →
        (∀ x y : Fin 9, ∃ a : H, (a : Perm (Fin 9)) x = y) →
        ∃ (i : I) (z : Perm (Fin 9)), H.map (MulAut.conj z).toMonoidHom = J i) ∧
      ∀ i, Nat.card (J i) = 108 := by
  classical
  let C := cls '' {A : FiniteGrp.{0} | Nat.card A = 108}
  let : Finite C := (classes_finite 108).to_subtype
  let : Fintype C := Fintype.ofFinite C
  have hrep (c : C) : ∃ A : FiniteGrp.{0}, Nat.card A = 108 ∧ cls A = c.val :=
    c.property
  choose A hA hAc using hrep
  let D := Σ c : C, Fin 3 → A c
  let K (d : D) : Subgroup (A d.1) := Subgroup.closure (Set.range d.2)
  let model (d : D) : Subgroup (Perm (Fin 9)) :=
    if h : Nat.card ((A d.1) ⧸ K d) = 9 then
      (order1080CosetPerm ((Finite.equivFin _).trans (finCongr h))).range
    else ⊥
  let I := {d : D // Nat.card (model d) = 108}
  have hC : Nat.card C ≤ 99 := by
    rw [Nat.card_coe_set_eq]
    exact g_one_hundred_eight_le_99
  have hD : Nat.card D ≤ 99 * 108 ^ 3 := calc
    _ = ∑ c : C, Nat.card (Fin 3 → A c) := Nat.card_sigma
    _ = ∑ _c : C, 108 ^ 3 := by simp only [Nat.card_fun, Nat.card_fin, hA]
    _ = Nat.card C * 108 ^ 3 := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hC
  refine ⟨I, inferInstance, model ∘ Subtype.val,
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hD,
    ?_, fun i => i.property⟩
  intro H hH htrans
  let c : C := ⟨cls (FiniteGrp.of H), FiniteGrp.of H, hH, rfl⟩
  obtain ⟨e₀⟩ := (cls_eq_iff (FiniteGrp.of H) (A c)).mp (hAc c).symm
  let e : H ≃* A c := e₀
  let f : A c →* Perm (Fin 9) := H.subtype.comp e.symm.toMonoidHom
  have hf : f.range = H := by
    change (H.subtype.comp e.symm.toMonoidHom).range = H
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.symm.surjective,
      Subgroup.map_top, Subgroup.range_subtype]
  have hft (x y : Fin 9) : ∃ a : A c, f a x = y := by
    obtain ⟨a, ha⟩ := htrans x y
    refine ⟨e a, ?_⟩
    change (H.subtype (e.symm (e a))) x = y
    rwa [e.symm_apply_apply]
  let : MulAction (A c) (Fin 9) := MulAction.compHom _ f
  let : IsPretransitive (A c) (Fin 9) := ⟨hft⟩
  let S := stabilizer (A c) (0 : Fin 9)
  have hSi : S.index = 9 :=
    (index_stabilizer_of_transitive (A c) (0 : Fin 9)).trans (Nat.card_fin 9)
  have hS : Nat.card S = 12 := by
    have h := S.card_mul_index
    rw [hSi, hA c] at h
    omega
  have hSr : Group.rank S ≤ 3 := (rank_le_prime_factor_length S).trans (by
    rw [hS]
    decide +kernel)
  obtain ⟨q, hq⟩ := exists_tuple_subgroup_of_rank_le S hSr
  let d : D := ⟨c, q⟩
  have hd : K d = S := hq
  have hqcard : Nat.card ((A d.1) ⧸ K d) = 9 := by
    change Nat.card ((A c) ⧸ K d) = 9
    rw [← (K d).index_eq_card, hd, hSi]
  let v : (A d.1) ⧸ K d ≃ Fin 9 := (Finite.equivFin _).trans (finCongr hqcard)
  have hK (a : A c) : a ∈ K d ↔ f a 0 = 0 := by
    change a ∈ K d ↔ a ∈ S
    rw [hd]
  obtain ⟨z, hz⟩ := order1080_coset_range_conjugate f (hft 0) (K d) hK v
  have hz' : H.map (MulAut.conj z).toMonoidHom = model d := by
    simpa only [hf, model, dite_eq_left hqcard, v] using hz
  have hmd : Nat.card (model d) = 108 := by
    rw [← hz', Subgroup.card_map_of_injective (MulAut.conj z).injective, hH]
  exact ⟨⟨d, hmd⟩, z, hz'⟩

end Erdos1160

/--
info: 'Erdos1160.exists_order1080_transitive_stabilizer_models' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order1080_transitive_stabilizer_models
