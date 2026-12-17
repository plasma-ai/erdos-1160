module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.IndexNormal

import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Perm.Option

/-!
# Counting primitive degree-ten actions at order 1080

A core-free subgroup of index ten gives a faithful action. Maximality
lets one additional generator recover the group from the stabilizer.
The stabilizer acts faithfully on the other nine points.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

/-- A group has a degree-ten chart if it has a core-free maximal subgroup of index ten. -/
def HasOrder1080DegreeTenChart (G : FiniteGrp.{0}) : Prop :=
  ∃ H : Subgroup G, H.index = 10 ∧ H.normalCore = ⊥ ∧ IsCoatom H

private abbrev Ambient1080 := Perm (Option (Fin 9))

private def order1080OptionPerm : Perm (Fin 9) →* Ambient1080 where
  toFun p := p.optionCongr
  map_one' := by ext a; cases a <;> rfl
  map_mul' p q := by ext a; cases a <;> rfl

private theorem order1080OptionPerm_injective : Function.Injective order1080OptionPerm := by
  intro p q h
  apply Equiv.ext
  intro i
  exact Option.some.inj (DFunLike.congr_fun h (some i))

private theorem order1080OptionPerm_removeNone (p : Ambient1080) (hp : p none = none) :
    order1080OptionPerm (Equiv.removeNone p) = p := by
  change (Equiv.removeNone p).optionCongr = p
  rw [map_equiv_removeNone, hp, swap_self, ← Perm.one_def, one_mul]

private theorem order1080_card_ambient : Nat.card Ambient1080 = 3628800 := by
  rw [Nat.card_perm, Finite.card_option, Nat.card_fin]
  decide

private theorem order1080_extension_model (G : FiniteGrp.{0}) (hG : Nat.card G = 1080)
    (H : Subgroup G) (hindex : H.index = 10) (hcore : H.normalCore = ⊥) (hmax : IsCoatom H)
    (I : Type*) (J : I → Subgroup (Perm (Fin 9)))
    (hcover : ∀ K : Subgroup (Perm (Fin 9)), Nat.card K = 108 →
      ∃ (i : I) (z : Perm (Fin 9)), K.map (MulAut.conj z).toMonoidHom = J i) :
    ∃ (i : I) (f : G →* Ambient1080) (s : Ambient1080), Function.Injective f ∧
      Subgroup.closure (((J i).map order1080OptionPerm : Set Ambient1080) ∪ {s}) = f.range := by
  classical
  let X := G ⧸ H
  let a : X := QuotientGroup.mk 1
  let Y := {b : X // b ≠ a}
  have hX : Nat.card X = 10 := H.index_eq_card.symm.trans hindex
  have hY : Nat.card Y = 9 := by
    have h := Nat.card_congr (Equiv.optionSubtypeNe a)
    change Nat.card (Option Y) = Nat.card X at h
    rw [Finite.card_option, hX] at h
    omega
  let e : Option (Fin 9) ≃ X :=
    ((Finite.equivFin Y).trans (finCongr hY)).symm.optionCongr.trans (Equiv.optionSubtypeNe a)
  have he : e none = a := rfl
  let u := MulAction.toPermHom G X
  have hu : Function.Injective u := (MonoidHom.ker_eq_bot_iff u).mp
    (H.normalCore_eq_ker.symm.trans hcore)
  let f := e.symm.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e.symm.permCongrHom.injective.comp hu
  have hfix (x : H) : f x none = none := by
    change e.symm ((x : G) • e none) = none
    rw [he]
    have hx : (x : G) • a = a := by
      change (QuotientGroup.mk ((x : G) * 1) : X) = QuotientGroup.mk 1
      rw [mul_one]
      exact QuotientGroup.eq.mpr (by simp)
    rw [hx, ← he, e.symm_apply_apply]
  have hremove (x : H) : order1080OptionPerm (Equiv.removeNone (f x)) = f x :=
    order1080OptionPerm_removeNone _ (hfix x)
  let w : H →* Perm (Fin 9) :=
    { toFun := fun x => Equiv.removeNone (f x)
      map_one' := by
        apply order1080OptionPerm_injective
        calc
          _ = f (1 : H) := hremove 1
          _ = _ := by simp
      map_mul' := by
        intro x y
        apply order1080OptionPerm_injective
        calc
          _ = f (x * y : H) := hremove (x * y)
          _ = f x * f y := by simp
          _ = _ := by rw [map_mul, hremove x, hremove y] }
  have hw : Function.Injective w := by
    intro x y h
    apply Subtype.ext
    apply hf
    exact (hremove x).symm.trans ((congrArg order1080OptionPerm h).trans (hremove y))
  let K := w.range
  have hH : Nat.card H = 108 := by
    have h := H.card_mul_index
    rw [hindex, hG] at h
    omega
  have hK : Nat.card K = 108 :=
    (Nat.card_congr (MonoidHom.ofInjective hw).toEquiv).symm.trans hH
  obtain ⟨i, z, hz⟩ := hcover K hK
  let c := (MulAut.conj (order1080OptionPerm z)).toMonoidHom
  let f' := c.comp f
  have hf' : Function.Injective f' := (MulAut.conj (order1080OptionPerm z)).injective.comp hf
  have hKmap : H.map f = K.map order1080OptionPerm := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨w ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hremove ⟨x, hx⟩⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, x.property, (hremove x).symm⟩
  have hc : c.comp order1080OptionPerm =
      order1080OptionPerm.comp (MulAut.conj z).toMonoidHom := by
    apply MonoidHom.ext
    intro p
    change order1080OptionPerm z * order1080OptionPerm p * (order1080OptionPerm z)⁻¹ =
      order1080OptionPerm (z * p * z⁻¹)
    rw [map_mul, map_mul, map_inv]
  have hmap : H.map f' = (J i).map order1080OptionPerm := by
    change H.map (c.comp f) = _
    rw [← Subgroup.map_map, hKmap, Subgroup.map_map, hc, ← Subgroup.map_map, hz]
  obtain ⟨s, hs⟩ : ∃ s : G, s ∉ H :=
    not_forall.mp (fun h => hmax.ne_top ((Subgroup.eq_top_iff' H).mpr h))
  have hgen : Subgroup.closure ((H : Set G) ∪ {s}) = ⊤ := by
    apply (SetLike.isCoatom_iff.mp hmax).2 _ s (fun _ hx => Subgroup.subset_closure (Or.inl hx)) hs
    exact Subgroup.subset_closure (Or.inr rfl)
  refine ⟨i, f', f' s, hf', ?_⟩
  rw [← hmap, ← Subgroup.map_top, ← hgen, MonoidHom.map_closure]
  simp only [Set.image_union, Set.image_singleton, Subgroup.coe_map]

private theorem order1080_closure_eq_of_same_coset (N : Subgroup Ambient1080) {s t : Ambient1080}
    (h : (s : Ambient1080 ⧸ N) = t) :
    Subgroup.closure ((N : Set Ambient1080) ∪ {s}) = Subgroup.closure ((N : Set Ambient1080) ∪ {t}) := by
  have hst : s⁻¹ * t ∈ N := QuotientGroup.eq.mp h
  have hts : t⁻¹ * s ∈ N := QuotientGroup.eq.mp h.symm
  have hmember (u v : Ambient1080) (huv : u⁻¹ * v ∈ N) :
      v ∈ Subgroup.closure ((N : Set Ambient1080) ∪ {u}) := by
    have hu := Subgroup.subset_closure (k := ((N : Set Ambient1080) ∪ {u})) (Or.inr (Set.mem_singleton u))
    have hw := Subgroup.subset_closure (k := ((N : Set Ambient1080) ∪ {u})) (Or.inl huv)
    simpa only [mul_inv_cancel_left] using Subgroup.mul_mem _ hu hw
  apply le_antisymm <;>
    rw [Subgroup.closure_le, Set.union_subset_iff, Set.singleton_subset_iff]
  · exact ⟨fun _ hx => Subgroup.subset_closure (Or.inl hx), hmember t s hts⟩
  · exact ⟨fun _ hx => Subgroup.subset_closure (Or.inl hx), hmember s t hst⟩

/-- A cover of the nine-point stabilizers, up to conjugacy, bounds the degree-ten family. -/
theorem gWith_order1080_degree_ten_chart_le_of_models (I : Type*) [Finite I]
    (J : I → Subgroup (Perm (Fin 9))) (hJ : ∀ i, Nat.card (J i) = 108)
    (hcover : ∀ K : Subgroup (Perm (Fin 9)), Nat.card K = 108 →
      ∃ (i : I) (z : Perm (Fin 9)), K.map (MulAut.conj z).toMonoidHom = J i) :
    gWith HasOrder1080DegreeTenChart 1080 ≤ 33600 * Nat.card I := by
  classical
  let N (i : I) := (J i).map order1080OptionPerm
  let A (i : I) := Ambient1080 ⧸ N i
  let rep {i : I} (q : A i) : Ambient1080 := Classical.choose (QuotientGroup.mk_surjective q)
  have hrep {i : I} (q : A i) : (rep q : A i) = q :=
    Classical.choose_spec (QuotientGroup.mk_surjective q)
  let model (c : Σ i : I, A i) := cls (FiniteGrp.of
    (Subgroup.closure ((N c.1 : Set Ambient1080) ∪ {rep c.2})))
  have hsub : classesWith HasOrder1080DegreeTenChart 1080 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, H, hi, hc, hm⟩, rfl⟩
    obtain ⟨i, f, s, hf, hgen⟩ := order1080_extension_model G hG H hi hc hm I J hcover
    let q : A i := s
    have he := order1080_closure_eq_of_same_coset (N i) (hrep q)
    exact ⟨⟨i, q⟩, ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr (hgen.symm.trans he.symm))⟩).symm⟩
  have hA (i : I) : Nat.card (A i) = 33600 := by
    have hN : Nat.card (N i) = 108 :=
      (Subgroup.card_map_of_injective order1080OptionPerm_injective).trans (hJ i)
    have h := (N i).card_mul_index
    rw [hN, order1080_card_ambient, Subgroup.index_eq_card] at h
    change 108 * Nat.card (A i) = 3628800 at h
    omega
  let : Fintype I := Fintype.ofFinite I
  let (i : I) : Fintype (A i) := Fintype.ofFinite _
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range model)
    _ ≤ Nat.card (Σ i : I, A i) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ i : I, Nat.card (A i) := Nat.card_sigma
    _ = 33600 * Nat.card I := by
      simp only [hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Nat.card_eq_fintype_card, Nat.mul_comm]
      rfl

end Erdos1160

/-- info: 'Erdos1160.gWith_order1080_degree_ten_chart_le_of_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1080_degree_ten_chart_le_of_models
