module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Sylow
import Erdos1160.OrderThirtySix
import Erdos1160.OrderThreeHundredSixtyNormalizerAction
import Erdos1160.OrderThreeHundredSixtySimpleSylow
import Erdos1160.OrderThreeHundredSixtySimpleSylowThree

/-!
# Counting regular degree-ten Sylow actions at order 360
-/

@[expose] public section

open Equiv

namespace Erdos1160

private abbrev Ambient := Perm (Fin 10)

/-- A simple group has a regular Sylow chart when its chosen Sylow three
subgroup acts by translations on the nine other Sylow three subgroups. -/
def HasRegularSylowThreeDegreeTen (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ Nat.card (Sylow 3 G) = 10 ∧
    ∀ (P : Sylow 3 G), ∃ e : Option P ≃ Sylow 3 G, e none = P ∧
      ∀ (a : P) (x : Option P), (a : G) • e x = e (x.map (a * ·))

private theorem card_ambient : Nat.card Ambient = 3628800 := by
  rw [Nat.card_perm, Nat.card_fin]
  decide

private theorem card_normalizer_order360 {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 360) (P : Sylow 3 G)
    (h3 : Nat.card (Sylow 3 G) = 10) :
    Nat.card (Subgroup.normalizer (P : Set G)) = 36 := by
  have hn := (Subgroup.normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, h3, hG] at hn
  omega

private theorem exists_normalizer_embedding (G : FiniteGrp.{0}) (hG : Nat.card G = 360)
    [Fact (Nat.Prime 3)] (P : Sylow 3 G) (h : HasRegularSylowThreeDegreeTen G) :
    ∃ f : G →* Ambient, Function.Injective f ∧
      Order360NormalizerAction ((Subgroup.normalizer (P : Set G)).map f) := by
  obtain ⟨hs, h3, hlabel⟩ := h
  let : IsSimpleGroup G := hs
  obtain ⟨e, heP, he⟩ := hlabel P
  let u := MulAction.toPermHom G (Sylow 3 G)
  let v : Sylow 3 G ≃ Fin 10 := (Finite.equivFin _).trans (finCongr h3)
  let f := v.permCongrHom.toMonoidHom.comp u
  let N := Subgroup.normalizer (P : Set G)
  have hN := card_normalizer_order360 hG P h3
  have hNproper : N ≠ ⊤ := by
    intro ht
    have hn : Nat.card N = Nat.card G := by rw [ht, Subgroup.card_top]
    change Nat.card N = 36 at hN
    rw [hG] at hn
    omega
  have hkerle : u.ker ≤ N := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun w : Perm (Sylow 3 G) => w P) (MonoidHom.mem_ker.mp hg)
  have hker : u.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal u.ker).resolve_right
      (fun ht => hNproper (top_le_iff.mp (ht ▸ hkerle)))
  have hf : Function.Injective f :=
    v.permCongrHom.injective.comp ((MonoidHom.ker_eq_bot_iff u).mp hker)
  let a := v P
  let b := v (e (some 1))
  have hba : b ≠ a := by
    intro hab
    exact Option.some_ne_none _ (e.injective ((v.injective hab).trans heP.symm))
  refine ⟨f, hf, a, b, hba, ?_, ?_⟩
  · rintro n ⟨g, hg, rfl⟩
    change v (g • v.symm (v P)) = v P
    rw [v.symm_apply_apply, Sylow.smul_eq_iff_mem_normalizer.mpr hg]
  · intro c hca
    let t := e.symm (v.symm c)
    have ht : t ≠ none := by
      intro hnone
      apply hca
      change c = v P
      rw [← v.apply_symm_apply c, ← e.apply_symm_apply (v.symm c)]
      change v (e t) = v P
      rw [hnone, heP]
    cases h : t with
    | none => exact (ht h).elim
    | some j =>
      refine ⟨f j, ⟨j, Subgroup.le_normalizer j.property, rfl⟩, ?_⟩
      change v ((j : G) • v.symm (v (e (some 1)))) = c
      rw [v.symm_apply_apply, he, Option.map_some, mul_one, ← h]
      change v (e (e.symm (v.symm c))) = c
      rw [e.apply_symm_apply, v.apply_symm_apply]

private theorem closure_eq_of_same_coset (N : Subgroup Ambient) {s t : Ambient}
    (h : (s : Ambient ⧸ N) = t) :
    Subgroup.closure ((N : Set Ambient) ∪ {s}) = Subgroup.closure ((N : Set Ambient) ∪ {t}) := by
  have hst : s⁻¹ * t ∈ N := QuotientGroup.eq.mp h
  have hts : t⁻¹ * s ∈ N := QuotientGroup.eq.mp h.symm
  have hmember (u v : Ambient) (huv : u⁻¹ * v ∈ N) :
      v ∈ Subgroup.closure ((N : Set Ambient) ∪ {u}) := by
    have hu := Subgroup.subset_closure (k := ((N : Set Ambient) ∪ {u})) (Or.inr (Set.mem_singleton u))
    have hw := Subgroup.subset_closure (k := ((N : Set Ambient) ∪ {u})) (Or.inl huv)
    simpa only [mul_inv_cancel_left] using Subgroup.mul_mem _ hu hw
  apply le_antisymm <;>
    rw [Subgroup.closure_le, Set.union_subset_iff, Set.singleton_subset_iff]
  · exact ⟨fun _ hx => Subgroup.subset_closure (Or.inl hx), hmember t s hts⟩
  · exact ⟨fun _ hx => Subgroup.subset_closure (Or.inl hx), hmember s t hst⟩

/-- At most 5,040,000 classes of order 360 have the regular degree-ten chart.
Each normalizer class and one coset determine a representative. -/
theorem order_three_hundred_sixty_regular_sylow_three_classes_le :
    gWith HasRegularSylowThreeDegreeTen 360 ≤ 5040000 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let I := (fun N : Subgroup Ambient => cls (FiniteGrp.of N)) ''
      {N : Subgroup Ambient | Nat.card N = 36 ∧ Order360NormalizerAction N}
  have hI_le : I ⊆ cls '' {G : FiniteGrp.{0} | Nat.card G = 36} := by
    rintro c ⟨N, ⟨hN, _⟩, rfl⟩
    exact ⟨FiniteGrp.of N, hN, rfl⟩
  have hIfin : I.Finite := (classes_finite 36).subset hI_le
  let : Fintype I := hIfin.fintype
  let J (i : I) : Subgroup Ambient := i.property.choose
  have hJ (i : I) : (Nat.card (J i) = 36 ∧ Order360NormalizerAction (J i)) ∧
      cls (FiniteGrp.of (J i)) = i.val := i.property.choose_spec
  let A (i : I) := Ambient ⧸ J i
  let rep {i : I} (q : A i) : Ambient := Classical.choose (QuotientGroup.mk_surjective q)
  have hrep {i : I} (q : A i) : (rep q : A i) = q := Classical.choose_spec (QuotientGroup.mk_surjective q)
  let model (c : Σ i : I, A i) := cls (FiniteGrp.of
    (Subgroup.closure ((J c.1 : Set Ambient) ∪ {rep c.2})))
  have hcover : classesWith HasRegularSylowThreeDegreeTen 360 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hg⟩, rfl⟩
    let : IsSimpleGroup G := hg.1
    let P : Sylow 3 G := Classical.choice inferInstance
    let M := Subgroup.normalizer (P : Set G)
    have hM := card_normalizer_order360 hG P hg.2.1
    obtain ⟨f, hf, hprof⟩ := exists_normalizer_embedding G hG P hg
    let N := M.map f
    have hN : Nat.card N = 36 := (Subgroup.card_map_of_injective hf).trans hM
    let i : I := ⟨cls (FiniteGrp.of N), N, ⟨hN, hprof⟩, rfl⟩
    obtain ⟨w⟩ := (cls_eq_iff (FiniteGrp.of N) (FiniteGrp.of (J i))).mp (hJ i).2.symm
    obtain ⟨z, hz⟩ := order360_normalizer_action_conjugate N (J i) hN hprof (hJ i).1.2 w
    let f' := (MulAut.conj z).toMonoidHom.comp f
    have hf' : Function.Injective f' := (MulAut.conj z).injective.comp hf
    have hmap : M.map f' = J i := by
      change M.map ((MulAut.conj z).toMonoidHom.comp f) = J i
      rw [← Subgroup.map_map]
      exact hz
    have hMproper : M ≠ ⊤ := by
      intro he
      have hm : Nat.card M = Nat.card G := by rw [he, Subgroup.card_top]
      change Nat.card M = 36 at hM
      rw [hG] at hm
      omega
    obtain ⟨t, ht⟩ : ∃ t : G, t ∉ M :=
      not_forall.mp (fun h => hMproper ((Subgroup.eq_top_iff' M).2 h))
    have hgen := order_three_hundred_sixty_simple_sylow_three_normalizer_generates hG
      (order_three_hundred_sixty_simple_index_ge_six hG) P ht
    have hrange : Subgroup.closure ((J i : Set Ambient) ∪ {f' t}) = f'.range := by
      rw [← hmap, ← Subgroup.map_top, ← hgen, MonoidHom.map_closure]
      simp only [Set.image_union, Set.image_singleton, Subgroup.coe_map, M]
    let q : A i := f' t
    have hmodels := closure_eq_of_same_coset (J i) (hrep q)
    exact ⟨⟨i, q⟩, ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hf').trans (MulEquiv.subgroupCongr (hrange.symm.trans hmodels.symm))⟩).symm⟩
  have hIcard : Nat.card I ≤ 50 := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hI_le (classes_finite 36)).trans g_thirty_six_le_fifty
  have hA (i : I) : Nat.card (A i) = 100800 := by
    have hp := (J i).card_mul_index
    rw [(hJ i).1.1, card_ambient, Subgroup.index_eq_card] at hp
    change 36 * Nat.card (A i) = 3628800 at hp
    omega
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (Σ i : I, A i) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ i : I, Nat.card (A i) := Nat.card_sigma
    _ = 100800 * Nat.card I := by
      simp only [hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Nat.card_eq_fintype_card, Nat.mul_comm]
      rfl
    _ ≤ 5040000 := Nat.mul_le_mul_left _ hIcard

end Erdos1160

/--
info: 'Erdos1160.order_three_hundred_sixty_regular_sylow_three_classes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_hundred_sixty_regular_sylow_three_classes_le
