module

public import Erdos1160.OrderThreeHundredSixtySimpleCount
import all Erdos1160.OrderThreeHundredSixtyRegularCount
import Erdos1160.OrderThreeHundredSixtyNormalizerAction
import Erdos1160.OrderThirtySix
import Mathlib.GroupTheory.SpecificGroups.Alternating.MaximalSubgroups

/-!
# Counting the even permutation models of simple groups of order 360
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

private theorem simple_order360_range_le_alternating {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 360) (f : G →* Ambient) :
    f.range ≤ alternatingGroup (Fin 10) := by
  let s := (Equiv.Perm.sign (α := Fin 10)).comp f
  have hker : s.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker with h | h
    · have hcard := Nat.card_le_card_of_injective s ((MonoidHom.ker_eq_bot_iff s).mp h)
      rw [hG, Nat.card_eq_fintype_card, Fintype.card_units_int] at hcard
      omega
    · exact h
  rintro _ ⟨g, rfl⟩
  have hg : g ∈ s.ker := by rw [hker]; exact Subgroup.mem_top g
  exact MonoidHom.mem_ker.mp hg

private theorem exists_transitive_normalizer_embedding (G : FiniteGrp.{0}) (hG : Nat.card G = 360)
    [Fact (Nat.Prime 3)] (P : Sylow 3 G) (h : HasRegularSylowThreeDegreeTen G) :
    ∃ f : G →* Ambient, Function.Injective f ∧
      Order360NormalizerAction ((Subgroup.normalizer (P : Set G)).map f) ∧
      ∀ a b : Fin 10, ∃ t : G, f t a = b := by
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
  refine ⟨f, hf, ⟨a, b, hba, ?_, ?_⟩, ?_⟩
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
  · intro a' b'
    obtain ⟨t, ht⟩ := exists_smul_eq G (v.symm a') (v.symm b')
    exact ⟨t, (congrArg v ht).trans (v.apply_symm_apply b')⟩

/-- At most 252,000 classes of order 360 have the regular degree-ten chart.
Each normalizer class and one coset in a point stabilizer determine a representative. -/
theorem order_three_hundred_sixty_regular_sylow_three_classes_le_252000 :
    gWith HasRegularSylowThreeDegreeTen 360 ≤ 252000 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Al := alternatingGroup (Fin 10)
  let : MulAction.IsPretransitive Al (Fin 10) :=
    alternatingGroup.isPretransitive_of_three_le_card (Fin 10) (by rw [Nat.card_fin]; decide)
  let I := (fun N : Subgroup Ambient => cls (FiniteGrp.of N)) ''
      {N : Subgroup Ambient | Nat.card N = 36 ∧ Order360NormalizerAction N ∧ N ≤ Al}
  have hI_le : I ⊆ cls '' {G : FiniteGrp.{0} | Nat.card G = 36} := by
    rintro c ⟨N, ⟨hN, _, _⟩, rfl⟩
    exact ⟨FiniteGrp.of N, hN, rfl⟩
  have hIfin : I.Finite := (classes_finite 36).subset hI_le
  let : Fintype I := hIfin.fintype
  let J (i : I) : Subgroup Ambient := i.property.choose
  have hJ (i : I) : (Nat.card (J i) = 36 ∧ Order360NormalizerAction (J i) ∧ J i ≤ Al) ∧
      cls (FiniteGrp.of (J i)) = i.val := i.property.choose_spec
  have hpoint (i : I) : ∃ a b : Fin 10, b ≠ a ∧ ∀ n ∈ J i, n a = a := by
    obtain ⟨a, b, hba, hfix, _⟩ := (hJ i).1.2.1
    exact ⟨a, b, hba, hfix⟩
  choose a b hab hfix using hpoint
  let K₀ (i : I) : Subgroup Al := stabilizer Al (a i)
  let K (i : I) : Subgroup Ambient := (K₀ i).map Al.subtype
  have hJK (i : I) : J i ≤ K i := by
    intro n hn
    exact ⟨⟨n, (hJ i).1.2.2 hn⟩, hfix i n hn, rfl⟩
  have hmove (i : I) : ∃ e : Al, e • a i = b i := MulAction.exists_smul_eq Al (a i) (b i)
  choose e he using hmove
  let v (i : I) : Ambient := e i
  have hv (i : I) : v i (a i) = b i := he i
  have hvAl (i : I) : v i ∈ Al := (e i).property
  let A (i : I) := K i ⧸ (J i).subgroupOf (K i)
  let rep {i : I} (q : A i) : K i := Classical.choose (QuotientGroup.mk_surjective q)
  have hrep {i : I} (q : A i) : (rep q : A i) = q := Classical.choose_spec (QuotientGroup.mk_surjective q)
  let model (c : Σ i : I, A i) := cls (FiniteGrp.of
    (Subgroup.closure ((J c.1 : Set Ambient) ∪ {v c.1 * (rep c.2 : Ambient)})))
  have hcover : classesWith HasRegularSylowThreeDegreeTen 360 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hg⟩, rfl⟩
    let : IsSimpleGroup G := hg.1
    let P : Sylow 3 G := Classical.choice inferInstance
    let M := Subgroup.normalizer (P : Set G)
    have hM := card_normalizer_order360 hG P hg.2.1
    obtain ⟨f, hf, hprof, htrans⟩ := exists_transitive_normalizer_embedding G hG P hg
    let N := M.map f
    have hN : Nat.card N = 36 := (Subgroup.card_map_of_injective hf).trans hM
    have hNAl : N ≤ Al := (Subgroup.map_le_range f M).trans (simple_order360_range_le_alternating hG f)
    let i : I := ⟨cls (FiniteGrp.of N), N, ⟨hN, hprof, hNAl⟩, rfl⟩
    obtain ⟨w⟩ := (cls_eq_iff (FiniteGrp.of N) (FiniteGrp.of (J i))).mp (hJ i).2.symm
    obtain ⟨z, hz⟩ := order360_normalizer_action_conjugate N (J i) hN hprof (hJ i).1.2.1 w
    let f' := (MulAut.conj z).toMonoidHom.comp f
    have hf' : Function.Injective f' := (MulAut.conj z).injective.comp hf
    have hmap : M.map f' = J i := by
      change M.map ((MulAut.conj z).toMonoidHom.comp f) = J i
      rw [← Subgroup.map_map]
      exact hz
    obtain ⟨t, ht⟩ := htrans (z.symm (a i)) (z.symm (b i))
    have htab : f' t (a i) = b i := by
      change z (f t (z.symm (a i))) = b i
      rw [ht, Equiv.apply_symm_apply]
    have htM : t ∉ M := by
      intro hm
      have hj : f' t ∈ J i := by
        rw [← hmap]
        exact Subgroup.mem_map.mpr ⟨t, hm, rfl⟩
      exact hab i (htab.symm.trans (hfix i _ hj))
    have hgen := order_three_hundred_sixty_simple_sylow_three_normalizer_generates hG
      (order_three_hundred_sixty_simple_index_ge_six hG) P htM
    have hrange : Subgroup.closure ((J i : Set Ambient) ∪ {f' t}) = f'.range := by
      rw [← hmap, ← Subgroup.map_top, ← hgen, MonoidHom.map_closure]
      simp only [Set.image_union, Set.image_singleton, Subgroup.coe_map, M]
    have htAl : f' t ∈ Al := simple_order360_range_le_alternating hG f' ⟨t, rfl⟩
    let p : Al := ⟨(v i)⁻¹ * f' t, Al.mul_mem (Al.inv_mem (hvAl i)) htAl⟩
    have hp : p ∈ K₀ i := by
      change ((v i)⁻¹ * f' t) (a i) = a i
      rw [Perm.mul_apply, htab]
      exact (v i).symm_apply_eq.mpr (hv i).symm
    let s : K i := ⟨(v i)⁻¹ * f' t, ⟨p, hp, rfl⟩⟩
    let q : A i := s
    have hq : ((v i * (rep q : Ambient)) : Ambient ⧸ J i) = f' t := by
      apply QuotientGroup.eq.mpr
      have hm := QuotientGroup.eq.mp (hrep q)
      change (rep q : Ambient)⁻¹ * s.val ∈ J i at hm
      rw [mul_inv_rev, mul_assoc]
      exact hm
    have hmodels := closure_eq_of_same_coset (J i) hq
    exact ⟨⟨i, q⟩, ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hf').trans (MulEquiv.subgroupCongr (hrange.symm.trans hmodels.symm))⟩).symm⟩
  have hIcard : Nat.card I ≤ 50 := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hI_le (classes_finite 36)).trans g_thirty_six_le_fifty
  have hA (i : I) : Nat.card (A i) = 5040 := by
    have horbit : orbit Al (a i) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro c
      exact mem_orbit_iff.mpr (MulAction.exists_smul_eq Al (a i) c)
    have hindex : (K₀ i).index = 10 := by
      change (stabilizer Al (a i)).index = 10
      rw [index_stabilizer, horbit, Set.ncard_univ, Nat.card_fin]
    have hAl : Nat.card Al = 1814400 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide +kernel
    have hK := (K₀ i).card_mul_index
    rw [hindex, hAl] at hK
    have hmapK : Nat.card (K i) = Nat.card (K₀ i) :=
      Subgroup.card_map_of_injective Al.subtype_injective
    have hp := ((J i).subgroupOf (K i)).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hJK i)).toEquiv,
      (hJ i).1.1, Subgroup.index_eq_card] at hp
    change 36 * Nat.card (A i) = Nat.card (K i) at hp
    rw [hmapK] at hp
    omega
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (Σ i : I, A i) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ i : I, Nat.card (A i) := Nat.card_sigma
    _ = 5040 * Nat.card I := by
      simp only [hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Nat.card_eq_fintype_card, Nat.mul_comm]
      rfl
    _ ≤ 252000 := Nat.mul_le_mul_left _ hIcard

/-- The normalizer charts cover the simple groups of order 360. -/
theorem order_three_hundred_sixty_simple_classes_le_252000 :
    gWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 360 ≤ 252000 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcover : classesWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 360 ⊆
      classesWith HasRegularSylowThreeDegreeTen 360 := by
    rintro _ ⟨G, ⟨hG, hGsimple⟩, rfl⟩
    let : IsSimpleGroup G := hGsimple
    have h3 := order_three_hundred_sixty_simple_card_sylow_three hG
    have hIndex := order_three_hundred_sixty_simple_index_ge_six hG
    refine ⟨G, ⟨hG, hGsimple, h3, fun P => ?_⟩, rfl⟩
    exact exists_sylow_three_regular_label_of_order_three_hundred_sixty hG h3
      (fun hx hp hq => order_three_hundred_sixty_simple_sylow_three_ti hG hIndex hx hp hq) P
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    order_three_hundred_sixty_regular_sylow_three_classes_le_252000


end Erdos1160

/--
info: 'Erdos1160.order_three_hundred_sixty_simple_classes_le_252000' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_hundred_sixty_simple_classes_le_252000
