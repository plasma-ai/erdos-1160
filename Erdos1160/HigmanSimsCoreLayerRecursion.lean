module

public import Erdos1160.HigmanSimsFullPrefixRadices
public import Erdos1160.HigmanSimsSortedLayerRadices

/-!
# Recursive sorted markings in the ordinary lower central series
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped BigOperators commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- Projection of an actual lower central term into its ordinary factor.
Index `n` denotes weight `n+1`. -/
def simsOrdinaryLayerProject (G : Type*) [Group G] (n : ℕ) :
    simsOrdinaryCentralTerm G n →* SimsOrdinaryLayer G n :=
  QuotientGroup.mk' _

/-- Actual ordered lifts and exact prefix radices of one ordinary factor. -/
structure SimsMarkedOrdinaryLayer (G : Type*) [Group G] (n : ℕ) where
  size : ℕ
  mark : Fin size → simsOrdinaryCentralTerm G n
  radixExponent : Fin size → ℕ
  radix_pos : ∀ i, 0 < radixExponent i
  generates : closure (Set.range (simsOrdinaryLayerProject G n ∘ mark)) = ⊤
  relIndex : ∀ i : Fin size,
    (generatorPrefix (simsOrdinaryLayerProject G n ∘ mark) i.val).relIndex
      (generatorPrefix (simsOrdinaryLayerProject G n ∘ mark) (i.val + 1)) = 2 ^ radixExponent i

/-- The radix exponents in their chosen order record the layer composition. -/
def SimsMarkedOrdinaryLayer.radixComposition {n : ℕ} (L : SimsMarkedOrdinaryLayer G n) :
    Composition (∑ i, L.radixExponent i) :=
  ⟨List.ofFn L.radixExponent, fun {a} ha => (List.forall_mem_ofFn_iff.mpr L.radix_pos) a ha,
    List.sum_ofFn (f := L.radixExponent)⟩

@[simp]
theorem SimsMarkedOrdinaryLayer.radixComposition_blocks {n : ℕ} (L : SimsMarkedOrdinaryLayer G n) :
    L.radixComposition.blocks = List.ofFn L.radixExponent := rfl

/-- The actual layer order is the product of its prefix radices. -/
theorem SimsMarkedOrdinaryLayer.card_eq [Finite G] {n : ℕ} (L : SimsMarkedOrdinaryLayer G n) :
    Nat.card (SimsOrdinaryLayer G n) = 2 ^ ∑ i, L.radixExponent i := by
  have h := card_eq_prod_of_generatorPrefix_relIndex (simsOrdinaryLayerProject G n ∘ L.mark)
    (fun i => 2 ^ L.radixExponent i) L.generates L.relIndex
  rwa [Finset.prod_pow_eq_pow_sum] at h

/-- The chosen raw lifts cover the actual term modulo its successor. -/
theorem SimsMarkedOrdinaryLayer.lifts_cover {n : ℕ} (L : SimsMarkedOrdinaryLayer G n) :
    simsOrdinaryCentralTerm G n ≤ closure (Set.range fun i => (L.mark i : G)) ⊔
      simsOrdinaryCentralTerm G (n + 1) :=
  (simsOrdinaryLayer_lifts_sup_eq L.mark L.generates).ge

/-- There are no chosen positions at or beyond a trivial lower central term. -/
theorem SimsMarkedOrdinaryLayer.size_eq_zero_of_term_eq_bot {n : ℕ}
    (L : SimsMarkedOrdinaryLayer G n) (hbot : simsOrdinaryCentralTerm G n = ⊥) : L.size = 0 := by
  by_contra hn
  let i : Fin L.size := ⟨0, Nat.pos_of_ne_zero hn⟩
  have htrivial (g : SimsOrdinaryLayer G n) : g = 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ g
    have h₀ : (x : G) ∈ (⊥ : Subgroup G) := by
      rw [← hbot]
      exact x.property
    have h₁ : x = 1 := Subtype.ext (Subgroup.mem_bot.mp h₀)
    rw [h₁, map_one]
  have hle : generatorPrefix (simsOrdinaryLayerProject G n ∘ L.mark) (i.val + 1) ≤
      generatorPrefix (simsOrdinaryLayerProject G n ∘ L.mark) i.val := by
    intro g _
    rw [htrivial g]
    exact one_mem _
  have hidx := Subgroup.relIndex_eq_one.mpr hle
  exact (ne_of_gt (Nat.one_lt_pow (L.radix_pos i).ne' (by decide : 1 < (2 : ℕ))))
    ((L.relIndex i).symm.trans hidx)

/-- Translate exact representatives and their prefix indices along compatible
isomorphisms of the terms and their factors. -/
noncomputable def SimsMarkedOrdinaryLayer.transport {n : ℕ} (L : SimsMarkedOrdinaryLayer G n)
    (e : simsOrdinaryCentralTerm G n ≃* simsOrdinaryCentralTerm H n)
    (E : SimsOrdinaryLayer G n ≃* SimsOrdinaryLayer H n)
    (he : ∀ a, E (simsOrdinaryLayerProject G n a) = simsOrdinaryLayerProject H n (e a)) :
    SimsMarkedOrdinaryLayer H n := by
  let u := simsOrdinaryLayerProject G n ∘ L.mark
  let v := simsOrdinaryLayerProject H n ∘ e ∘ L.mark
  have hmark : E.toMonoidHom ∘ u = v := funext fun i => he (L.mark i)
  have hv : closure (Set.range v) = ⊤ := by
    have h := congrArg (Subgroup.map E.toMonoidHom) L.generates
    change (closure (Set.range u)).map E.toMonoidHom =
      (⊤ : Subgroup (SimsOrdinaryLayer G n)).map E.toMonoidHom at h
    rwa [MonoidHom.map_closure, ← Set.range_comp, hmark,
      Subgroup.map_top_of_surjective E.toMonoidHom E.surjective] at h
  refine ⟨L.size, e ∘ L.mark, L.radixExponent, L.radix_pos, hv, fun i => ?_⟩
  change (generatorPrefix v i.val).relIndex (generatorPrefix v (i.val + 1)) = _
  rw [← hmark]
  exact (simsGeneratorPrefix_relIndex_equiv E u i).trans (L.relIndex i)

/-- A recursive successor retains its selected pair code and the raw
commutator represented by each of the selected labels. -/
structure SimsMarkedOrdinaryLayerStep {n b : ℕ} (L : SimsMarkedOrdinaryLayer G n) (x : Fin b → G) where
  next : SimsMarkedOrdinaryLayer G (n + 1)
  selected : SimsOrderedPairSelection L.size b next.size
  mark_eq : ∀ i,
    next.mark i = simsSuccessorPairLift (L.mark (simsOrderedPairLabel selected i).1)
      (x (simsOrderedPairLabel selected i).2)

/-- Select the next layer from the raw previous-lift/core brackets in
row-major order and compute its relative indices in that actual order. -/
theorem nonempty_simsMarkedOrdinaryLayerStep [Finite G] {n b : ℕ} (hG : IsPGroup 2 G)
    (L : SimsMarkedOrdinaryLayer G n) (x : Fin b → G) (hx : closure (Set.range x) = ⊤) :
    Nonempty (SimsMarkedOrdinaryLayerStep L x) := by
  let A := SimsOrdinaryLayer G (n + 1)
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := (simsOrdinaryLayer_isMulCommutative G (n + 1)).is_comm.comm }
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M := simsOrdinaryCentralTerm G (n + 1)
  let N := (simsOrdinaryCentralTerm G (n + 2)).subgroupOf M
  have hA : IsPGroup 2 A := (hG.to_subgroup M).to_quotient N
  obtain ⟨m, hm⟩ := hA.exists_card_eq
  let marks (p : Fin L.size × Fin b) : A := simsSuccessorPairMark (L.mark p.1) (x p.2)
  let flat : Fin (L.size * b) → A := marks ∘ finProdFinEquiv.symm
  have hgen : closure (Set.range flat) = ⊤ := by
    change closure (Set.range (marks ∘ finProdFinEquiv.symm)) = ⊤
    rw [Set.range_comp, finProdFinEquiv.symm.surjective.range_eq, Set.image_univ]
    exact simsSuccessorPairMarks_generate L.mark x hx L.lifts_cover
  obtain ⟨s, _, r, _, hpos, hg, _, hr, _⟩ :=
    exists_simsSortedLayerRadices_of_generating_tuple flat hgen hm
  let lift (i : Fin (Group.rank A)) : simsOrdinaryCentralTerm G (n + 1) :=
    simsSuccessorPairLift (L.mark (simsOrderedPairLabel s i).1) (x (simsOrderedPairLabel s i).2)
  let next : SimsMarkedOrdinaryLayer G (n + 1) :=
    ⟨Group.rank A, lift, r, hpos, hg, hr⟩
  exact ⟨⟨next, s, fun _ => rfl⟩⟩

/-- Recurse from the chosen weight-two lifts using the same fixed core tuple. -/
noncomputable def simsCoreSortedLayers [Finite G] (hG : IsPGroup 2 G) {b : ℕ}
    (x : Fin b → G) (hx : closure (Set.range x) = ⊤) (initial : SimsMarkedOrdinaryLayer G 1) :
    (n : ℕ) → SimsMarkedOrdinaryLayer G (n + 1)
  | 0 => initial
  | n + 1 => (Classical.choice (nonempty_simsMarkedOrdinaryLayerStep hG
      (simsCoreSortedLayers hG x hx initial n) x hx)).next

/-- The selected code is the subset chosen in the same successor step that
defines the next actual marking. -/
noncomputable def simsCoreSortedLayerPairCode [Finite G] (hG : IsPGroup 2 G) {b : ℕ}
    (x : Fin b → G) (hx : closure (Set.range x) = ⊤) (initial : SimsMarkedOrdinaryLayer G 1) (n : ℕ) :
    SimsOrderedPairSelection (simsCoreSortedLayers hG x hx initial n).size b
      (simsCoreSortedLayers hG x hx initial (n + 1)).size :=
  (Classical.choice (nonempty_simsMarkedOrdinaryLayerStep hG
    (simsCoreSortedLayers hG x hx initial n) x hx)).selected

/-- The recursive layer uses the actual commutator at each decoded position. -/
theorem simsCoreSortedLayers_mark_eq [Finite G] (hG : IsPGroup 2 G) {b : ℕ}
    (x : Fin b → G) (hx : closure (Set.range x) = ⊤) (initial : SimsMarkedOrdinaryLayer G 1) (n : ℕ)
    (i : Fin (simsCoreSortedLayers hG x hx initial (n + 1)).size) :
    (simsCoreSortedLayers hG x hx initial (n + 1)).mark i =
      simsSuccessorPairLift
        ((simsCoreSortedLayers hG x hx initial n).mark
          (simsOrderedPairLabel (simsCoreSortedLayerPairCode hG x hx initial n) i).1)
        (x (simsOrderedPairLabel (simsCoreSortedLayerPairCode hG x hx initial n) i).2) :=
  (Classical.choice (nonempty_simsMarkedOrdinaryLayerStep hG
    (simsCoreSortedLayers hG x hx initial n) x hx)).mark_eq i

/-- The infinite indexing convention retains no labels beyond a nilpotence cutoff. -/
theorem simsCoreSortedLayers_eventually_empty [Finite G] (hG : IsPGroup 2 G) {b : ℕ}
    (x : Fin b → G) (hx : closure (Set.range x) = ⊤) (initial : SimsMarkedOrdinaryLayer G 1) :
    ∃ N, ∀ n, N ≤ n → (simsCoreSortedLayers hG x hx initial n).size = 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨N, hN⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hG.isNilpotent
  refine ⟨N, fun n hn => (simsCoreSortedLayers hG x hx initial n).size_eq_zero_of_term_eq_bot ?_⟩
  have hle : simsOrdinaryCentralTerm G (n + 1) ≤ simsOrdinaryCentralTerm G N :=
    (⊤ : Subgroup G).lowerCentralSeries_antitone (hn.trans (Nat.le_succ n))
  exact le_bot_iff.mp (hle.trans_eq hN)

section Ambient

variable [Group.IsNilpotent G]

/-- The term and layer equivalences for a prescribed core preserve actual
quotient representatives. -/
theorem simsCoreLayerEquiv_project (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    (n : ℕ) (a : simsOrdinaryCentralTerm C (n + 1)) :
    simsCoreLayerEquiv C h₂ n (simsOrdinaryLayerProject C (n + 1) a) =
      simsOrdinaryLayerProject G (n + 1) (simsCoreTermEquiv C h₂ n a) := rfl

/-- A prescribed ambient second-layer marking can be pulled back to the core
without changing its ordering, radix exponents, or actual representatives. -/
noncomputable def SimsMarkedOrdinaryLayer.toCore {n : ℕ} (L : SimsMarkedOrdinaryLayer G (n + 1))
    (C : Subgroup G) (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2) :
    SimsMarkedOrdinaryLayer C (n + 1) := by
  let e := simsCoreTermEquiv C h₂ n
  let E := simsCoreLayerEquiv C h₂ n
  refine L.transport e.symm E.symm (fun a => ?_)
  apply E.injective
  rw [E.apply_symm_apply]
  exact ((simsCoreLayerEquiv_project C h₂ n (e.symm a)).trans
    (congrArg (simsOrdinaryLayerProject G (n + 1)) (e.apply_symm_apply a))).symm

/-- The raw ambient representatives of the pulled-back marking are unchanged. -/
theorem SimsMarkedOrdinaryLayer.toCore_mark_val {n : ℕ} (L : SimsMarkedOrdinaryLayer G (n + 1))
    (C : Subgroup G) (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    (i : Fin L.size) : (((L.toCore C h₂).mark i : C) : G) = (L.mark i : G) := by
  let e := simsCoreTermEquiv C h₂ n
  change (((e.symm (L.mark i)) : C) : G) = (L.mark i : G)
  exact (simsCoreTermEquiv_apply_val C h₂ n (e.symm (L.mark i))).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply (L.mark i)))

/-- The recursive core choices are exact ambient layer markings in all
weights at least two. -/
noncomputable def simsCoreSortedAmbientLayers [Finite G] (hG : IsPGroup 2 G) (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    {b : ℕ} (x : Fin b → C) (hx : closure (Set.range x) = ⊤)
    (initial : SimsMarkedOrdinaryLayer C 1) (n : ℕ) : SimsMarkedOrdinaryLayer G (n + 1) :=
  (simsCoreSortedLayers (hG.to_subgroup C) x hx initial n).transport
    (simsCoreTermEquiv C h₂ n) (simsCoreLayerEquiv C h₂ n) (simsCoreLayerEquiv_project C h₂ n)

/-- Ambient transport of the recursive choices preserves the raw commutators
at the same decoded positions. -/
theorem simsCoreSortedAmbientLayers_mark_eq [Finite G] (hG : IsPGroup 2 G) (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    {b : ℕ} (x : Fin b → C) (hx : closure (Set.range x) = ⊤)
    (initial : SimsMarkedOrdinaryLayer C 1) (n : ℕ)
    (i : Fin (simsCoreSortedAmbientLayers hG C h₂ x hx initial (n + 1)).size) :
    let p := simsOrderedPairLabel (simsCoreSortedLayerPairCode (hG.to_subgroup C) x hx initial n) i
    (simsCoreSortedAmbientLayers hG C h₂ x hx initial (n + 1)).mark i =
      simsSuccessorPairLift ((simsCoreSortedAmbientLayers hG C h₂ x hx initial n).mark p.1) (x p.2 : G) := by
  let hC := hG.to_subgroup C
  let p := simsOrderedPairLabel (simsCoreSortedLayerPairCode hC x hx initial n) i
  let u := (simsCoreSortedLayers hC x hx initial n).mark p.1
  change simsCoreTermEquiv C h₂ (n + 1) ((simsCoreSortedLayers hC x hx initial (n + 1)).mark i) =
    simsSuccessorPairLift (simsCoreTermEquiv C h₂ n u) (x p.2 : G)
  have hm := simsCoreSortedLayers_mark_eq hC x hx initial n i
  refine (congrArg (simsCoreTermEquiv C h₂ (n + 1)) hm).trans ?_
  apply Subtype.ext
  change (simsCoreTermEquiv C h₂ (n + 1) (simsSuccessorPairLift u (x p.2)) : G) =
    ⁅(simsCoreTermEquiv C h₂ n u : G), (x p.2 : G)⁆
  rw [simsCoreTermEquiv_apply_val, simsCoreTermEquiv_apply_val]
  exact map_commutatorElement C.subtype (u : C) (x p.2)

/-- No ambient labels occur beyond the same finite cutoff as the core labels. -/
theorem simsCoreSortedAmbientLayers_eventually_empty [Finite G] (hG : IsPGroup 2 G) (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    {b : ℕ} (x : Fin b → C) (hx : closure (Set.range x) = ⊤) (initial : SimsMarkedOrdinaryLayer C 1) :
    ∃ N, ∀ n, N ≤ n → (simsCoreSortedAmbientLayers hG C h₂ x hx initial n).size = 0 :=
  simsCoreSortedLayers_eventually_empty (hG.to_subgroup C) x hx initial

/-- Combine a prescribed first and second ambient marking with the
recursively selected later layers of the fixed core. -/
noncomputable def simsCoreSortedGlobalLayers [Finite G] (hG : IsPGroup 2 G) (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    {b : ℕ} (x : Fin b → C) (hx : closure (Set.range x) = ⊤)
    (first : SimsMarkedOrdinaryLayer G 0) (second : SimsMarkedOrdinaryLayer G 1) :
    (n : ℕ) → SimsMarkedOrdinaryLayer G n
  | 0 => first
  | n + 1 => simsCoreSortedAmbientLayers hG C h₂ x hx (second.toCore C h₂) n

/-- Neither the order nor the actual raw representatives of the prescribed
second layer are changed by transporting through the core. -/
theorem simsCoreSortedGlobalLayers_second_mark [Finite G] (hG : IsPGroup 2 G) (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    {b : ℕ} (x : Fin b → C) (hx : closure (Set.range x) = ⊤)
    (first : SimsMarkedOrdinaryLayer G 0) (second : SimsMarkedOrdinaryLayer G 1) (i : Fin second.size) :
    (simsCoreSortedGlobalLayers hG C h₂ x hx first second 1).mark i = second.mark i :=
  (simsCoreTermEquiv C h₂ 0).apply_symm_apply (second.mark i)

/-- The complete family of ordinary markings has finite support. -/
theorem simsCoreSortedGlobalLayers_eventually_empty [Finite G] (hG : IsPGroup 2 G) (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    {b : ℕ} (x : Fin b → C) (hx : closure (Set.range x) = ⊤)
    (first : SimsMarkedOrdinaryLayer G 0) (second : SimsMarkedOrdinaryLayer G 1) :
    ∃ N, ∀ n, N ≤ n → (simsCoreSortedGlobalLayers hG C h₂ x hx first second n).size = 0 := by
  obtain ⟨N, hN⟩ := simsCoreSortedAmbientLayers_eventually_empty hG C h₂ x hx (second.toCore C h₂)
  refine ⟨N + 1, fun n hn => ?_⟩
  cases n with
  | zero => exact (Nat.not_succ_le_zero N hn).elim
  | succ n => exact hN n (Nat.le_of_succ_le_succ hn)

end Ambient

end Erdos1160.Higman
