module

public import Erdos1160.HigmanSimsInverseFirstCoreChart
public import Erdos1160.HigmanOrdinarySimsFlag
import all Erdos1160.HigmanJacobiRankTwoStrictBasis
import Erdos1160.RankTwoGroup
import Erdos1160.ExponentTwoLayerBranching
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

meta import Lean.Elab.Tactic.Omega

/-!
# First and second ordinary markings in the prescribed Sims order
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open CyclicChartAttachment Subgroup PrimePresentation Module
open scoped commutatorElement

local notation "𝔽₂" => ZMod 2

variable {G : Type*} [Group G] [Finite G]

private def ordinaryBinaryProjection (G : Type*) [Group G] (j : ℕ) :
    SimsOrdinaryLayer G j →* ExponentTwoLayerQuotient (simsOrdinaryCentralTerm G j) :=
  QuotientGroup.lift _ (QuotientGroup.mk' _) fun u hu =>
    (QuotientGroup.eq_one_iff _).mpr (show (u : G) ∈ exponentTwoLayer (simsOrdinaryCentralTerm G j) from
      (le_sup_left : ⁅simsOrdinaryCentralTerm G j, ⊤⁆ ≤ exponentTwoLayer (simsOrdinaryCentralTerm G j)) hu)

private noncomputable def markedLayerOfBasis (hG : IsPGroup 2 G) {j d : ℕ}
    (v : Fin d → simsOrdinaryCentralTerm G j)
    (B : Basis (Fin d) 𝔽₂ (ExponentTwoLayerSpace (simsOrdinaryCentralTerm G j)))
    (hv : ∀ i, Additive.ofMul (ordinaryBinaryProjection G j (simsOrdinaryLayerProject G j (v i))) = B i)
    (hg : closure (Set.range (simsOrdinaryLayerProject G j ∘ v)) = ⊤) : SimsMarkedOrdinaryLayer G j := by
  classical
  let w := simsOrdinaryLayerProject G j ∘ v
  let φ := B.equivFun.toAddEquiv.toMultiplicative.toMonoidHom.comp (ordinaryBinaryProjection G j)
  have hw (i : Fin d) : φ (w i) = Multiplicative.ofAdd ((Pi.basisFun 𝔽₂ (Fin d)) i) := by
    apply Multiplicative.toAdd.injective
    change B.equivFun (Additive.ofMul (ordinaryBinaryProjection G j (simsOrdinaryLayerProject G j (v i)))) = _
    rw [hv i]
    funext k
    simp [Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  let hcard := ((hG.to_subgroup (simsOrdinaryCentralTerm G j)).to_quotient
    ((simsOrdinaryCentralTerm G (j+1)).subgroupOf (simsOrdinaryCentralTerm G j))).exists_card_eq
  let h := exists_simsRelativeIndexExponents w hcard.choose_spec hg (simsGeneratorPrefix_lt_of_binary_marks φ _ w hw)
  exact ⟨d, v, h.choose, h.choose_spec.1, hg, h.choose_spec.2.1⟩

private theorem firstBasis_generates (hG : IsPGroup 2 G) {d : ℕ} (v : Fin d → G)
    (B : Basis (Fin d) 𝔽₂ (FirstSpace G)) (hv : ∀ i, firstClass (v i) = B i) :
    closure (Set.range v) = ⊤ := by
  let C := closure (Set.range v)
  let q := (QuotientGroup.mk' ((exponentTwoLayer (⊤ : Subgroup G)).subgroupOf (⊤ : Subgroup G))).comp
    (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  have hk : q.ker = frattini G := by
    rw [← exponentTwoLayer_top_eq_frattini hG]
    ext x
    exact QuotientGroup.eq_one_iff _
  have ht : C.map q = ⊤ := by
    let W : Submodule 𝔽₂ (FirstSpace G) := AddSubgroup.toZModSubmodule 2 (C.map q).toAddSubgroup
    have hle : Submodule.span 𝔽₂ (Set.range B) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [← hv]
      exact mem_map_of_mem q (subset_closure (Set.mem_range_self i))
    rw [B.span_eq] at hle
    exact top_unique fun z _ => hle (show Additive.ofMul z ∈ (⊤ : Submodule 𝔽₂ (FirstSpace G)) from Submodule.mem_top)
  apply frattini_nongenerating
  change C ⊔ frattini G = ⊤
  rw [← hk, ← Subgroup.comap_map_eq, ht, comap_top]

omit [Finite G] in
private theorem firstClass_surjective : Function.Surjective (firstClass (G := G)) := by
  intro z
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective ((SecondLayer G).subgroupOf (⊤ : Subgroup G)) z.toMul
  exact ⟨g.val, congrArg Additive.ofMul hg⟩

/-- The original core lifts occur in their original order at the start of a minimal first marking. -/
theorem exists_simsFirstMarking_with_flag (hG : IsPGroup 2 G)
    {β : FirstSpace G →ₗ[𝔽₂] FirstSpace G →ₗ[𝔽₂] OrdinaryLeadingSpace G}
    {l : List (FirstSpace G)} (flag : SimsFlag β l) (x : Fin l.length → G)
    (hx : ∀ i, firstClass (x i) = simsGenerator l i) :
    ∃ (M : SimsMarkedOrdinaryLayer G 0) (core : Fin l.length ↪o Fin M.size),
      M.size = Group.rank G ∧ (∀ i, (core i).val = i.val) ∧ ∀ i, (M.mark (core i) : G) = x i := by
  classical
  let : Finite (FirstSpace G) := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : FiniteDimensional 𝔽₂ (FirstSpace G) := Module.Finite.of_finite
  have hrange : Set.range (simsGenerator l) = {v | v ∈ l} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact List.mem_reverse.mp (List.getElem_mem _)
    · intro hv
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hv)
      exact ⟨⟨i, by simpa using hi⟩, he⟩
  have hli : LinearIndependent 𝔽₂ (simsGenerator l) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_fin, hrange]
    exact flag.finrank_listSpan.symm
  have hdim : finrank 𝔽₂ (FirstSpace G) = Group.rank G := by
    have h := exponentTwoLayer_relIndex (⊤ : Subgroup G)
    rw [relIndex_top_right, index_exponentTwoLayer_top_of_isPGroup hG] at h
    exact Nat.pow_right_injective (by decide : 1 < 2) h.symm
  obtain ⟨hle, B, hB⟩ := exists_basis_prefix (simsGenerator l) hli hdim
  let core := Fin.castLEOrderEmb hle
  let v (i : Fin (Group.rank G)) : G :=
    if h : i.val < l.length then x ⟨i.val, h⟩ else (firstClass_surjective (B i)).choose
  have hv (i : Fin (Group.rank G)) : firstClass (v i) = B i := by
    dsimp only [v]
    split
    next h =>
      exact (hx ⟨i.val,h⟩).trans (hB ⟨i.val,h⟩).symm
    next => exact (firstClass_surjective (B i)).choose_spec
  let v' (i : Fin (Group.rank G)) : simsOrdinaryCentralTerm G 0 := ⟨v i, mem_top _⟩
  have hgen : closure (Set.range v') = ⊤ := by
    apply Subgroup.map_injective (simsOrdinaryCentralTerm G 0).subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, Subgroup.range_subtype]
    exact firstBasis_generates hG v B hv
  have hq := congrArg (Subgroup.map (simsOrdinaryLayerProject G 0)) hgen
  have hs : Function.Surjective (simsOrdinaryLayerProject G 0) := QuotientGroup.mk'_surjective _
  rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, MonoidHom.range_eq_top.mpr hs] at hq
  let M := markedLayerOfBasis hG v' B (fun i => hv i) hq
  refine ⟨M, core, rfl, fun i => rfl, fun i => ?_⟩
  change v (Fin.castLE hle i) = x i
  simp [v, i.isLt]

private theorem rank_of_layerBasis {j d : ℕ}
    (v : Fin d → simsOrdinaryCentralTerm G j)
    (B : Basis (Fin d) 𝔽₂ (ExponentTwoLayerSpace (simsOrdinaryCentralTerm G j)))
    (hg : closure (Set.range (simsOrdinaryLayerProject G j ∘ v)) = ⊤) :
    Group.rank (SimsOrdinaryLayer G j) = d := by
  classical
  let w := simsOrdinaryLayerProject G j ∘ v
  have hgen : closure (↑(Finset.univ.image w) : Set (SimsOrdinaryLayer G j)) = ⊤ := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hg
  have hupper := (Group.rank_le hgen).trans (Finset.card_image_le (f := w))
  have hsurj : Function.Surjective (ordinaryBinaryProjection G j) := by
    intro y
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective _ y
    exact ⟨simsOrdinaryLayerProject G j x, hx⟩
  let e := B.equivFun.toAddEquiv.toMultiplicative
  have hlower := Group.rank_le_of_surjective (e.toMonoidHom.comp (ordinaryBinaryProjection G j)) (e.surjective.comp hsurj)
  rw [rank_binary_coordinates] at hlower
  exact le_antisymm (by simpa using hupper) hlower

/-- An ordered defining basis lifts to the exact inverse-first commutators in the second marking. -/
theorem exists_simsSecondMarking_with_basis (hG : IsPGroup 2 G) {s r : ℕ} (x : Fin s → G)
    (a b : Fin r → Fin s) (B : Basis (Fin r) 𝔽₂ (OrdinaryLeadingSpace G))
    (hB : ∀ j, B j = ordinaryCommutatorClass (x (a j)) (x (b j))) :
    ∃ (M : SimsMarkedOrdinaryLayer G 1) (hr : M.size = r),
      M.size = Group.rank (SimsOrdinaryLayer G 1) ∧
        ∀ j : Fin M.size, (M.mark j : G) =
          inverseFirstCommutator (x (a (Fin.cast hr j))) (x (b (Fin.cast hr j))) := by
  let v (j : Fin r) : simsOrdinaryCentralTerm G 1 := simsDerivedCommutator (x (a j))⁻¹ (x (b j))⁻¹
  have hp (j : Fin r) : simsOrdinaryLayerProject G 1 (v j) = ordinarySecondCommutator (x (a j)) (x (b j)) :=
    ordinarySecondCommutator_inv_inv _ _
  have hv (j : Fin r) : Additive.ofMul (ordinaryBinaryProjection G 1 (simsOrdinaryLayerProject G 1 (v j))) = B j := by
    rw [hp, hB]
    rfl
  have hgen : closure (Set.range (simsOrdinaryLayerProject G 1 ∘ v)) = ⊤ := by
    rw [show simsOrdinaryLayerProject G 1 ∘ v = _ from funext hp]
    exact ordinarySimsDefiningBasis_generates hG (x ∘ a) (x ∘ b) B hB
  exact ⟨markedLayerOfBasis hG v B hv hgen, rfl, (rank_of_layerBasis v B hgen).symm, fun _ => rfl⟩

/-- The first two ordinary layers retain the least Sims core, the ordering of its defining
pairs, their actual inverse-first words, and all positive relative indices. -/
structure SimsPrescribedFirstSecond (G : Type*) [Group G] [Finite G] where
  pairing : FirstSpace G →ₗ[𝔽₂] FirstSpace G →ₗ[𝔽₂] OrdinaryLeadingSpace G
  pairing_eq : ∀ u v : G, pairing (firstClass u) (firstClass v) = ordinaryCommutatorClass u v
  flag : List (FirstSpace G)
  alternating : ∀ x, pairing x x = 0
  isFlag : SimsFlag pairing flag
  full : simsBracketPrefix pairing flag flag.length = ⊤
  minimal : ∀ U : Submodule 𝔽₂ (FirstSpace G), Submodule.map₂ pairing U U = ⊤ → flag.length ≤ finrank 𝔽₂ U
  x : Fin flag.length → G
  first : SimsMarkedOrdinaryLayer G 0
  core : Fin flag.length ↪o Fin first.size
  first_rank : first.size = Group.rank G
  core_val : ∀ i, (core i).val = i.val
  first_class : ∀ i, firstClass (x i) = simsGenerator flag i
  first_mark : ∀ i, (first.mark (core i) : G) = x i
  second : SimsMarkedOrdinaryLayer G 1
  second_rank : second.size = Group.rank (SimsOrdinaryLayer G 1)
  a : Fin second.size → Fin flag.length
  b : Fin second.size → Fin flag.length
  lt : ∀ j, a j < b j
  order : SimsDefiningIndex pairing flag ≃ Fin second.size
  order_val : ∀ p, (order p).val = finrank 𝔽₂ (simsBracketPrefix pairing flag p.1.val) + p.2.val
  later : ∀ p, b (order p) = p.1
  basis : Basis (Fin second.size) 𝔽₂ (OrdinaryLeadingSpace G)
  basis_eq : ∀ j, basis j = ordinaryCommutatorClass (x (a j)) (x (b j))
  second_mark : ∀ j, (second.mark j : G) = inverseFirstCommutator (x (a j)) (x (b j))

theorem nonempty_simsPrescribedFirstSecond (hG : IsPGroup 2 G) : Nonempty (SimsPrescribedFirstSecond G) := by
  let : Finite (OrdinaryLeadingSpace G) := finite_exponentTwoLayerSpace (commutator G)
  let : FiniteDimensional 𝔽₂ (OrdinaryLeadingSpace G) := Module.Finite.of_finite
  let : Finite (FirstSpace G) := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : FiniteDimensional 𝔽₂ (FirstSpace G) := Module.Finite.of_finite
  obtain ⟨β, halt, hcomm⟩ := exists_ordinaryLeadingCommutatorPairing G
  have hspan : Submodule.map₂ β ⊤ ⊤ = ⊤ := by
    apply top_unique
    rw [← ordinaryLeadingCommutatorPairing_span_eq_top β hcomm]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact Submodule.apply_mem_map₂ β Submodule.mem_top Submodule.mem_top
  obtain ⟨l, hflag, hspanCore, hmin⟩ := exists_simsFlag β halt hspan
  have hfull : simsBracketPrefix β l l.length = ⊤ := by
    simpa only [simsBracketPrefix, simsPrefix_length] using hspanCore
  choose x hx using fun i : Fin l.length => firstClass_surjective (G := G) (simsGenerator l i)
  obtain ⟨piv, B, hB⟩ := exists_simsLeadingBasis β halt l hfull
  obtain ⟨e, he⟩ := exists_simsDefiningOrder β l
  obtain ⟨first, core, hrank, hval, hfirst⟩ := exists_simsFirstMarking_with_flag hG hflag x hx
  let r := finrank 𝔽₂ (simsBracketPrefix β l l.length)
  let a (j : Fin r) := Fin.castLE (e.symm j).1.isLt.le (piv (e.symm j).1 (e.symm j).2)
  let b (j : Fin r) := (e.symm j).1
  have hab (j : Fin r) : a j < b j := (piv (e.symm j).1 (e.symm j).2).isLt
  let D := B.reindex e
  have hD (j : Fin r) : D j = ordinaryCommutatorClass (x (a j)) (x (b j)) := by
    simp only [D, Basis.reindex_apply, hB]
    change β (simsGenerator l (a j)) (simsGenerator l (b j)) = _
    rw [← hx, ← hx, hcomm]
  obtain ⟨second, hs, hsrank, hsecond⟩ := exists_simsSecondMarking_with_basis hG x a b D hD
  let f := finCongr hs
  refine ⟨⟨β, hcomm, l, halt, hflag, hfull, hmin, x, first, core, hrank, hval, hx, hfirst, second, hsrank,
    a ∘ f, b ∘ f, fun j => hab (f j), e.trans f.symm, he, ?_, D.reindex f.symm, (fun j => by simpa only [Basis.reindex_apply, Equiv.symm_symm, Function.comp_apply] using hD (f j)), hsecond⟩⟩
  intro p
  change (e.symm (f (f.symm (e p)))).1 = p.1
  rw [f.apply_symm_apply, e.symm_apply_apply]

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.nonempty_simsPrescribedFirstSecond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.nonempty_simsPrescribedFirstSecond
