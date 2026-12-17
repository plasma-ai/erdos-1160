module

public import Erdos1160.HigmanSimsPrescribedFirstSecond
public import Erdos1160.HigmanSimsPaidCurrentSites
import Erdos1160.HigmanSimsSelectedThirdLeadingRepresentatives
import Erdos1160.HigmanSimsSelectedSecondPivotRows
import Erdos1160.RankTwoGroup

/-!
# Actual finite binary groups admit bounded charts on the least Sims core
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G]

namespace SimsPrescribedFirstSecond

variable (S : SimsPrescribedFirstSecond G)

/-- The full pair family with the specified least core generates each ordinary successor
of degree at least three. -/
theorem successorPairMarks_generate (hG : IsPGroup 2 G) {n : ℕ}
    (M : SimsMarkedOrdinaryLayer G (n + 1)) :
    closure (Set.range fun p : Fin M.size × Fin S.flag.length =>
      simsSuccessorPairMark (M.mark p.1) (S.x p.2)) = ⊤ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  let C := closure (Set.range S.x)
  let x (k : Fin S.flag.length) : C := ⟨S.x k, subset_closure (Set.mem_range_self k)⟩
  have hx : closure (Set.range x) = ⊤ := by
    apply Subgroup.map_injective C.subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, Subgroup.range_subtype]
    rfl
  have h₂ := simsCore_second_layer_le_sup_of_definingBasis hG C (S.x ∘ S.a) (S.x ∘ S.b)
    (fun j => (x (S.a j)).property) (fun j => (x (S.b j)).property) S.basis S.basis_eq
  let M' := M.toCore C h₂
  have hfull := simsCoreSuccessorPairMarks_generate_ambient C h₂ M'.mark x hx M'.lifts_cover
  have he (j : Fin M.size) : simsCoreTermEquiv C h₂ n (M'.mark j) = M.mark j :=
    (simsCoreTermEquiv C h₂ n).apply_symm_apply (M.mark j)
  have hmarks : (fun p : Fin M.size × Fin S.flag.length =>
      simsSuccessorPairMark (simsCoreTermEquiv C h₂ n (M'.mark p.1)) (x p.2 : G)) =
      (fun p : Fin M.size × Fin S.flag.length => simsSuccessorPairMark (M.mark p.1) (S.x p.2)) := by
    funext p
    rw [he]
  exact (congrArg (fun f => closure (Set.range f)) hmarks).symm.trans hfull

/-- The subset of third-layer rows through each second mark's later defining
index generates the actual ordinary factor. -/
theorem selectedThird_generate (hG : IsPGroup 2 G) :
    closure (Set.range fun p : {p : Fin S.second.size × Fin S.flag.length // p.2 ≤ S.b p.1} =>
      simsSuccessorPairMark (S.second.mark p.val.1) (S.x p.val.2)) = ⊤ :=
  simsSelectedThirdLayerMarks_generate_of_inverseFirst_second hG S.second S.x S.a S.b S.lt
    S.basis S.basis_eq S.second_mark (S.successorPairMarks_generate hG S.second)

/-- A sorted successor on the actual core attains its ordinary generating rank and
uses the exact inverse-first representatives. -/
theorem exists_rankedStep (hG : IsPGroup 2 G) {n : ℕ}
    (M : SimsMarkedOrdinaryLayer G (n + 1)) :
    ∃ step : SimsMarkedOrdinaryLayerStepWith M S.x (simsInverseFirstSuccessorLift (n := n + 1)),
      step.next.size = Group.rank (SimsOrdinaryLayer G (n + 2)) := by
  let A := SimsOrdinaryLayer G (n + 2)
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := (simsOrdinaryLayer_isMulCommutative G (n + 2)).is_comm.comm }
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := simsOrdinaryCentralTerm G (n + 2)
  let K := (simsOrdinaryCentralTerm G (n + 3)).subgroupOf T
  have hA : IsPGroup 2 A := (hG.to_subgroup T).to_quotient K
  obtain ⟨m, hm⟩ := hA.exists_card_eq
  let marks (p : Fin M.size × Fin S.flag.length) := simsSuccessorPairMark (M.mark p.1) (S.x p.2)
  let flat := marks ∘ finProdFinEquiv.symm
  have hgen : closure (Set.range flat) = ⊤ := by
    change closure (Set.range (marks ∘ finProdFinEquiv.symm)) = ⊤
    rw [Set.range_comp, finProdFinEquiv.symm.surjective.range_eq, Set.image_univ]
    exact S.successorPairMarks_generate hG M
  obtain ⟨sel, _, r, _, hpos, hg, _, hr, _⟩ := exists_simsSortedLayerRadices_of_generating_tuple flat hgen hm
  let v (j : Fin (Group.rank A)) := simsSuccessorPairLift
    (M.mark (simsOrderedPairLabel sel j).1) (S.x (simsOrderedPairLabel sel j).2)
  let L : SimsMarkedOrdinaryLayer G (n + 2) := ⟨Group.rank A, v, r, hpos, hg, hr⟩
  let u (j : Fin L.size) := simsInverseFirstSuccessorLift
    (M.mark (simsOrderedPairLabel sel j).1) (S.x (simsOrderedPairLabel sel j).2)
  have hu (j : Fin L.size) : simsOrdinaryLayerProject G (n + 2) (u j) =
      simsOrdinaryLayerProject G (n + 2) (L.mark j) :=
    simsOrdinaryLayerProject_inverseFirstSuccessorLift _ _
  exact ⟨⟨L.replaceRepresentatives u hu, sel, fun _ => rfl⟩, rfl⟩

private noncomputable def rankedTail (S : SimsPrescribedFirstSecond G) (hG : IsPGroup 2 G) (third : SimsMarkedOrdinaryLayer G 2) :
    (n : ℕ) → SimsMarkedOrdinaryLayer G (n + 2)
  | 0 => third
  | n + 1 => (S.exists_rankedStep hG (S.rankedTail hG third n)).choose.next

end SimsPrescribedFirstSecond

/-- A bounded chart on the specified core, with the ambient ranks, ordered defining
positions, and the exact higher defining lifts retained. -/
structure SimsPrescribedChart (S : SimsPrescribedFirstSecond G) where
  size : ℕ
  layout : SimsWeightChartLayout size 1
  chart : SimsStoredWeightChart G layout (List.finRange size)
  sites : SimsCurrentSites layout S.flag.length
  core_val : ∀ k, (sites.core k).val = k.val
  core_mark : ∀ k, (chart.actual.mark (sites.mark k) : G) = S.x k
  first_rank : layout.layerSize 1 = Group.rank G
  layer_rank : ∀ i, layout.layerSize (i + 1) = Group.rank (SimsOrdinaryLayer G i)
  radix_pos : ∀ i j, 0 < chart.actual.radixExponent (i + 1) j
  first_size : layout.layerSize 1 = S.first.size
  first_mark : ∀ j, (chart.actual.mark (layout.locate 1 j) : G) = (S.first.mark (Fin.cast first_size j) : G)
  first_radix : ∀ j, chart.actual.radixExponent 1 j = S.first.radixExponent (Fin.cast first_size j)
  order : SimsDefiningIndex S.pairing S.flag ≃ Fin (layout.layerSize 2)
  order_val : ∀ p, (order p).val = Module.finrank (ZMod 2) (simsBracketPrefix S.pairing S.flag p.1.val) + p.2.val
  earlier : ∀ p, sites.a (order p) = S.a (S.order p)
  later : ∀ p, sites.b (order p) = p.1
  second_mark : ∀ p, (chart.actual.mark (layout.locate 2 (order p)) : G) = (S.second.mark (S.order p) : G)
  second_radix : ∀ p, chart.actual.radixExponent 2 (order p) = S.second.radixExponent (S.order p)
  bounded_power : ∀ p t, chart.power p t < chart.actual.rawRadix t
  bounded_bracket : ∀ p q t, chart.bracket p q t < chart.actual.rawRadix t
  second : ∀ j, chart.bracket (sites.mark (sites.a j)) (sites.mark (sites.b j)) =
    fun t => if t = layout.locate 2 j then 1 else 0
  third : ∀ j, chart.bracket (layout.locate 2 (sites.thirdSite j).1) (sites.mark (sites.thirdSite j).2) =
    fun t => if t = layout.locate 3 j then 1 else 0
  higher : ∀ n, ∃ sel : SimsOrderedPairSelection (layout.layerSize (n + 3)) S.flag.length (layout.layerSize (n + 4)),
    ∀ j, let p := simsOrderedPairLabel sel j
         (chart.actual.mark (layout.locate (n + 4) j) : G) =
           inverseFirstCommutator (chart.actual.mark (layout.locate (n + 3) p.1) : G)
             (chart.actual.mark (sites.mark p.2) : G)

private theorem simsFirstOrdinary_rank (hG : IsPGroup 2 G) :
    Group.rank G = Group.rank (SimsOrdinaryLayer G 0) := by
  let D := simsOrdinaryCentralTerm G 1
  let K := D.subgroupOf (⊤ : Subgroup G)
  have hD : D ≤ frattini G := by
    rw [← exponentTwoLayer_top_eq_frattini hG]
    exact le_sup_left
  let e := (Subgroup.topEquiv (G := G)).symm
  have he : D.map e.toMonoidHom = K := by
    ext x
    exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun h => ⟨x.val, h, rfl⟩⟩
  exact (rank_eq_rank_quotient_of_le_frattini D hD).trans (Group.rank_congr (QuotientGroup.congr D K e he))

/-- Every prescribed first and second marking extends to an actual bounded chart
of the whole group with both selected families of defining rows. -/
theorem SimsPrescribedFirstSecond.nonempty_chart (S : SimsPrescribedFirstSecond G) (hG : IsPGroup 2 G) :
    Nonempty (SimsPrescribedChart S) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨third, sel, hthirdRank, hthird⟩ :=
    exists_simsSelectedThirdLayerInverseFirstPivots hG S.second S.x S.b (S.selectedThird_generate hG)
  let layers : (j : ℕ) → SimsMarkedOrdinaryLayer G j
    | 0 => S.first
    | 1 => S.second
    | n + 2 => S.rankedTail hG third n
  let N := Group.nilpotencyClass G
  have hN (j : ℕ) (hj : N ≤ j) : (layers j).size = 0 :=
    (layers j).size_eq_zero_of_term_eq_bot (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hj)
  have hs (j : Fin (layers 1).size) : ((layers 1).mark j : G) =
      inverseFirstCommutator ((layers 0).mark (S.core (S.a j)) : G) ((layers 0).mark (S.core (S.b j)) : G) := by
    change (S.second.mark j : G) = _
    exact (S.second_mark j).trans (congrArg₂ inverseFirstCommutator (S.first_mark _).symm (S.first_mark _).symm)
  have ht (j : Fin (layers 2).size) :
      let p := simsSelectedThirdLabel S.b (simsOrderedSelectionLabel sel j)
      (layers 2).mark j = simsInverseFirstSuccessorLift ((layers 1).mark p.1)
        ((layers 0).mark (S.core p.2) : G) := by
    let p := simsSelectedThirdLabel S.b (simsOrderedSelectionLabel sel j)
    change third.mark j = simsInverseFirstSuccessorLift (S.second.mark p.1) (S.first.mark (S.core p.2) : G)
    rw [S.first_mark]
    exact hthird j
  let L := simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
    (simsMarkedWeightSize_zero_outside layers N hN)
  obtain ⟨Y, hY, hp, hb, hsecondRows, hthirdRows, hdistinct⟩ :=
    exists_simsGlobalStoredChart_of_selectedSecondAndThirdPivots layers N hN S.core S.a S.b S.lt hs sel ht
  let P : SimsCurrentSites L S.flag.length := ⟨S.core, S.a, S.b, S.lt, hdistinct, sel⟩
  have hlift (i : ℕ) (j : Fin (layers i).size) :
      (Y.actual.mark (L.locate (i + 1) j) : G) = ((layers i).mark j : G) := by
    rw [hY]
    exact simsFlattenedWeightMark_locate Nat.zero_lt_one (simsMarkedWeightSize layers)
      (simsMarkedWeightSize_zero_outside layers N hN) (simsMarkedWeightLift layers) (i + 1) j
  have hcore (k : Fin S.flag.length) : (Y.actual.mark (P.mark k) : G) = S.x k :=
    (hlift 0 (S.core k)).trans (S.first_mark k)
  have hrad (i : ℕ) (j : Fin (layers i).size) :
      Y.actual.radixExponent (i + 1) j = (layers i).radixExponent j := by
    rw [hY]
    rfl
  refine ⟨⟨_, L, Y, P, S.core_val, hcore, S.first_rank, ?_, fun i j => ?_, rfl, hlift 0, hrad 0,
    S.order, S.order_val, fun _ => rfl, S.later, fun p => hlift 1 (S.order p), fun p => hrad 1 (S.order p),
    ?_, ?_, hsecondRows, hthirdRows, ?_⟩⟩
  · intro i
    match i with
    | 0 => exact S.first_rank.trans (simsFirstOrdinary_rank hG)
    | 1 => exact S.second_rank
    | 2 => exact hthirdRank
    | n + 3 => exact (S.exists_rankedStep hG (S.rankedTail hG third n)).choose_spec
  · exact (hrad i j).symm ▸ (layers i).radix_pos j
  · intro p t
    rw [hY]
    exact hp p t
  · intro p q t
    rw [hY]
    exact hb p q t
  · intro n
    let step := (S.exists_rankedStep hG (S.rankedTail hG third n)).choose
    refine ⟨step.selected, fun j => ?_⟩
    let p := simsOrderedPairLabel step.selected j
    change (Y.actual.mark (L.locate (n + 4) j) : G) =
      inverseFirstCommutator (Y.actual.mark (L.locate (n + 3) p.1) : G) (Y.actual.mark (P.mark p.2) : G)
    exact (hlift (n + 3) j).trans ((congrArg Subtype.val (step.mark_eq j)).trans
      (congrArg₂ inverseFirstCommutator (hlift (n + 2) p.1).symm (hcore p.2).symm))

/-- Every finite binary group has a bounded chart on an actual least Sims core. -/
theorem exists_simsPrescribedChart (hG : IsPGroup 2 G) :
    ∃ S : SimsPrescribedFirstSecond G, Nonempty (SimsPrescribedChart S) := by
  obtain ⟨S⟩ := nonempty_simsPrescribedFirstSecond hG
  exact ⟨S, S.nonempty_chart hG⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.exists_simsPrescribedChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsPrescribedChart
