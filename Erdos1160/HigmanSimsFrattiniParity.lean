module

public import Erdos1160.HigmanSimsFrattiniLeading
public import Erdos1160.HigmanSimsVariableWedgeFirstTable
import all Erdos1160.HigmanSimsBinaryLeastCore
import all Erdos1160.HigmanSimsOrdinaryRowRead
import all Erdos1160.HigmanSimsOrdinaryJacobi
import Erdos1160.HigmanSimsDecomposableProfile

/-!
# The parity of the first table with arbitrary ordinary radices
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open CyclicChartAttachment Subgroup
attribute [local instance] simsReadLayerCommGroup
local notation "𝔽₂" => ZMod 2

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G]
  (W : P.Witness G) (S : SimsPrescribedFirstSecond G)

/-- When the second marks are minimal, the parity of each stored first-table
entry reads the intrinsic alternating pairing in Frattini coordinates. -/
theorem SimsOuterProfile.Witness.exists_frattiniParityTable (hr : S.second.size = P.layout.layerSize 2) :
    ∃ (π : SimsBinaryLayer P 1 →ₗ[𝔽₂] FirstSpace G)
      (e : SimsBinaryLayer P 2 ≃ₗ[𝔽₂] OrdinaryLeadingSpace G),
      Function.Surjective π ∧ (∀ j, π (Pi.basisFun 𝔽₂ _ j) = firstClass (W.chart.actual.mark (P.layout.locate 1 j) : G)) ∧
      W.chart.firstBinaryTable =
        simsLeadingTable ((S.pairing.compl₁₂ π π).compr₂ e.symm.toLinearMap) (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _) := by
  classical
  let b := Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 1))
  let v (j : Fin (P.layout.layerSize 1)) := firstClass (W.chart.actual.mark (P.layout.locate 1 j) : G)
  let π := b.constr 𝔽₂ v
  have hπ (j) : π (b j) = v j := b.constr_basis 𝔽₂ v j
  let φ := (simsReadBinaryProjection G 1).toAdditive
  let b₂ := Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 2))
  let f : SimsBinaryLayer P 2 →ₗ[𝔽₂] OrdinaryLeadingSpace G := b₂.constr 𝔽₂ (fun j => φ (W.layerMark 2 j))
  have hfmark (j) : f (b₂ j) = φ (W.layerMark 2 j) := b₂.constr_basis 𝔽₂ _ j
  have hf : Function.Surjective f := by
    let K := f.range.toAddSubgroup.comap φ
    have htop : (⊤ : AddSubgroup (SimsReadAddLayer G 2)) ≤ K := by
      rw [← W.chart.actual.homogeneousMarks_generate 2 (by decide)]
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨b₂ j,hfmark j⟩
    intro y
    obtain ⟨x,rfl⟩ := simsReadBinaryProjection_additive_surjective G 1 y
    exact htop (AddSubgroup.mem_top x)
  let : Module.Finite 𝔽₂ (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
  have hdim : Module.finrank 𝔽₂ (SimsBinaryLayer P 2) = Module.finrank 𝔽₂ (OrdinaryLeadingSpace G) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis S.basis, Fintype.card_fin, Fintype.card_fin, hr]
  let e := LinearEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hf,hf⟩
  let F := e.symm.toLinearMap.toAddMonoidHom.comp φ
  have hF (j) : F (W.layerMark 2 j) = b₂ j := by
    change e.symm (φ (W.layerMark 2 j)) = b₂ j
    rw [← hfmark]
    exact e.symm_apply_apply _
  have hπsurj : Function.Surjective π := by
    let φ := (simsReadBinaryProjection G 0).toAdditive
    let K := π.range.toAddSubgroup.comap φ
    have htop : (⊤ : AddSubgroup (SimsReadAddLayer G 1)) ≤ K := by
      rw [← W.chart.actual.homogeneousMarks_generate 1 (by decide)]
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨j,rfl⟩
      change φ (W.layerMark 1 j) ∈ π.range
      refine ⟨b j,(hπ j).trans ?_⟩
      exact (congrArg Additive.ofMul (simsReadBinaryProjection_apply G 0 _)).symm
    intro y
    obtain ⟨x,rfl⟩ := simsReadBinaryProjection_additive_surjective G 0 y
    exact htop (AddSubgroup.mem_top x)
  refine ⟨π,e,hπsurj,hπ,?_⟩
  let β := (S.pairing.compl₁₂ π π).compr₂ e.symm.toLinearMap
  have hβ (p q : Fin (P.layout.layerSize 1)) :
      β (b p) (b q) = F (simsRightHomogeneousBracket G 1 1 (W.layerMark 1 p) (W.layerMark 1 q)) := by
    apply e.injective
    change e (e.symm (S.pairing (π (b p)) (π (b q)))) =
      e (e.symm (φ (simsRightHomogeneousBracket G 1 1 (W.layerMark 1 p) (W.layerMark 1 q))))
    apply (e.apply_symm_apply _).trans
    apply Eq.trans _ (e.apply_symm_apply _).symm
    rw [hπ,hπ,S.pairing_eq]
    let u (i : Fin (P.layout.layerSize 1)) : simsWeightSubgroup G 1 :=
      ⟨W.chart.actual.mark (P.layout.locate 1 i), Subgroup.mem_top _⟩
    let read (g : simsWeightSubgroup G 1) := Additive.ofMul (simsWeightStripMap G 1 2 g)
    change _ = Additive.ofMul (simsReadBinaryProjection G 1
      (simsRightHomogeneousBracket G 1 1 (read (u p)) (read (u q))).toMul)
    rw [show simsRightHomogeneousBracket G 1 1 (read (u p)) (read (u q)) = _ from
      simsRightHomogeneousBracket_actual Nat.zero_lt_one Nat.zero_lt_one (u p) (u q)]
    exact (congrArg Additive.ofMul (simsReadBinaryProjection_apply G 1 _)).symm
  funext t p
  change (W.chart.bracket (P.layout.locate 1 p.val.1) (P.layout.locate 1 p.val.2)
    (P.layout.locate 2 t) : 𝔽₂) = (Pi.basisFun 𝔽₂ _).coord t (β (b p.val.1) (b p.val.2))
  rw [hβ]
  have he := W.chart.homogeneousBracket_eq_sliceValue _ _ ((P.layout.locate 1).strictMono p.property)
    (P.layout.locate_weight 1 p.val.1) (P.layout.locate_weight 1 p.val.2)
  rw [W.chart.actual.sliceValue_finRange] at he
  let digit (j : Fin (P.layout.layerSize 2)) := W.chart.bracket
    (P.layout.locate 1 p.val.1) (P.layout.locate 1 p.val.2) (P.layout.locate 2 j)
  have hsum : F (simsRightHomogeneousBracket G 1 1 (W.layerMark 1 p.val.1) (W.layerMark 1 p.val.2)) =
      ∑ j, digit j • b₂ j := by
    rw [show simsRightHomogeneousBracket G 1 1 (W.layerMark 1 p.val.1) (W.layerMark 1 p.val.2) =
      ∑ j, digit j • W.layerMark 2 j from he,map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_nsmul F _ _).trans (congrArg (digit j • ·) (hF j))
  rw [hsum]
  change (digit t : 𝔽₂) = (Pi.basisFun 𝔽₂ _).coord t (∑ j, digit j • b₂ j)
  simp [b₂,Module.Basis.coord_apply,Pi.basisFun_repr,Pi.basisFun_apply,Pi.single_apply]

/-- Independent wedge rows occur in the parity table for any second radices
when the second marking and the prescribed core are both minimal. -/
theorem SimsOuterProfile.Witness.frattiniParity_variableWedge (hr : S.second.size = P.layout.layerSize 2)
    (hcore : P.coreSize = S.flag.length) (l : ℕ) (hs : 3 ≤ P.coreSize)
    (hgap : P.layout.layerSize 2+(l+2).choose 2+4 ≤ (l+1)*(P.coreSize-1)) :
    HasSimsVariableWedgeLeadingSpan W.chart.firstBinaryTable (P.coreSize-2) l := by
  classical
  obtain ⟨π,e,hπ,_,htab⟩ := W.exists_frattiniParityTable S hr
  let β := (S.pairing.compl₁₂ π π).compr₂ e.symm.toLinearMap
  have halt (x) : β x x=0 := by
    change e.symm (S.pairing (π x) (π x))=0
    rw [S.alternating,map_zero]
  have hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤ := by
    apply top_unique
    rw [← (S.basis.map e.symm).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    obtain ⟨x,hx⟩ := hπ (firstClass (S.x (S.a j)))
    obtain ⟨y,hy⟩ := hπ (firstClass (S.x (S.b j)))
    refine ⟨x,y,?_⟩
    change e.symm (S.pairing (π x) (π y)) = e.symm (S.basis j)
    rw [hx,hy,S.pairing_eq,S.basis_eq]
  have hpair : S.pairing.compl₁₂ π π = β.compr₂ e.toLinearMap := by
    ext x y
    exact (e.apply_symm_apply _).symm
  have hmin (U : Submodule 𝔽₂ (SimsBinaryLayer P 1)) (hU : Submodule.map₂ β U U = ⊤) :
      P.coreSize ≤ Module.finrank 𝔽₂ U := by
    rw [hcore]
    apply (S.minimal (U.map π) ?_).trans (Submodule.finrank_map_le _ _)
    rw [Submodule.map₂_map_map,hpair,← Submodule.map_map₂,hU,Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]
  rw [htab]
  exact hasSimsVariableWedgeLeadingSpan_of_leastCore β (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _)
    halt hspan hmin hs hgap

private theorem layerSize_eq_of_layout_heq {m n : ℕ} {L : SimsWeightChartLayout m 1}
    {K : SimsWeightChartLayout n 1} (h : m=n) (hL : HEq L K) (i : ℕ) :
    L.layerSize i = K.layerSize i := by
  subst n
  cases eq_of_heq hL
  rfl

/-- Every prescribed chart attaches a profile whose second-layer rank
and least-core length agree with the intrinsic marking. -/
theorem SimsPrescribedChart.exists_frattiniParityProfile (C : SimsPrescribedChart S)
    (hG : Nat.card G = 2^m) (hd : Group.rank G=d) (hc : ∀ t, C.layout.weight t ≤ c) :
    ∃ (P : SimsOuterProfile m d c) (W : P.Witness G), P.coreSize=S.flag.length ∧
      S.second.size=P.layout.layerSize 2 ∧ ∀ l, 3 ≤ P.coreSize →
      P.layout.layerSize 2+(l+2).choose 2+4 ≤ (l+1)*(P.coreSize-1) →
      HasSimsVariableWedgeLeadingSpan W.chart.firstBinaryTable (P.coreSize-2) l := by
  obtain ⟨P,W,hlen,hlayout,hcore,_,_⟩ := C.exists_outerProfile hG hd hc
  have he := layerSize_eq_of_layout_heq hlen hlayout 2
  have hr : S.second.size=P.layout.layerSize 2 := S.second_rank.trans ((C.layer_rank 1).symm.trans he.symm)
  exact ⟨P,W,hcore,hr,fun l => W.frattiniParity_variableWedge S hr hcore l⟩

end Erdos1160.Higman


/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.exists_frattiniParityTable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.exists_frattiniParityTable

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.frattiniParity_variableWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.frattiniParity_variableWedge

/--
info: 'Erdos1160.Higman.SimsPrescribedChart.exists_frattiniParityProfile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsPrescribedChart.exists_frattiniParityProfile
