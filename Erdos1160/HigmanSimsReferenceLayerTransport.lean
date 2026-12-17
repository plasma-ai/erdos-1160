module

public import Erdos1160.HigmanSimsReferenceRowValue
public import Erdos1160.HigmanSimsActualShiftedDefectChart

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement
attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H] {n ξ : ℕ}
variable {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
variable {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord}

structure SimsReferenceLayers (S : SimsDefectSystem G H ξ)
    (X : SimsStoredWeightChart G layout ord) (Y : SimsStoredWeightChart H layout ord) where
  equiv : ∀ i, 0 < i → SimsReadLayer G i ≃* SimsReadLayer H i
  marked : ∀ i hi, SimsOneExcessPreserves hi (equiv i hi) X Y
  graph : ∀ i hi, S.F i ≤ simsWeightMatchedAtCut (equiv i hi)

/-- Positive excess puts the consecutive quotient inside the low cut. -/
theorem exists_simsReferenceLayers [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    (hξ : 0 < ξ) (P : ∀ C, SimsStoredChartPrefix X Y C ξ) (S : SimsDefectSystem G H ξ)
    (hmarks : ∀ i hi, SimsOneExcessPreserves hi (S.cut i hi).low X Y) : Nonempty (SimsReferenceLayers S X Y) := by
  let T := SimsWeightChartTailLayout.ofCut layout
  have h (i : ℕ) (hi : 0 < i) := (P (i + 1)).exists_tailComparison (T i) hi (Nat.le_succ i)
    (le_rfl : i + 1 ≤ i + 1) (show i + 1 ≤ i + ξ + 1 by omega)
  choose e he using h
  refine ⟨⟨e, he, fun i hi => ?_⟩⟩
  rw [S.low_eq]
  let hc : i + 1 ≤ i + ξ := by omega
  exact simsMatched_le_of_diagram le_rfl hc (e i hi) (S.cut i hi).low
    ((T i).comparison_commutes (T i) hi le_rfl hc X.actual Y.actual _ _ (he i hi) (hmarks i hi))

namespace SimsReferenceLayers

variable {S : SimsDefectSystem G H ξ} (A : SimsReferenceLayers S X Y)

def addEquiv (i : ℕ) (hi : 0 < i) : SimsReadAddLayer G i ≃+ SimsReadAddLayer H i where
  toFun x := Additive.ofMul (A.equiv i hi x.toMul)
  invFun y := Additive.ofMul ((A.equiv i hi).symm y.toMul)
  left_inv x := congrArg Additive.ofMul ((A.equiv i hi).symm_apply_apply x.toMul)
  right_inv y := congrArg Additive.ofMul ((A.equiv i hi).apply_symm_apply y.toMul)
  map_add' x y := congrArg Additive.ofMul (map_mul (A.equiv i hi) x.toMul y.toMul)

private theorem match_class {i : ℕ} (hi : 0 < i) (v : G × H)
    (hv : v ∈ simsWeightMatchedAtCut (A.equiv i hi))
    (x : simsWeightSubgroup G i) (y : simsWeightSubgroup H i)
    (hx : v.1 = (x : G)) (hy : v.2 = (y : H)) :
    A.equiv i hi (simsWeightStripMap G i (i + 1) x) = simsWeightStripMap H i (i + 1) y := by
  obtain ⟨_, a, ha, hb⟩ := mem_simsMatchedPairs.mp hv
  have h : a = simsWeightStripMap G i (i + 1) x :=
    Subtype.ext (ha.trans (congrArg (simsWeightProjection G (i + 1)) hx))
  exact (congrArg (A.equiv i hi) h).symm.trans
    (Subtype.ext (hb.trans (congrArg (simsWeightProjection H (i + 1)) hy)))

theorem map_mark {i : ℕ} (hi : 0 < i) (p : Fin n) (hp : i ≤ layout.weight p) :
    A.addEquiv i hi (X.actual.homogeneousMark i p hp) = Y.actual.homogeneousMark i p hp := by
  apply congrArg Additive.ofMul
  exact A.match_class hi (simsOneExcessPair X Y p)
    (simsStoredChart_pair_mem hi _ (A.marked i hi) p hp) _ _ rfl rfl

theorem map_slice {i : ℕ} (hi : 0 < i) (r : Fin n → ℕ) :
    A.addEquiv i hi (X.actual.sliceValue i ord r) = Y.actual.sliceValue i ord r := by
  unfold SimsActualWeightChart.sliceValue
  rw [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => ord.map f)
  funext p
  change A.addEquiv i hi (r p • X.actual.sliceMark i p) = _
  rw [map_nsmul]
  by_cases hp : i ≤ layout.weight p
  · simp only [SimsActualWeightChart.sliceMark, dite_eq_left hp, A.map_mark hi p hp]
  · simp only [SimsActualWeightChart.sliceMark, dite_eq_right hp, map_zero]

theorem map_core {J : Type*} (core : J → Fin n) (hw : ∀ j, layout.weight (core j) = 1) :
    (AddSubgroup.closure (Set.range fun j => X.actual.homogeneousMark 1 (core j) (hw j).ge)).map
        (A.addEquiv 1 Nat.zero_lt_one).toAddMonoidHom =
      AddSubgroup.closure (Set.range fun j => Y.actual.homogeneousMark 1 (core j) (hw j).ge) := by
  rw [AddMonoidHom.map_closure, ← Set.range_comp]
  apply congrArg AddSubgroup.closure
  apply congrArg Set.range
  funext p
  exact A.map_mark Nat.zero_lt_one _ _

/-- Every left ordinary class has a low matched representative with the prescribed first component. -/
private theorem exists_pair {i : ℕ} (hi : 0 < i) (x : SimsReadAddLayer G i) :
    ∃ (u : S.F i) (a : simsWeightSubgroup G i) (b : simsWeightSubgroup H i),
      (u : G × H) = ((a : G), (b : H)) ∧ Additive.ofMul (simsWeightStripMap G i (i + 1) a) = x ∧
      Additive.ofMul (simsWeightStripMap H i (i + 1) b) = A.addEquiv i hi x := by
  let a := simsReadLayerLift x.toMul
  obtain ⟨v, hv⟩ := simsWeightMatchedAtCut_first_surjective (S.cut i hi).low a
  let u : S.F i := ⟨(v : G × H), (S.low_eq i hi).ge v.property⟩
  let b : simsWeightSubgroup H i := ⟨(v : G × H).2, (mem_simsMatchedPairs.mp v.property).1.2⟩
  have hf : (u : G × H).1 = (a : G) := congrArg Subtype.val hv
  have hc := A.match_class hi u (A.graph i hi u.property) a b hf rfl
  rw [simsReadLayerLift_spec x.toMul] at hc
  exact ⟨u, a, b, Prod.ext hf rfl, congrArg Additive.ofMul (simsReadLayerLift_spec x.toMul), congrArg Additive.ofMul hc.symm⟩

/-- The ordinary bracket transports to the reference through the low matched commutator graph. -/
theorem map_bracket {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (x : SimsReadAddLayer G i) (y : SimsReadAddLayer G j) :
    A.addEquiv (i + j) (Nat.add_pos_left hi j) (simsRightHomogeneousBracket G i j x y) =
      simsRightHomogeneousBracket H i j (A.addEquiv i hi x) (A.addEquiv j hj y) := by
  obtain ⟨u, a, b, hu, hax, hbx⟩ := A.exists_pair hi x
  obtain ⟨v, c, d, hv, hcy, hdy⟩ := A.exists_pair hj y
  let m := i + j
  have hm : 0 < m := Nat.add_pos_left hi j
  let w := simsFilteredCommutator S.anti S.bracket hi hj le_rfl u v
  let ac : simsWeightSubgroup G m := ⟨⁅(a : G), (c : G)⁆, simsWeightCommutator_mem hi hj le_rfl a.property c.property⟩
  let bd : simsWeightSubgroup H m := ⟨⁅(b : H), (d : H)⁆, simsWeightCommutator_mem hi hj le_rfl b.property d.property⟩
  have hpair : (w : G × H) = ((ac : G), (bd : H)) := by
    change ⁅(u : G × H), (v : G × H)⁆ = _
    rw [hu, hv]
    rfl
  have he := A.match_class hm w (A.graph m hm w.property) ac bd (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
  calc
    _ = A.addEquiv m hm (Additive.ofMul (simsWeightStripMap G m (m + 1) ac)) :=
      congrArg (A.addEquiv m hm) (by rw [← hax, ← hcy, simsRightHomogeneousBracket_actual hi hj])
    _ = Additive.ofMul (simsWeightStripMap H m (m + 1) bd) := congrArg Additive.ofMul he
    _ = _ := by rw [← hbx, ← hdy, simsRightHomogeneousBracket_actual hi hj]

/-- The size of every transported adjoint image agrees across the prior fiber. -/
theorem card_adjoint_range {u : ℕ} (hu : 0 < u) (h : SimsReadAddLayer G 1) :
    Nat.card (simsRightHomogeneousBracket G 1 u h).range =
      Nat.card (simsRightHomogeneousBracket H 1 u (A.addEquiv 1 Nat.zero_lt_one h)).range := by
  let e := A.addEquiv (1 + u) (Nat.add_pos_left Nat.zero_lt_one u)
  let f := simsRightHomogeneousBracket G 1 u h
  let g := simsRightHomogeneousBracket H 1 u (A.addEquiv 1 Nat.zero_lt_one h)
  have he : f.range.map e.toAddMonoidHom = g.range := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨A.addEquiv u hu x, (A.map_bracket Nat.zero_lt_one hu h x).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := (A.addEquiv u hu).surjective x
      exact ⟨f y, ⟨y, rfl⟩, A.map_bracket Nat.zero_lt_one hu h y⟩
  change Nat.card f.range = Nat.card g.range
  rw [← he]
  exact Nat.card_congr (e.addSubgroupMap f.range).toEquiv

end SimsReferenceLayers

end Erdos1160.Higman
