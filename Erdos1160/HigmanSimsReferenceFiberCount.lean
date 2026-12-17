module

public import Erdos1160.HigmanSimsReferenceBreadth
public import Erdos1160.HigmanSimsReferenceDigits
public import Erdos1160.HigmanSimsCurrentCodeBudget

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

attribute [local instance] simsReadLayerCommGroup

variable {R : Type*} [Group R] [Finite R] [Group.IsNilpotent R] {n ξ : ℕ}
variable {layout : SimsWeightChartLayout n 1}

omit [Finite R] [Group.IsNilpotent R] in
private theorem simsPrefix_of_common_target {K L : Type*} [Group K] [Group L] {ord : List (Fin n)}
    {X : SimsStoredWeightChart K layout ord} {Y : SimsStoredWeightChart L layout ord}
    {Z : SimsStoredWeightChart R layout ord} {C : ℕ} (PX : SimsStoredChartPrefix X Z C ξ)
    (PY : SimsStoredChartPrefix Y Z C ξ) : SimsStoredChartPrefix X Y C ξ :=
  ⟨fun i hi hc => (PX.layer_blocks i hi hc).trans (PY.layer_blocks i hi hc).symm, PX.power.trans PY.power.symm,
    fun a b hab c hc hξ => (PX.bracket a b hab c hc hξ).trans (PY.bracket a b hab c hc hξ).symm⟩

/-- Count distinct realized current codes after choosing one reference for the whole prior fiber. -/
theorem card_simsReferenceCurrentFiber {M C O J : Type*} [Finite C] [Finite O]
    (K : M → Type*) [∀ x, Group (K x)] [∀ x, Finite (K x)] [∀ x, Group.IsNilpotent (K x)]
    (Z : SimsStoredWeightChart R layout (List.finRange n))
    (X : ∀ x, SimsStoredWeightChart (K x) layout (List.finRange n))
    (inside : M → C) (p q : O → Fin n) (hpq : ∀ j, p j < q j)
    (hp : ∀ j, layout.weight (p j) = 1) (hq : ∀ j, layout.weight (q j) = 1)
    (core : J → Fin n) (hw : ∀ j, layout.weight (core j) = 1) (hξ : 0 < ξ)
    (PR : ∀ y, SimsStoredChartPrefix (X y) Z (Finset.univ.sup layout.weight + 1) ξ)
    (hbound : ∀ x j t, (X x).bracket (p j) (q j) (layout.locate (2 + ξ) t) <
      (X x).actual.rawRadix (layout.locate (2 + ξ) t))
    (hcode : ∀ x y, inside x = inside y → (∀ j t, (X x).bracket (p j) (q j) (layout.locate (2 + ξ) t) =
        (X y).bracket (p j) (q j) (layout.locate (2 + ξ) t)) → x = y)
    (hrows : ∀ x y, inside x = inside y → ∀ S : SimsDefectSystem (K x) (K y) ξ,
      (∀ a ha, SimsOneExcessPreserves ha (S.cut a ha).high (X x) (X y)) →
      AddSubgroup.closure (Set.range fun j => (X y).actual.homogeneousMark 1 (core j) (hw j).ge) ≤
        simsHomogeneousRowAnnihilator S.operation 1)
    (hgen : ∀ y, let CY := AddSubgroup.closure (Set.range fun j => (X y).actual.homogeneousMark 1 (core j) (hw j).ge)
      (AddSubgroup.closure {v : SimsReadAddLayer (K y) 2 | ∃ a ∈ CY, ∃ b ∈ CY,
        simsRightHomogeneousBracket (K y) 1 1 a b = v} = ⊤) ∧
      (∀ i, 2 ≤ i → AddSubgroup.closure {v : SimsReadAddLayer (K y) (i + 1) |
        ∃ a : SimsReadAddLayer (K y) i, ∃ b ∈ CY, simsRightHomogeneousBracket (K y) i 1 a b = v} = ⊤)) :
    let CZ := AddSubgroup.closure (Set.range fun j => Z.actual.homogeneousMark 1 (core j) (hw j).ge)
    ∃ h : CZ, (∀ h' : CZ,
      Nat.card (simsRightHomogeneousBracket R 1 (2 + ξ) (h' : SimsReadAddLayer R 1)).range ≤
        Nat.card (simsRightHomogeneousBracket R 1 (2 + ξ) (h : SimsReadAddLayer R 1)).range) ∧
      Nat.card M ≤ Nat.card C * Nat.card (simsRightHomogeneousBracket R 1 (2 + ξ) (h : SimsReadAddLayer R 1)).ker ^ Nat.card O := by
  intro CZ
  obtain ⟨h, hh⟩ := exists_simsReferenceMaxAdjoint CZ (2 + ξ)
  refine ⟨h, hh, ?_⟩
  let outside (x : M) (j : O) := Z.actual.sliceValue (2 + ξ) (List.finRange n) ((X x).bracket (p j) (q j))
  let φ := simsRightHomogeneousBracket R 1 (2 + ξ) (h : SimsReadAddLayer R 1)
  have hcap (a : Fin n) : layout.weight a < Finset.univ.sup layout.weight + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := layout.weight) (Finset.mem_univ a))
  have hboundZ (x : M) (j : O) (t : Fin (layout.layerSize (2 + ξ))) :
      (X x).bracket (p j) (q j) (layout.locate (2 + ξ) t) < 2 ^ Z.actual.radixExponent (2 + ξ) t := by
    have hi : 1 ≤ 2 + ξ := by omega
    have hr := (X x).actual.rawRadix_eq_of_blocks Z.actual (PR x).layer_blocks _ (hcap (layout.locate (2 + ξ) t))
    rw [Z.actual.rawRadix_locate (2 + ξ) hi t] at hr
    exact (hbound x j t).trans_eq hr
  apply card_simsCurrentCode_le_of_kernelDifferences φ inside outside
  · intro x y he
    refine hcode x y (congrArg Prod.fst he) (fun j => ?_)
    apply (Z.actual.sliceValue_finRange_eq_iff (by omega : 0 < 2 + ξ) _ _ (hboundZ x j) (hboundZ y j)).mp
    exact congrFun (congrArg Prod.snd he) j
  · intro x y hi j
    have Pxy := simsPrefix_of_common_target (PR y) (PR x)
    obtain ⟨S, hS⟩ := exists_simsDefectSystem_of_marked_prefix Pxy
    obtain ⟨T, hT⟩ := exists_simsDefectSystem_of_marked_prefix (PR x)
    obtain ⟨A⟩ := exists_simsReferenceLayers hξ ((PR x).allCuts_of_weight_lt hcap) T (fun a ha => (hT a ha).1)
    obtain ⟨h₂, hstep⟩ := hgen x
    exact simsReferenceAdjoint_sliceDifference Pxy hξ S (fun a ha => (hS a ha).2) A core hw _ rfl
      (hrows y x hi.symm S (fun a ha => (hS a ha).2)) h₂ hstep h h.property (p j) (q j) (hpq j) (hp j) (hq j)

end Erdos1160.Higman
