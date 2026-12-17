module

public import Erdos1160.CentralTwoColumnCertificate
public import Erdos1160.CentralTwoForwardCover
public import Erdos1160.GroupExtensionKernelCount

import all Erdos1160.BinaryEchelonCertificate
import Erdos1160.ThirdLayerCommutatorPairing

/-!
# Counting binary central extensions from pivot rows

Upper bounds only need a certified triangular equation at each nonfree
column. A list of basis solutions is unnecessary because the restriction
to the free columns is injective on the normalized cocycles.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

open BinaryPivot BinaryEchelon

private theorem free_columns_determine {n : ℕ} (free : List (Fin n))
    (steps : List (BinaryEchelon.Step n)) (equation : ℕ → ℕ)
    (hrow : checkRows equation #[] steps = true)
    (hcol : checkColumns ⟨free.map fun j => (j, 0), #[]⟩ steps = true)
    (x y : Fin n → ZMod 2)
    (hx : ∀ i, rowValue x (equation i) = 0)
    (hy : ∀ i, rowValue y (equation i) = 0)
    (hfree : ∀ j ∈ free, x j = y j) : ∀ j, x j = y j := by
  let data : Data n := ⟨free.map fun j => (j, 0), #[]⟩
  have hdata : data.freeColumns = free := by
    unfold data Data.freeColumns
    rw [List.map_map]
    change List.map id free = free
    exact List.map_id _
  change checkColumns data steps = true at hcol
  simp only [checkColumns, hdata, Bool.and_eq_true, beq_iff_eq] at hcol
  obtain ⟨hmask, htri⟩ := hcol
  have hcov (j : Fin n) (hj : j ∉ data.freeColumns) : ∃ step ∈ steps, step.column = j := by
    have hb : (columnMask (free ++ steps.map BinaryEchelon.Step.column)).testBit j.val = true := by
      rw [hmask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact j.isLt
    have hm := (columnMask_bit (free ++ steps.map BinaryEchelon.Step.column) j).mp hb
    exact List.mem_map.mp ((List.mem_append.mp hm).resolve_left (hdata ▸ hj))
  exact agrees_of_triangular data steps hcov
    (fun s hs => by simpa only [Bool.and_eq_true, beq_iff_eq] using List.all_eq_true.mp htri s hs)
    x y (zero_of_checkRows x equation hx #[] (by simp) steps hrow)
    (zero_of_checkRows y equation hy #[] (by simp) steps hrow)
    (fun j hj => hfree j (hdata ▸ hj))

variable {Q I : Type} [Group Q]

namespace CentralTwoGeneratorWords

set_option maxHeartbeats 1000000 in
/-- The free generator columns bound the normalized cocycles when the
other columns have checked triangular equations. -/
theorem card_normalized_cocycle_le_of_pivot_rows (w : CentralTwoGeneratorWords Q I) {n : ℕ}
    (index : Q → I → Option (Fin n)) (slots : Fin n → Q × I)
    (hs : w.ValidColumnSlots index slots)
    (triple : ℕ → Q × Q × I) (free : List (Fin n)) (steps : List (BinaryEchelon.Step n))
    (hrow : checkRows (w.packedEquation index triple) #[] steps = true)
    (hcol : checkColumns ⟨free.map fun j => (j, 0), #[]⟩ steps = true) :
    Nat.card {c // IsCentralTwoCocycle c ∧ w.ColumnsNormalized c} ≤ 2 ^ free.length := by
  let C := {c // IsCentralTwoCocycle c ∧ w.ColumnsNormalized c}
  let f (c : C) (j : Fin n) := w.columns c.val (slots j).1 (slots j).2
  let e (c : C) (j : Fin free.length) := f c free[j.val]
  have hcol' (c : C) (a : Q) (i : I) :
      PackedRow.evaluate (f c) (packedColumns index a i) = w.columns c.val a i := by
    rw [packedColumns, PackedRow.evaluate_ofIndex]
    have h := hs a i
    cases hidx : index a i with
    | none => exact (c.property.2 a i (by simpa only [hidx] using h)).symm
    | some j =>
        have he : slots j = (a, i) := by simpa only [hidx] using h
        change w.columns c.val (slots j).1 (slots j).2 = w.columns c.val a i
        rw [he]
  have hzero (c : C) (r : ℕ) : rowValue (f c) (w.packedEquation index triple r) = 0 := by
    change PackedRow.evaluate (f c) (w.assocRow (packedColumns index) _ _ _) = 0
    rw [w.map_assocRow]
    simp only [hcol']
    exact w.assocRow_eq_zero c.property.1 c.property.2 _ _ _
  have he : Function.Injective e := by
    intro c c' h
    have hfree (j : Fin n) (hj : j ∈ free) : f c j = f c' j := by
      obtain ⟨k, rfl⟩ := List.get_of_mem hj
      exact congrFun h k
    have hcoord := funext (free_columns_determine free steps (w.packedEquation index triple) hrow hcol
      (f c) (f c') (hzero c) (hzero c') hfree)
    apply Subtype.ext
    funext a b
    rw [w.cocycle_eq_columnEval c.property.1 c.property.2, w.cocycle_eq_columnEval c'.property.1 c'.property.2]
    congr 1
    funext a i
    rw [← hcol' c, ← hcol' c', hcoord]
  calc
    _ ≤ Nat.card (Fin free.length → ZMod 2) := Nat.card_le_card_of_injective e he
    _ = _ := by rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

/-- Every extension with kernel of order two is represented by a normalized
binary factor set. -/
theorem gWith_extensionOfKernelOrder_two_le_normalized_cocycle_card [Finite Q]
    (w : CentralTwoGeneratorWords Q I) (m : ℕ) :
    gWith (ExtensionOfKernelOrder 2 Q) m ≤
      Nat.card {c // IsCentralTwoCocycle c ∧ w.ColumnsNormalized c} := by
  let C := {c // IsCentralTwoCocycle c ∧ w.ColumnsNormalized c}
  let code (c : C) := cls (centralTwoModel c.val c.property.1)
  have hcover : classesWith (ExtensionOfKernelOrder 2 Q) m ⊆ Set.range code := by
    rintro _ ⟨G, ⟨_, N, hN, ⟨S⟩⟩, rfl⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : IsCyclic N := isCyclic_of_prime_card hN
    have hC : Nat.card CentralTwo = 2 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let e : CentralTwo ≃* N := mulEquivOfCyclicCardEq (hC.trans hN.symm)
    let T := changeKernel e S
    let : T.inl.range.Normal := T.range_inl_eq_ker_rightHom.symm ▸ inferInstanceAs T.rightHom.ker.Normal
    have hsize : Nat.card T.inl.range = 2 := by
      rw [← Nat.card_congr (T.inl.ofInjective T.inl_injective).toEquiv, hC]
    have hcenter := normal_card_two_le_center T.inl.range hsize
    obtain ⟨c, hc, hn, u, _⟩ := w.exists_normalized_coordinates T hcenter
    exact ⟨⟨c, hc, hn⟩, (cls_eq_iff _ _).mpr ⟨u⟩⟩
  have hcard : (Set.range code).Finite := Set.finite_range _
  exact (Set.ncard_le_ncard hcover hcard).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)

end CentralTwoGeneratorWords

/-- info: 'Erdos1160.CentralTwoGeneratorWords.card_normalized_cocycle_le_of_pivot_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CentralTwoGeneratorWords.card_normalized_cocycle_le_of_pivot_rows

/-- info: 'Erdos1160.CentralTwoGeneratorWords.gWith_extensionOfKernelOrder_two_le_normalized_cocycle_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CentralTwoGeneratorWords.gWith_extensionOfKernelOrder_two_le_normalized_cocycle_card

end Erdos1160
