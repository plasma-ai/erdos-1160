module

public import Erdos1160.CentralChildBarPacket
public import Erdos1160.RankFourGrowthConsumer
import all Erdos1160.CentralTwoRightGeneratorWalk
import all Erdos1160.OrderOneHundredTwentyEightFastCertificate

/-!
# Projecting the parent bar terms on the filed root charts
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.CentralChild

open BinaryPivot BinaryEchelon

/-- One checked free mask per column, with the original pivot steps that certify it. -/
structure SlotProjection where
  masks : Array ℕ
  selected : Array (List ℕ)

def projectionPivotWord (C : Order128RootChart) (i : ℕ) : ℕ :=
  if i < C.stepCount then (C.step i).word else 0

private theorem pivotWords_eq (C : Order128RootChart) (is : List ℕ) :
    selectedPivotRows C.steps is = is.map (projectionPivotWord C) := by
  unfold selectedPivotRows
  apply List.map_congr_left
  intro j _
  by_cases h : j < C.stepCount
  · have hj : j < C.steps.length := by simpa using h
    rw [List.getElem?_eq_getElem hj]
    simp [Order128RootChart.steps, projectionPivotWord, h]
  · have hj : C.steps.length ≤ j := by simpa using Nat.le_of_not_gt h
    rw [List.getElem?_eq_none hj]
    simp [projectionPivotWord, h]

/-- Each filed column is its free mask modulo the listed pivot rows. -/
def SlotProjection.Checked (S : SlotProjection) (C : Order128RootChart) : Prop :=
  ∀ j : Fin C.slotCount, unit j ^^^ xorWords (S.selected[j.val]!.map (projectionPivotWord C)) =
    embedFreeMask C.free S.masks[j.val]!

instance (S : SlotProjection) (C : Order128RootChart) : Decidable (S.Checked C) := by
  unfold SlotProjection.Checked
  infer_instance

def SlotProjection.walk (S : SlotProjection) (C : Order128RootChart) : Fin 64 → List (Fin C.rank) → ℕ
  | _, [] => 0
  | a, i :: l => ((C.columnIndex a i).map fun j => S.masks[j.val]!).getD 0 ^^^
      S.walk C (C.rightProducts a i) l

def characterMask (C : Order128RootChart) (x : Fin 64) :=
  xorWords ((C.word x).map unit)

/-- All entries of a filed bar term agree with the root multiplication,
generator word, and four projected factor-set walks. -/
def SlotProjection.checkTerm (S : SlotProjection) (C : Order128RootChart) (t : BarTerm) : Bool :=
  let m := C.wordMul C.rightProducts
  let f := fun a b => S.walk C a (C.word b)
  t.xy == m t.x t.y && t.yz == m t.y t.z && t.actionX == characterMask C t.x &&
    t.factorXY == f t.x t.y && t.factorYZ == f t.y t.z &&
    t.factorXY_Z == f t.xy t.z && t.factorX_YZ == f t.x t.yz

def BarPacket.Projected (D : BarPacket) (S : SlotProjection) (C : Order128RootChart) : Prop :=
  D.width = C.free.length ∧ S.Checked C ∧ D.terms.toList.all (S.checkTerm C) = true

instance (D : BarPacket) (S : SlotProjection) (C : Order128RootChart) : Decidable (D.Projected S C) := by
  unfold BarPacket.Projected
  infer_instance

/-- Check a bounded block of filed terms against the root. -/
def BarPacket.checkTermBlock (D : BarPacket) (S : SlotProjection) (C : Order128RootChart) (b : ℕ) : Bool :=
  (List.range 16).all fun i =>
    let j := 16 * b + i
    if h : j < D.terms.size then S.checkTerm C D.terms[j] else true

theorem BarPacket.projected_of_blocks (D : BarPacket) (S : SlotProjection) (C : Order128RootChart)
    (hw : D.width = C.free.length) (hs : S.Checked C)
    (hb : ∀ b : Fin ((D.terms.size + 15) / 16), D.checkTermBlock S C b.val = true) :
    D.Projected S C := by
  refine ⟨hw, hs, List.all_eq_true.mpr ?_⟩
  intro t ht
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp ht)
  let b : Fin ((D.terms.size + 15) / 16) := ⟨j / 16, by omega⟩
  have h := List.all_eq_true.mp (hb b) (j % 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [b, Nat.div_add_mod, dite_eq_left hj] using h

variable {C : Order128RootChart} (hC : C.Checked) (hr : C.rank = 4)
variable (hf : IsCentralTwoCocycle (order64DecodedCocycle C.parentIndex C.parentRoot))
variable {f : C.RootModel hf → C.RootModel hf → ZMod 2}

private theorem normalized_of_rankFour (hn : (C.rankFourCheckedWords hC hr hf).ColumnsNormalized f) :
    (C.checkedGeneratorWords hC hf).ColumnsNormalized f := by
  intro a i hi
  let e := finCongr hr
  let w := C.checkedGeneratorWords hC hf
  have h := hn a (e i)
  change ((w.word (a * w.generator (e.symm (e i)))).map e =
      (w.word a).map e ++ [e i]) → f a (w.generator (e.symm (e i))) = 0 at h
  rw [e.symm_apply_apply] at h
  exact h (by rw [hi, List.map_append, List.map_cons, List.map_nil])

private theorem xorWords_ofFn_xor {n : ℕ} (a b : Fin n → ℕ) :
    xorWords (List.ofFn fun i => a i ^^^ b i) = xorWords (List.ofFn a) ^^^ xorWords (List.ofFn b) := by
  induction n with
  | zero => simp [List.ofFn_zero, xorWords]
  | succ n ih =>
    simp only [List.ofFn_succ]
    change (a 0 ^^^ b 0) ^^^ xorWords (List.ofFn fun i : Fin n => a i.succ ^^^ b i.succ) =
      (a 0 ^^^ _) ^^^ (b 0 ^^^ _)
    rw [ih (fun i => a i.succ) (fun i => b i.succ)]
    ac_rfl

private theorem embedFreeMask_xor {n : ℕ} (free : List (Fin n)) (a b : ℕ) :
    embedFreeMask free (a ^^^ b) = embedFreeMask free a ^^^ embedFreeMask free b := by
  unfold embedFreeMask
  rw [← xorWords_ofFn_xor]
  congr 2
  funext i
  rw [Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp

private theorem xorWords_append (s t : List ℕ) : xorWords (s ++ t) = xorWords s ^^^ xorWords t := by
  induction s with
  | nil => simp [xorWords]
  | cons a s ih =>
    change a ^^^ xorWords (s ++ t) = (a ^^^ xorWords s) ^^^ xorWords t
    rw [ih, Nat.xor_assoc]

private theorem SlotProjection.walkRight_projection {S : SlotProjection} (hs : S.Checked C)
    (a : Fin 64) (l : List (Fin C.rank)) : ∃ r,
    C.labeledColumns.walkRight C.rightProducts a l ^^^ xorWords (selectedPivotRows C.steps r) =
      embedFreeMask C.free (S.walk C a l) := by
  induction l generalizing a with
  | nil =>
    refine ⟨[], ?_⟩
    have h := embedFreeMask_xor C.free 0 0
    simpa [CentralTwoLabeledColumns.walkRight, SlotProjection.walk, xorWords, selectedPivotRows] using h.symm
  | cons i l ih =>
    obtain ⟨r, hr⟩ := ih (C.rightProducts a i)
    cases h : C.columnIndex a i with
    | none =>
      refine ⟨r, ?_⟩
      simpa only [CentralTwoLabeledColumns.walkRight, SlotProjection.walk,
        show C.labeledColumns.columnIndex a i = none from h, h, Option.map_none, Option.getD_none,
        Nat.zero_xor] using hr
    | some j =>
      refine ⟨S.selected[j.val]! ++ r, ?_⟩
      have hj : unit j ^^^ xorWords (selectedPivotRows C.steps S.selected[j.val]!) =
          embedFreeMask C.free S.masks[j.val]! := by rw [pivotWords_eq]; exact hs j
      simp only [CentralTwoLabeledColumns.walkRight, SlotProjection.walk,
        show C.labeledColumns.columnIndex a i = some j from h, h, Option.map_some,
        Option.getD_some, embedFreeMask_xor, ← hj, ← hr, selectedPivotRows, List.map_append, xorWords_append]
      ac_rfl

include hC hf in
/-- The projected walk supplies actual pivot-step indices for the stored
word, in the exact format of the normalized cocycle projection theorem. -/
theorem SlotProjection.exists_walk_projection {S : SlotProjection} (hs : S.Checked C) (a b : Fin 64) :
    ∃ r, C.labeledColumns.walk (C.wordMul C.rightProducts) a 0 (C.word b) ^^^
      xorWords (selectedPivotRows C.steps r) = embedFreeMask C.free (S.walk C a (C.word b)) := by
  let mul := C.wordMul C.rightProducts
  have step (x : Fin 64) (i : Fin C.rank) : C.rightProducts x i = mul x (C.generator i) := by
    rw [show mul = _ from C.wordMul_eq C.rightProducts hC.1 hC.2.1 hf]
    exact hC.1 x i
  let e : C.RootModel hf ≃ Fin 64 := order64RootLabels C.parentIndex
  have hm x y : e.symm (mul x y) = e.symm x * e.symm y := C.checkedWordMul_decode hC hf x y
  have hassoc x y z : mul (mul x y) z = mul x (mul y z) := by
    apply e.symm.injective
    simp only [hm, mul_assoc]
  have hone : mul a 0 = a := e.symm.injective (by rw [hm, show e.symm 0 = 1 from C.root_decode_zero hf, mul_one])
  have hwalk := C.labeledColumns.walkRight_eq mul C.rightProducts step hassoc a 0 (C.word b)
  rw [hone] at hwalk
  rw [← hwalk]
  exact S.walkRight_projection hs a (C.word b)

private theorem SlotProjection.walk_value {S : SlotProjection} (hs : S.Checked C) (hc : IsCentralTwoCocycle f)
    (hn : (C.checkedGeneratorWords hC hf).ColumnsNormalized f) (a b : Fin 64) :
    f (C.rootDecode hf a) (C.rootDecode hf b) =
      rowValue (C.normalizedCocycleFreeAssignment hC hf f) (S.walk C a (C.word b)) := by
  obtain ⟨r, h⟩ := S.exists_walk_projection hC hf hs a b
  exact C.normalized_cocycle_project_walk hC hf f hc hn a b _ r h

private theorem characterMask_value (act : C.RootModel hf → ZMod 2)
    (hadd : ∀ x y, act (x * y) = act x + act y) (x : Fin 64) :
    act (C.rootDecode hf x) = rowValue (act ∘ (C.rankFourCheckedWords hC hr hf).generator) (characterMask C x) := by
  let w := C.rankFourCheckedWords hC hr hf
  have h₁ : act 1 = 0 := by simpa using (add_right_cancel (b := act 1) (a := act 1) (c := 0)
    (by simpa using (hadd 1 1).symm))
  have eval (l : List (Fin 4)) : act (l.map w.generator).prod =
      rowValue (act ∘ w.generator) (xorWords (l.map unit)) := by
    induction l with
    | nil => simpa [xorWords, rowValue_zero] using h₁
    | cons i l ih =>
      change act (w.generator i * (l.map w.generator).prod) =
        rowValue _ (unit i ^^^ xorWords (l.map unit))
      rw [hadd, ih, rowValue_xor, rowValue_unit]
      rfl
  have hp := eval (w.word (C.rootDecode hf x))
  rw [w.prod_word] at hp
  have hw : w.word (C.rootDecode hf x) = (C.word x).map (finCongr hr) := by
    change (C.word ((order64RootLabels C.parentIndex) ((order64RootLabels C.parentIndex).symm x))).map _ = _
    rw [Equiv.apply_symm_apply]
  rw [hw, List.map_map] at hp
  exact hp

/-- A checked packet realizes every filed bar term for every normalized
parent cocycle and every admissible child action. -/
theorem BarPacket.realizes_of_projected {D : BarPacket} {S : SlotProjection} (hD : D.Projected S C)
    (hc : IsCentralTwoCocycle f) (hn : (C.rankFourCheckedWords hC hr hf).ColumnsNormalized f)
    {d : ParentData (C.RootModel hf)} (hd : Admissible (c := f) (C.rankFourCheckedWords hC hr hf) d)
    (t : BarTerm) (ht : t ∈ D.terms) :
    t.Realizes (C.rootDecode hf) f d.action (C.normalizedCocycleFreeAssignment hC hf f)
      (d.action ∘ (C.rankFourCheckedWords hC hr hf).generator) := by
  have h := List.all_eq_true.mp hD.2.2 t (by simpa using ht)
  simp only [SlotProjection.checkTerm, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hm, hn'⟩, ha⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩ := h
  have hwalk := SlotProjection.walk_value hC hf hD.2.1 hc (normalized_of_rankFour hC hr hf hn)
  exact ⟨hm ▸ C.checkedWordMul_decode hC hf _ _, hn' ▸ C.checkedWordMul_decode hC hf _ _,
    ha ▸ characterMask_value hC hr hf _ hd.2.2.2.1 _, h₁ ▸ hwalk _ _, h₂ ▸ hwalk _ _,
    h₃ ▸ hwalk _ _, h₄ ▸ hwalk _ _⟩

end Erdos1160.CentralChild

/-- info: 'Erdos1160.CentralChild.BarPacket.realizes_of_projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralChild.BarPacket.realizes_of_projected
